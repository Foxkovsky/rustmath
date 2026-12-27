//! Lexical environments and bounded evaluation. Program expansion is
//! outside the proof boundary. Checked claims always show their inputs.

mod machine;
mod quote;
mod value;

use crate::{Budget, Error, Expr, Id, Interpretation, Namespace, Result, Session, Term, latex, op};
use math_kernel::{Builder, Context};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

type Name = Arc<str>;

/// Resolve global bindings at definition time or in the calling snapshot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Timing {
    Captured,
    Delayed,
}

/// Trace of untrusted program evaluation. `expression` is the mathematical
/// input to subsequent proof operations, with strict arguments preserved.
#[derive(Clone, Debug)]
pub struct Expansion {
    pub original: Expr,
    pub expression: Expr,
    pub bindings: Vec<String>,
    /// Function displays are scoped previews, not standalone definitions.
    pub contains_function: bool,
    /// Number of structural matches. A rule is not an equality proof.
    pub rewrites: usize,
}

impl Session {
    /// Write a new immutable definition. Signatures have the form `a` or
    /// `f(x,y)`. Parameters bind simultaneously and must be distinct.
    pub fn define(
        &self,
        signature: &str,
        body: &str,
        timing: Timing,
        b: &mut Budget,
    ) -> Result<Self> {
        if self.context.mode() != Interpretation::Programmable {
            return Err(Error::Invalid(
                "definitions require programmable interpretation",
            ));
        }
        let sig = self.parse(signature, b)?;
        let (head, args) = match sig.term(sig.root())? {
            Term::Apply { head, args } if !args.is_empty() => (*head, args.as_ref()),
            _ => (sig.root(), &[][..]),
        };
        let name = sig.term(head)?.as_user().ok_or(Error::Invalid(
            "expected a user name or a function signature",
        ))?;
        if self.variable() == Some(name) {
            return Err(Error::Invalid(
                "a definition cannot shadow the target variable",
            ));
        }
        b.reserve(args.len().saturating_mul(96))?;
        for premise in self.context.assumptions() {
            if premise.names(b)?.contains(name) {
                return Err(Error::Invalid(
                    "a definition cannot shadow a free name in a premise",
                ));
            }
        }
        let mut distinct = BTreeSet::new();
        let mut parameters = Vec::with_capacity(args.len());
        for &arg in args {
            b.work(1)?;
            let param = sig
                .term(arg)?
                .as_user()
                .ok_or(Error::Invalid("parameters must be user symbols"))?;
            if !distinct.insert(param) {
                return Err(Error::Invalid("duplicate parameter"));
            }
            parameters.push(param);
        }
        let body = self.parse(body, b)?;
        let context = self
            .context
            .define(name, &parameters, body, timing == Timing::Delayed, b)?;
        Ok(Self {
            context,
            ..self.clone()
        })
    }

    pub fn expand(&self, source: &str, b: &mut Budget) -> Result<Expansion> {
        let original = self.parse(source, b)?;
        if self.context.mode() == Interpretation::School {
            return Ok(Expansion {
                expression: original.clone(),
                original,
                bindings: vec![],
                contains_function: false,
                rewrites: 0,
            });
        }
        Runtime::start(self.context.clone(), b)?.run(original)
    }

    pub(crate) fn interpret(&self, source: &str, b: &mut Budget) -> Result<Expr> {
        let result = self.expand(source, b)?;
        if result.contains_function {
            return Err(Error::Invalid(
                "apply the function before using its value as a scalar",
            ));
        }
        Ok(result.expression)
    }

    /// Canonical LaTeX signatures and bodies in stable order.
    pub fn definitions(&self, b: &mut Budget) -> Result<Vec<(String, String, Timing)>> {
        let mut definitions = Vec::new();
        for (name, def) in self.context.bindings() {
            let mut arena = Builder::new()?;
            let head = arena.user(name, b)?;
            b.reserve(128 + def.parameters().len().saturating_mul(size_of::<Id>()))?;
            let mut params = Vec::with_capacity(def.parameters().len());
            for p in def.parameters() {
                params.push(arena.user(p, b)?);
            }
            let root = if params.is_empty() {
                head
            } else {
                arena.apply(head, &params, b)?
            };
            let timing = if def.is_delayed() {
                Timing::Delayed
            } else {
                Timing::Captured
            };
            definitions.push((
                latex(&arena.freeze(root)?, b)?,
                latex(def.body(), b)?,
                timing,
            ));
        }
        Ok(definitions)
    }
}

type Scope = usize;

struct Frame {
    globals: Context,
    locals: BTreeMap<Name, Value>,
}

// All references between runtime values, including the environments
// captured by closures, are indices into this request. Dropping the
// runtime needs no recursive traversal and cannot leak a reference cycle.
#[derive(Clone, Copy)]
struct Value {
    display: Id,
    required: Option<Id>,
    data: Option<usize>,
    contains_function: bool,
}

#[derive(Clone)]
enum Data {
    Named(Name, Scope),
    Closure {
        parameter: Name,
        body: Id,
        scope: Scope,
    },
    List(Arc<[Value]>),
    Compose(Arc<[Value]>),
}

struct Runtime<'b> {
    b: &'b mut Budget,
    arena: Builder,
    frames: Vec<Frame>,
    data: Vec<Data>,
    cache: HashMap<(Id, Scope), Value>,
    bodies: HashMap<Id, Id>,
    names: BTreeSet<Name>,
    used: BTreeSet<Name>,
    serial: usize,
    rewrites: usize,
}

impl<'b> Runtime<'b> {
    fn start(context: Context, b: &'b mut Budget) -> Result<Self> {
        b.reserve(1024)?;
        Ok(Self {
            b,
            arena: Builder::new()?,
            frames: vec![Frame {
                globals: context,
                locals: BTreeMap::new(),
            }],
            data: Vec::new(),
            cache: HashMap::new(),
            bodies: HashMap::new(),
            names: BTreeSet::new(),
            used: BTreeSet::new(),
            serial: 0,
            rewrites: 0,
        })
    }

    fn import(&mut self, expr: &Expr) -> Result<Id> {
        if let Some(&id) = self.bodies.get(&expr.root()) {
            return Ok(id);
        }
        self.b.reserve(128)?;
        self.names.extend(expr.names(self.b)?);
        let id = self.arena.import(expr, self.b)?;
        self.bodies.insert(expr.root(), id);
        Ok(id)
    }

    fn name(&self, id: Id) -> Result<Name> {
        match self.arena.term(id)? {
            Term::Symbol(Namespace::User, name) => Ok(name.clone()),
            _ => Err(Error::Invalid("expected a user symbol as binder")),
        }
    }

    fn frame(&mut self, globals: Context, locals: BTreeMap<Name, Value>) -> Result<Scope> {
        self.b.reserve(192)?;
        let key = self.frames.len();
        self.frames.push(Frame { globals, locals });
        Ok(key)
    }

    fn bind(&mut self, scope: Scope, name: Name, value: Value) -> Result<Scope> {
        let frame = &self.frames[scope];
        let n = frame.locals.len().saturating_add(1);
        self.b.reserve(n.saturating_mul(224))?;
        self.b.work(n as u64)?;
        let mut locals = frame.locals.clone();
        locals.insert(name, value);
        self.frame(frame.globals.clone(), locals)
    }
}
