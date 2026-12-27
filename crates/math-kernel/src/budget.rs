//! Request accounting. All stages draw from the same counter.

use std::{
    fmt,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

/// Policies concern running a computation. A polynomial of any degree is
/// syntactically valid even when a particular method cannot process it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub input_bytes: usize,
    pub output_bytes: usize,
    pub nodes: usize,
    pub depth: usize,
    pub operations: u64,
    pub bytes: usize,
    pub integer_bits: usize,
    pub timeout: Duration,
}

impl Limits {
    pub const INTERACTIVE: Self = Self {
        input_bytes: 64 * 1024,
        output_bytes: 256 * 1024,
        nodes: 65_536,
        depth: 128,
        operations: 2_000_000,
        bytes: 64 * 1024 * 1024,
        integer_bits: 16_384,
        timeout: Duration::from_secs(3),
    };

    pub const MOBILE: Self = Self {
        input_bytes: 16 * 1024,
        output_bytes: 64 * 1024,
        nodes: 16_384,
        depth: 96,
        operations: 500_000,
        bytes: 24 * 1024 * 1024,
        timeout: Duration::from_secs(2),
        ..Self::INTERACTIVE
    };

    pub const BATCH: Self = Self {
        input_bytes: 1024 * 1024,
        output_bytes: 4 * 1024 * 1024,
        nodes: 1_000_000,
        depth: 192,
        operations: 40_000_000,
        bytes: 512 * 1024 * 1024,
        integer_bits: 262_144,
        timeout: Duration::from_secs(30),
    };

    /// A client may tighten a server policy.
    #[must_use]
    pub fn restricted_by(self, limit: Self) -> Self {
        Self {
            input_bytes: self.input_bytes.min(limit.input_bytes),
            output_bytes: self.output_bytes.min(limit.output_bytes),
            nodes: self.nodes.min(limit.nodes),
            depth: self.depth.min(limit.depth),
            operations: self.operations.min(limit.operations),
            bytes: self.bytes.min(limit.bytes),
            integer_bits: self.integer_bits.min(limit.integer_bits),
            timeout: self.timeout.min(limit.timeout),
        }
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self::INTERACTIVE
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Resource {
    Input,
    Output,
    Nodes,
    Depth,
    Operations,
    Memory,
    IntegerBits,
    Time,
    Cancelled,
}

impl Resource {
    pub const fn code(self) -> &'static str {
        match self {
            Self::Input => "input_bytes",
            Self::Output => "output_bytes",
            Self::Nodes => "nodes",
            Self::Depth => "depth",
            Self::Operations => "operations",
            Self::Memory => "memory_bytes",
            Self::IntegerBits => "integer_bits",
            Self::Time => "timeout",
            Self::Cancelled => "cancelled",
        }
    }
}

impl fmt::Display for Resource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}
impl std::error::Error for Resource {}

/// Cloneable handle for interrupting an operation from another thread.
#[derive(Clone, Debug, Default)]
pub struct Cancellation(Arc<AtomicBool>);

impl Cancellation {
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Release);
    }

    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }
}

/// Allocations are conservatively charged cumulatively. This is a work
/// bound, distinct from an operating system measurement of resident memory.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Usage {
    pub input_bytes: usize,
    pub output_bytes: usize,
    pub nodes: usize,
    pub max_depth: usize,
    pub operations: u64,
    pub bytes: usize,
    pub max_bits: usize,
}

/// A counter cannot be cloned. Every branch of a request consumes its share.
#[derive(Debug)]
pub struct Budget {
    limits: Limits,
    usage: Usage,
    started: Instant,
    cancel: Cancellation,
    exhausted: Option<Resource>,
}

impl Default for Budget {
    fn default() -> Self {
        Self::new(Limits::default())
    }
}

impl Budget {
    pub fn new(limits: Limits) -> Self {
        Self::with_cancellation(limits, Cancellation::default())
    }

    pub fn with_cancellation(limits: Limits, cancel: Cancellation) -> Self {
        Self {
            limits,
            usage: Usage::default(),
            started: Instant::now(),
            cancel,
            exhausted: None,
        }
    }

    pub fn cancellation(&self) -> Cancellation {
        self.cancel.clone()
    }
    pub fn limits(&self) -> Limits {
        self.limits
    }
    pub fn usage(&self) -> Usage {
        self.usage
    }
    pub fn remaining(&self) -> Duration {
        self.limits.timeout.saturating_sub(self.started.elapsed())
    }

    fn reject<T>(&mut self, reason: Resource) -> Result<T, Resource> {
        Err(*self.exhausted.get_or_insert(reason))
    }

    pub fn check(&mut self) -> Result<(), Resource> {
        if let Some(reason) = self.exhausted {
            return Err(reason);
        }
        if self.cancel.is_cancelled() {
            return self.reject(Resource::Cancelled);
        }
        if self.remaining().is_zero() {
            return self.reject(Resource::Time);
        }
        Ok(())
    }

    pub fn work(&mut self, n: u64) -> Result<(), Resource> {
        self.check()?;
        if n > self.limits.operations - self.usage.operations {
            return self.reject(Resource::Operations);
        }
        self.usage.operations += n;
        Ok(())
    }

    pub fn reserve(&mut self, n: usize) -> Result<(), Resource> {
        self.check()?;
        if n > self.limits.bytes - self.usage.bytes {
            return self.reject(Resource::Memory);
        }
        self.usage.bytes += n;
        Ok(())
    }

    pub fn input(&mut self, n: usize) -> Result<(), Resource> {
        self.check()?;
        if n > self.limits.input_bytes - self.usage.input_bytes {
            return self.reject(Resource::Input);
        }
        self.usage.input_bytes += n;
        Ok(())
    }

    pub fn output(&mut self, n: usize) -> Result<(), Resource> {
        self.check()?;
        if n > self.limits.output_bytes - self.usage.output_bytes {
            return self.reject(Resource::Output);
        }
        self.usage.output_bytes += n;
        Ok(())
    }

    pub fn node(&mut self) -> Result<(), Resource> {
        self.check()?;
        if self.usage.nodes >= self.limits.nodes {
            return self.reject(Resource::Nodes);
        }
        self.usage.nodes += 1;
        Ok(())
    }

    pub fn depth(&mut self, depth: usize) -> Result<(), Resource> {
        self.check()?;
        if depth > self.limits.depth {
            return self.reject(Resource::Depth);
        }
        self.usage.max_depth = self.usage.max_depth.max(depth);
        Ok(())
    }

    pub fn bits(&mut self, bits: usize) -> Result<(), Resource> {
        self.check()?;
        if bits > self.limits.integer_bits {
            return self.reject(Resource::IntegerBits);
        }
        self.usage.max_bits = self.usage.max_bits.max(bits);
        Ok(())
    }
}
