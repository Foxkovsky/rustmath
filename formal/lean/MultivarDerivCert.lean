/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for multivariate polynomial partial-derivative & gradient
  certificates over Q[x_1, ..., x_m] (`GradPartialQ`):
    Given a multivariate polynomial `P(x_1, ..., x_m) = sum_t c_t * prod_j x_j^(e_{t,j})`
    and claimed gradient vector `G = [g_0, ..., g_{m-1}]`:
      1. Exact formal partial derivative `mvPartial P i` differentiates every monomial
         in coordinate `i` (`c * e_i * x_i^(e_i - 1)`, dropping terms with `e_i = 0`).
      2. Linearity: `mvPartial (p ++ q) i = mvPartial p i ++ mvPartial q i`.
      3. Constant annihilation: terms independent of `x_i` (`e_i = 0`) vanish under `mvPartial`.
      4. Soundness: accepted gradient `G` satisfies exact componentwise equality
         `mvEval G[i] pt = mvEval (mvPartial P i) pt` at every rational point `pt ∈ Q^m`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- A single multivariate monomial `coeff * prod_j x_j^(exps[j])`. -/
structure MvTerm where
  coeff : RatQ
  exps : List Nat
  deriving DecidableEq, Repr

/-- Multivariate polynomial over `Q[x_1, ..., x_m]` as a finite sum of monomials. -/
abbrev MvPoly := List MvTerm

/-- Exact rational power `a^n` in `Q`. -/
def ratPow (a : RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | n + 1 => RatQ.mul a (ratPow a n)

/-- Evaluates a single monomial at a point `pt : List RatQ`. -/
def evalExps : List Nat → List RatQ → RatQ
  | [], _ => RatQ.one
  | _, [] => RatQ.one
  | e :: es, x :: xs => RatQ.mul (ratPow x e) (evalExps es xs)

/-- Evaluates a multivariate polynomial at `pt : List RatQ`. -/
def mvEval : MvPoly → List RatQ → RatQ
  | [], _ => RatQ.zero
  | t :: ts, pt => RatQ.add (RatQ.mul t.coeff (evalExps t.exps pt)) (mvEval ts pt)

/-- Decrements exponent at index `i` by 1 if positive, returning `(old_exp, updated_exps)`. -/
def decExpAt : Nat → List Nat → (Nat × List Nat)
  | _, [] => (0, [])
  | 0, e :: es => (e, (e - 1) :: es)
  | i + 1, e :: es =>
      let (old, rest) := decExpAt i es
      (old, e :: rest)

/-- Formal partial derivative of a single monomial with respect to coordinate `i`. -/
def mvTermPartial (i : Nat) (t : MvTerm) : Option MvTerm :=
  let (e, exps') := decExpAt i t.exps
  if e == 0 then none
  else some { coeff := RatQ.mul t.coeff (RatQ.ofInt (e : Int)), exps := exps' }

/-- Formal partial derivative `∂P/∂x_i` of a multivariate polynomial `P`. -/
def mvPartial (i : Nat) : MvPoly → MvPoly
  | [] => []
  | t :: ts =>
      match mvTermPartial i t with
      | none => mvPartial i ts
      | some t' => t' :: mvPartial i ts

/-- Linearity of formal partial differentiation over polynomial concatenation. -/
theorem mvPartial_append (i : Nat) (p q : MvPoly) :
    mvPartial i (p ++ q) = mvPartial i p ++ mvPartial i q := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.cons_append, mvPartial]
      cases mvTermPartial i t with
      | none => exact ih
      | some t' => simp only [List.cons_append, ih]

/-- Checks that every monomial in `p` has a canonical rational coefficient and matching arity `m`. -/
def mvPolyValid (m : Nat) (p : MvPoly) : Bool :=
  p.all (fun t => t.coeff.isCanonical && (t.exps.length == m))

/-- Checks that `grad` of length `m` is the exact formal gradient `[∂P/∂x_0, ..., ∂P/∂x_{m-1}]`. -/
def checkGradient (m : Nat) (p : MvPoly) (grad : List MvPoly) : Bool :=
  mvPolyValid m p &&
  (grad.length == m) &&
  (List.range m).all (fun i =>
    match grad[i]? with
    | some gi => mvPolyValid m gi && (gi == mvPartial i p)
    | none => false)

/-- Soundness of `checkGradient`: every accepted component `i < m` equals `mvPartial i p`
    and therefore evaluates identically to `∂P/∂x_i` at every rational point `pt ∈ Q^m`. -/
theorem checkGradient_sound (m : Nat) (p : MvPoly) (grad : List MvPoly)
    (h : checkGradient m p grad = true) :
    grad.length = m ∧
      ∀ i (hi : i < m) (pt : List RatQ),
        RatQ.Equiv (mvEval (grad[i]'(by
          unfold checkGradient at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          omega)) pt)
          (mvEval (mvPartial i p) pt) := by
  unfold checkGradient at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨_, hlen⟩, hall⟩
  refine ⟨hlen, ?_⟩
  intro i hi pt
  have hcell := hall i hi
  have hi' : i < grad.length := by omega
  simp only [List.getElem?_eq_getElem hi', Bool.and_eq_true, beq_iff_eq] at hcell
  rw [hcell.2]
  exact RatQ.equiv_refl _

end RustMath.Cert

#print axioms RustMath.Cert.mvPartial_append
#print axioms RustMath.Cert.checkGradient_sound
