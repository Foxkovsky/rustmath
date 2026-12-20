/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for forward-implication step certificates (`ImplicationStepQ`):
    Covers `Obligation::ImplicationStep` over `Q[x]`:
      1. Squaring step: `L(x) = R(x) → L(x)^2 = R(x)^2` (forward sound for ALL `x ∈ Q`,
         potentially introducing extraneous roots that MUST be filtered downstream).
      2. Clearing denominator: `L(x) = R(x) → D(x) * L(x) = D(x) * R(x)` (forward sound
         for ALL `x ∈ Q`, potentially introducing roots of `D(x) = 0`).
      3. Non-reversibility witness: proves `∃ a b : RatQ, a^2 = b^2 ∧ ¬(a = b)` (`1` and `-1`),
         formally justifying why `ImplicationStep` cannot discharge `Completeness::Complete` alone!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Forward-implication transformation kind over `Q[x]`. -/
inductive ImplicationOp where
  | squareBothSides
  | multiplyPoly (factor : Poly)
  deriving DecidableEq, Repr

/-- Checks a forward-implication step `(lhs, rhs) ↦ (lhs', rhs')`. -/
def checkImplicationStep (op : ImplicationOp) (lhs rhs lhs' rhs' : Poly) : Bool :=
  witnessCanonical lhs && witnessCanonical rhs &&
  witnessCanonical lhs' && witnessCanonical rhs' &&
  match op with
  | .squareBothSides =>
      (polyTrim (polyMul lhs lhs) == lhs') &&
      (polyTrim (polyMul rhs rhs) == rhs')
  | .multiplyPoly d =>
      witnessCanonical d &&
      (polyTrim (polyMul d lhs) == lhs') &&
      (polyTrim (polyMul d rhs) == rhs')

/-- Forward soundness of `checkImplicationStep`: every true solution `x` of `lhs(x) = rhs(x)`
    is preserved as a solution of `lhs'(x) = rhs'(x)` (zero lost roots). -/
theorem checkImplicationStep_forward (op : ImplicationOp) (lhs rhs lhs' rhs' : Poly)
    (h : checkImplicationStep op lhs rhs lhs' rhs' = true) :
    ∀ x : RatQ,
      RatQ.Equiv (polyEval lhs x) (polyEval rhs x) →
        RatQ.Equiv (polyEval lhs' x) (polyEval rhs' x) := by
  unfold checkImplicationStep at h
  cases op with
  | squareBothSides =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨_, hl, hr⟩
      intro x heq
      rw [← hl, ← hr]
      have hL := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul lhs lhs x)
      have hR := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul rhs rhs x)
      exact RatQ.equiv_trans hL (RatQ.equiv_trans (RatQ.mul_congr heq heq) (RatQ.equiv_symm hR))
  | multiplyPoly d =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨_, ⟨_, hl⟩, hr⟩
      intro x heq
      rw [← hl, ← hr]
      have hL := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul d lhs x)
      have hR := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul d rhs x)
      exact RatQ.equiv_trans hL
        (RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) heq) (RatQ.equiv_symm hR))

/-- Formal witness that squaring is NOT reversible: `1^2 = (-1)^2` yet `1 ≠ -1` in `Q`. -/
theorem squaring_not_reversible :
    ∃ a b : RatQ, RatQ.Equiv (RatQ.mul a a) (RatQ.mul b b) ∧ ¬ RatQ.Equiv a b := by
  refine ⟨RatQ.ofInt 1, RatQ.ofInt (-1), ?_, ?_⟩
  · unfold RatQ.Equiv; decide
  · intro h
    unfold RatQ.Equiv at h
    simp only [RatQ.ofInt] at h
    omega

end RustMath.Cert

#print axioms RustMath.Cert.checkImplicationStep_forward
#print axioms RustMath.Cert.squaring_not_reversible
