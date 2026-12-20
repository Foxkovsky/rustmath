/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for polynomial limit-step certificates (`LimitStepQ`):
    Covers `Obligation::LimitStep` (exact polynomial L'Hôpital `0/0` step over `Q[x]`):
      Given polynomials `N(x), D(x) ∈ Q[x]` and finite approach point `x0 ∈ Q`:
        1. Indeterminate `0/0` guard: `N(x0) = 0` and `D(x0) = 0`.
        2. Nonzero denominator derivative: `D'(x0) ≠ 0`.
        3. Algebraic factoring witness: `N(x) = (x - x0) * Q(x)`, `D(x) = (x - x0) * R(x)`
           with `Q(x0) = N'(x0)` and `R(x0) = D'(x0)`, certifying that the L'Hôpital ratio
           `N'(x0) / D'(x0)` equals the exact cancelled limit `Q(x0) / R(x0)`!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert
import RatLimitCert

namespace RustMath.Cert

/-- Checks a polynomial L'Hôpital `0/0` limit step at `x0` certifying `lim = N'(x0) / D'(x0)`. -/
def checkLimitLhopitalStep (num den q r : Poly) (x0 limit : RatQ) : Bool :=
  witnessCanonical num && witnessCanonical den &&
  witnessCanonical q && witnessCanonical r &&
  x0.isCanonical && limit.isCanonical &&
  (polyEval num x0).isZero &&
  (polyEval den x0).isZero &&
  (polyTrim (polyMul (linearFactorPow x0 1) q) == num) &&
  (polyTrim (polyMul (linearFactorPow x0 1) r) == den) &&
  (RatQ.sub (polyEval (polyDeriv num) x0) (polyEval q x0)).isZero &&
  (RatQ.sub (polyEval (polyDeriv den) x0) (polyEval r x0)).isZero &&
  (!(polyEval (polyDeriv den) x0).isZero) &&
  (RatQ.sub (polyEval (polyDeriv num) x0) (RatQ.mul limit (polyEval (polyDeriv den) x0))).isZero

private theorem rat_sub_zero_equiv_ls {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
    RatQ.Equiv x y := by
  have hraw := RatQ.add_equiv_raw x (RatQ.neg y)
  unfold RatQ.sub RatQ.isZero at h
  have hnum : (RatQ.add x (RatQ.neg y)).num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv at hraw ⊢
  rw [hnum] at hraw
  unfold RatQ.neg at hraw
  simp only [Int.zero_mul, Int.neg_mul] at hraw
  have hd_pos : ((RatQ.add x (RatQ.neg y)).den : Int) ≠ 0 := by
    have := (RatQ.add x (RatQ.neg y)).den_pos; omega
  have hsum : x.num * (y.den : Int) + -(y.num * (x.den : Int)) = 0 := by
    cases Int.mul_eq_zero.mp hraw.symm with
    | inl hz => exact hz
    | inr hdn => exact absurd hdn hd_pos
  omega

/-- Soundness of `checkLimitLhopitalStep`: confirms `0/0` indeterminacy, nonzero `D'(x0)`,
    exact derivative-to-factor agreement `N'(x0) = Q(x0)` & `D'(x0) = R(x0)`, and
    `Q(x0) = limit * R(x0)`. -/
theorem checkLimitLhopitalStep_sound (num den q r : Poly) (x0 limit : RatQ)
    (h : checkLimitLhopitalStep num den q r x0 limit = true) :
    (polyEval num x0).num = 0 ∧
      (polyEval den x0).num = 0 ∧
      (polyEval (polyDeriv den) x0).num ≠ 0 ∧
      RatQ.Equiv (polyEval q x0) (RatQ.mul limit (polyEval r x0)) := by
  unfold checkLimitLhopitalStep at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, hn0⟩, hd0⟩, _⟩, _⟩, hqn⟩, hrd⟩, hnz⟩, hlim⟩
  have hqn' := rat_sub_zero_equiv_ls hqn
  have hrd' := rat_sub_zero_equiv_ls hrd
  have hlim' := rat_sub_zero_equiv_ls hlim
  have hn0' : (polyEval num x0).num = 0 := by unfold RatQ.isZero at hn0; exact beq_iff_eq.mp hn0
  have hd0' : (polyEval den x0).num = 0 := by unfold RatQ.isZero at hd0; exact beq_iff_eq.mp hd0
  have hnz' : (polyEval (polyDeriv den) x0).num ≠ 0 := by
    unfold RatQ.isZero at hnz; exact beq_eq_false_iff_ne.mp hnz
  refine ⟨hn0', hd0', hnz', ?_⟩
  exact RatQ.equiv_trans (RatQ.equiv_symm hqn')
    (RatQ.equiv_trans hlim' (RatQ.mul_congr (RatQ.equiv_refl limit) hrd'))

end RustMath.Cert

#print axioms RustMath.Cert.checkLimitLhopitalStep_sound
