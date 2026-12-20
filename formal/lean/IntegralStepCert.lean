/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for symbolic integration step certificates (`IntegralStepQ`):
    Covers `Obligation::IntegralStep` (integration by parts) and
    `Obligation::AntiderivativeBackSubst` (u-substitution back-substitution) over `Q[x]`:
      1. Integration by parts (IBP):
           Given `u, dv, v, remInt ∈ Q[x]` with `v' = dv`:
           verifies `(u * v)' = u * dv + u' * v` AND `remInt = u' * v`,
           proving `u * dv = (u * v)' - remInt` identically for all `x ∈ Q`!
      2. u-Substitution back-substitution:
           Given outer antiderivative `F(u)`, inner substitution `g(x)`, and integrand `integrand(x)`:
           verifies `d/dx (F ∘ g) = integrand` AND `integrand = (F' ∘ g) * g'`,
           proving `F(g(x))` is an exact antiderivative of `integrand(x)`!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert
import DerivStepCert

namespace RustMath.Cert

/-- Checks an integration-by-parts step: `v' = dv`, `rem = u' * v`, and `(u * v)' = u * dv + rem`. -/
def checkIbpStep (u dv v rem : Poly) : Bool :=
  witnessCanonical u && witnessCanonical dv && witnessCanonical v && witnessCanonical rem &&
  (polyDeriv v == dv) &&
  (polyTrim (polyMul (polyDeriv u) v) == rem) &&
  (polyDeriv (polyTrim (polyMul u v)) == polyTrim (polyAdd (polyMul u dv) rem))

/-- Checks a u-substitution back-substitution step:
    `out = F ∘ g`, `d/dx out = integrand`, and `(F' ∘ g) * g' = integrand`. -/
def checkUSubstStep (outerF innerG integrand out : Poly) : Bool :=
  witnessCanonical outerF && witnessCanonical innerG &&
  witnessCanonical integrand && witnessCanonical out &&
  (polyCompose outerF innerG == out) &&
  (polyDeriv out == integrand) &&
  (polyTrim (polyMul (polyCompose (polyDeriv outerF) innerG) (polyDeriv innerG)) == integrand)

/-- Soundness of `checkIbpStep`: `v' = dv`, `rem = u' * v`, and for every `x ∈ Q`,
    `(u * v)'(x) = u(x) * dv(x) + rem(x)` (exact differential IBP identity). -/
theorem checkIbpStep_sound (u dv v rem : Poly)
    (h : checkIbpStep u dv v rem = true) :
    polyDeriv v = dv ∧
      polyTrim (polyMul (polyDeriv u) v) = rem ∧
      ∀ x : RatQ,
        RatQ.Equiv (polyEval (polyDeriv (polyTrim (polyMul u v))) x)
          (RatQ.add (RatQ.mul (polyEval u x) (polyEval dv x)) (polyEval rem x)) := by
  unfold checkIbpStep at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, hdv⟩, hrem⟩, hibp⟩
  refine ⟨hdv, hrem, ?_⟩
  intro x
  rw [hibp]
  apply RatQ.equiv_trans (polyEval_trim _ x)
  apply RatQ.equiv_trans (polyEval_add _ _ x)
  exact RatQ.add_congr (polyEval_mul u dv x) (RatQ.equiv_refl _)

/-- Soundness of `checkUSubstStep`: `out(x) = F(g(x))`, `out'(x) = integrand(x)`,
    and `integrand(x) = F'(g(x)) * g'(x)` for every `x ∈ Q`. -/
theorem checkUSubstStep_sound (outerF innerG integrand out : Poly)
    (h : checkUSubstStep outerF innerG integrand out = true) :
    polyDeriv out = integrand ∧
      (∀ x : RatQ, RatQ.Equiv (polyEval out x) (polyEval outerF (polyEval innerG x))) ∧
      (∀ x : RatQ, RatQ.Equiv (polyEval integrand x)
        (RatQ.mul (polyEval (polyDeriv outerF) (polyEval innerG x)) (polyEval (polyDeriv innerG) x))) := by
  unfold checkUSubstStep at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, hcomp⟩, hderiv⟩, hchain⟩
  refine ⟨hderiv, ?_, ?_⟩
  · intro x
    rw [← hcomp]
    exact eval_polyCompose outerF innerG x
  · intro x
    rw [← hchain]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    apply RatQ.equiv_trans (polyEval_mul _ _ x)
    exact RatQ.mul_congr (eval_polyCompose _ _ x) (RatQ.equiv_refl _)

end RustMath.Cert

#print axioms RustMath.Cert.checkIbpStep_sound
#print axioms RustMath.Cert.checkUSubstStep_sound
