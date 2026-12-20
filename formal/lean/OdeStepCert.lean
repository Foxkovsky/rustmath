/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for compositional ODE step certificates (`OdeStepQ`):
    Covers `Obligation::OdeStep` (integrating-factor product-rule collapse over `Q[x]`):
      Given polynomials `p(x), q(x), mu(x), y(x) ∈ Q[x]` for `y' + p(x)*y = q(x)`:
        1. Integrating-factor law: `mu'(x) = mu(x) * p(x)` (with `mu ≠ 0`)
        2. Exact product collapse: `(mu * y)'(x) = mu(x) * q(x)`
      Proves that for EVERY `x ∈ Q`,
        `mu(x) * (y'(x) + p(x) * y(x)) = (mu * y)'(x) = mu(x) * q(x)`!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert

namespace RustMath.Cert

/-- Checks an integrating-factor ODE step `mu' = mu * p` and `(mu * y)' = mu * q` over `Q[x]`. -/
def checkOdeIntegratingFactor (p q mu y : Poly) : Bool :=
  witnessCanonical p && witnessCanonical q && witnessCanonical mu && witnessCanonical y &&
  (!mu.isEmpty) &&
  (polyDeriv mu == polyTrim (polyMul mu p)) &&
  (polyDeriv (polyTrim (polyMul mu y)) == polyTrim (polyMul mu q)) &&
  (polyDeriv (polyTrim (polyMul mu y)) ==
    polyTrim (polyAdd (polyMul (polyDeriv mu) y) (polyMul mu (polyDeriv y))))

/-- Soundness of `checkOdeIntegratingFactor`: accepted `(p, q, mu, y)` guarantees `mu ≠ 0`,
    `mu' = mu * p`, `(mu * y)' = mu * q`, and at every `x ∈ Q`:
    `mu(x) * (y'(x) + p(x) * y(x)) = mu(x) * q(x)`. -/
theorem checkOdeIntegratingFactor_sound (p q mu y : Poly)
    (h : checkOdeIntegratingFactor p q mu y = true) :
    mu ≠ [] ∧
      polyDeriv mu = polyTrim (polyMul mu p) ∧
      ∀ x : RatQ,
        RatQ.Equiv
          (RatQ.mul (polyEval mu x)
            (RatQ.add (polyEval (polyDeriv y) x) (RatQ.mul (polyEval p x) (polyEval y x))))
          (RatQ.mul (polyEval mu x) (polyEval q x)) := by
  unfold checkOdeIntegratingFactor at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨_, hne⟩, hmu⟩, hrhs⟩, hprod⟩
  refine ⟨hne, hmu, ?_⟩
  intro x
  have h1 : RatQ.Equiv (polyEval (polyDeriv (polyTrim (polyMul mu y))) x)
      (RatQ.mul (polyEval mu x) (polyEval q x)) := by
    rw [hrhs]
    exact RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul mu q x)
  have h2 : RatQ.Equiv (polyEval (polyDeriv (polyTrim (polyMul mu y))) x)
      (RatQ.add (RatQ.mul (polyEval (polyDeriv mu) x) (polyEval y x))
        (RatQ.mul (polyEval mu x) (polyEval (polyDeriv y) x))) := by
    rw [hprod]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    apply RatQ.equiv_trans (polyEval_add _ _ x)
    exact RatQ.add_congr (polyEval_mul _ _ x) (polyEval_mul _ _ x)
  have hmu_eval : RatQ.Equiv (polyEval (polyDeriv mu) x)
      (RatQ.mul (polyEval mu x) (polyEval p x)) := by
    rw [hmu]
    exact RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul mu p x)
  -- `mu * (y' + p*y) = mu*y' + mu*(p*y) = mu*y' + (mu*p)*y = (mu*p)*y + mu*y' = mu'*y + mu*y' = (mu*y)' = mu*q`
  have s1 := RatQ.left_distrib (polyEval mu x) (polyEval (polyDeriv y) x)
    (RatQ.mul (polyEval p x) (polyEval y x))
  have s2 := RatQ.add_congr (RatQ.equiv_refl (RatQ.mul (polyEval mu x) (polyEval (polyDeriv y) x)))
    (RatQ.equiv_symm (RatQ.mul_assoc (polyEval mu x) (polyEval p x) (polyEval y x)))
  have s3 := RatQ.add_comm (RatQ.mul (polyEval mu x) (polyEval (polyDeriv y) x))
    (RatQ.mul (RatQ.mul (polyEval mu x) (polyEval p x)) (polyEval y x))
  have s4 := RatQ.add_congr
    (RatQ.mul_congr (RatQ.equiv_symm hmu_eval) (RatQ.equiv_refl (polyEval y x)))
    (RatQ.equiv_refl (RatQ.mul (polyEval mu x) (polyEval (polyDeriv y) x)))
  exact RatQ.equiv_trans s1 (RatQ.equiv_trans s2 (RatQ.equiv_trans s3
    (RatQ.equiv_trans s4 (RatQ.equiv_trans (RatQ.equiv_symm h2) h1))))

end RustMath.Cert

#print axioms RustMath.Cert.checkOdeIntegratingFactor_sound
