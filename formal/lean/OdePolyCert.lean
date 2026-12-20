/-
  RustMath v4.6 Micro-TCB Lean 4 Model:
  Formal soundness proof for constant-coefficient linear ODE polynomial solutions over Q[x]
  (`OdePolyQ`):
    Given constant rational coefficients `a2, a1, a0`, forcing polynomial `f(x) ∈ Q[x]`,
    and claimed solution polynomial `y(x) ∈ Q[x]`:
      1. Exact differential operator identity:
           a2 * y''(x) + a1 * y'(x) + a0 * y(x) = f(x)  for every x ∈ Q
      2. Optional exact initial condition:
           y(x0) = y0
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert

namespace RustMath.Cert

/-- Applies the constant-coefficient linear differential operator
    `L[y] = a2 * y'' + a1 * y' + a0 * y` to a polynomial `y ∈ Q[x]`. -/
def odeApplyPoly (a2 a1 a0 : RatQ) (y : Poly) : Poly :=
  let dy := polyDeriv y
  let d2y := polyDeriv dy
  polyAdd (polyAdd (polyScale a2 d2y) (polyScale a1 dy)) (polyScale a0 y)

/-- Pointwise evaluation soundness of `odeApplyPoly`:
    `L[y](x) = a2 * y''(x) + a1 * y'(x) + a0 * y(x)` for all `x ∈ Q`. -/
theorem eval_odeApplyPoly (a2 a1 a0 : RatQ) (y : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (odeApplyPoly a2 a1 a0 y) x)
      (RatQ.add
        (RatQ.add
          (RatQ.mul a2 (polyEval (polyDeriv (polyDeriv y)) x))
          (RatQ.mul a1 (polyEval (polyDeriv y) x)))
        (RatQ.mul a0 (polyEval y x))) := by
  unfold odeApplyPoly
  apply RatQ.equiv_trans (polyEval_add _ _ x)
  apply RatQ.add_congr _ (polyEval_scale a0 y x)
  apply RatQ.equiv_trans (polyEval_add _ _ x)
  exact RatQ.add_congr (polyEval_scale a2 _ x) (polyEval_scale a1 _ x)

/-- Checks `a2*y'' + a1*y' + a0*y = forcing` over `Q[x]` with canonical witness vectors. -/
def checkOdePoly (a2 a1 a0 : RatQ) (forcing y : Poly) : Bool :=
  a2.isCanonical && a1.isCanonical && a0.isCanonical &&
    witnessCanonical forcing && witnessCanonical y &&
    (odeApplyPoly a2 a1 a0 y == forcing)

/-- Checks `a2*y'' + a1*y' + a0*y = forcing` PLUS initial condition `y(x0) = y0`. -/
def checkOdePolyIvp (a2 a1 a0 : RatQ) (forcing y : Poly) (x0 y0 : RatQ) : Bool :=
  x0.isCanonical && y0.isCanonical &&
    checkOdePoly a2 a1 a0 forcing y &&
    (RatQ.sub (polyEval y x0) y0).isZero

private theorem rat_sub_zero_equiv_ode {a b : RatQ} (h : (RatQ.sub a b).isZero = true) :
    RatQ.Equiv a b := by
  have hraw := RatQ.add_equiv_raw a (RatQ.neg b)
  unfold RatQ.sub RatQ.isZero at h
  have hnum : (RatQ.add a (RatQ.neg b)).num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv at hraw ⊢
  rw [hnum] at hraw
  unfold RatQ.neg at hraw
  simp only [Int.zero_mul, Int.neg_mul] at hraw
  have hd_pos : ((RatQ.add a (RatQ.neg b)).den : Int) ≠ 0 := by
    have := (RatQ.add a (RatQ.neg b)).den_pos
    omega
  have hsum : a.num * (b.den : Int) + -(b.num * (a.den : Int)) = 0 := by
    cases Int.mul_eq_zero.mp hraw.symm with
    | inl hz => exact hz
    | inr hdn => exact absurd hdn hd_pos
  omega

/-- Soundness of `checkOdePoly`: accepted `y` satisfies `a2*y''(x) + a1*y'(x) + a0*y(x) = f(x)`
    at every rational point `x ∈ Q`. -/
theorem checkOdePoly_sound (a2 a1 a0 : RatQ) (forcing y : Poly)
    (h : checkOdePoly a2 a1 a0 forcing y = true) :
    ∀ x : RatQ,
      RatQ.Equiv
        (RatQ.add
          (RatQ.add
            (RatQ.mul a2 (polyEval (polyDeriv (polyDeriv y)) x))
            (RatQ.mul a1 (polyEval (polyDeriv y) x)))
          (RatQ.mul a0 (polyEval y x)))
        (polyEval forcing x) := by
  unfold checkOdePoly at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨_, heq⟩
  intro x
  apply RatQ.equiv_trans (RatQ.equiv_symm (eval_odeApplyPoly a2 a1 a0 y x))
  rw [heq]
  exact RatQ.equiv_refl _

/-- Soundness of `checkOdePolyIvp`: accepted `y` satisfies BOTH the differential equation
    everywhere on `Q` AND the exact initial condition `y(x0) = y0`. -/
theorem checkOdePolyIvp_sound (a2 a1 a0 : RatQ) (forcing y : Poly) (x0 y0 : RatQ)
    (h : checkOdePolyIvp a2 a1 a0 forcing y x0 y0 = true) :
    (∀ x : RatQ,
      RatQ.Equiv
        (RatQ.add
          (RatQ.add
            (RatQ.mul a2 (polyEval (polyDeriv (polyDeriv y)) x))
            (RatQ.mul a1 (polyEval (polyDeriv y) x)))
          (RatQ.mul a0 (polyEval y x)))
        (polyEval forcing x)) ∧
      RatQ.Equiv (polyEval y x0) y0 := by
  unfold checkOdePolyIvp at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨_, _⟩, hode⟩, hic⟩
  exact ⟨checkOdePoly_sound a2 a1 a0 forcing y hode, rat_sub_zero_equiv_ode hic⟩

end RustMath.Cert

#print axioms RustMath.Cert.checkOdePoly_sound
#print axioms RustMath.Cert.checkOdePolyIvp_sound
