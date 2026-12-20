/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive arbitrary-degree soundness proofs for Linear ODE Superposition,
  Particular + Homogeneous Decomposition, and the Wronskian Derivative (Abel's Identity)
  over Z[x]:
    Let `odeOp a2 a1 a0 y = a2 * y'' + a1 * y' + a0 * y`.
    1. Operator linearity (arbitrary degree):
         evalZ (odeOp a2 a1 a0 (y1 + y2)) x = evalZ (odeOp a2 a1 a0 y1) x + evalZ (odeOp a2 a1 a0 y2) x
         evalZ (odeOp a2 a1 a0 (c * y)) x   = c * evalZ (odeOp a2 a1 a0 y) x
    2. Homogeneous superposition principle:
         L[y1] = 0 /\ L[y2] = 0 -> L[c1 * y1 + c2 * y2] = 0
    3. General = Particular + Homogeneous theorem:
         L[yp] = f /\ L[yh] = 0 -> L[yp + c * yh] = f
    4. Difference of particular solutions is homogeneous:
         L[y1] = f /\ L[y2] = f -> L[y1 - y2] = 0
    5. Arbitrary-degree Wronskian derivative identity (Abel's identity):
         W(u, v) = u * v' - u' * v  =>  W(u, v)'(x) = u(x) * v''(x) - u''(x) * v(x)
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import IntegrationPartsCert

namespace RustMath.Cert

/-- Second formal derivative `y''` over `Z[x]`. -/
def polyDeriv2Z (p : List Int) : List Int := polyDerivZ (polyDerivZ p)

/-- Constant-coefficient 2nd-order linear differential operator `a2*y'' + a1*y' + a0*y`. -/
def odeOp (a2 a1 a0 : Int) (y : List Int) : List Int :=
  polyAddZ (polyAddZ (polyScaleZ a2 (polyDeriv2Z y)) (polyScaleZ a1 (polyDerivZ y)))
    (polyScaleZ a0 y)

/-- Wronskian polynomial `W(u, v) = u * v' - u' * v` over `Z[x]`. -/
def wronskianZ (u v : List Int) : List Int :=
  polySubZ (polyMulZ u (polyDerivZ v)) (polyMulZ (polyDerivZ u) v)

private theorem polyScale_neg_one (p : List Int) : polyScaleZ (-1) p = polyNegZ p := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    unfold polyScaleZ polyNegZ
    rw [ih]
    congr 1
    omega

private theorem polyAddZ_nil_right (p : List Int) : polyAddZ p [] = p := by
  cases p <;> rfl

private theorem evalZ_deriv_neg (p : List Int) (x : Int) :
    evalZ (polyDerivZ (polyNegZ p)) x = -(evalZ (polyDerivZ p) x) := by
  have h1 : evalZ (polyDerivZ (polyScaleZ (-1) p)) x = (-1) * evalZ (polyDerivZ p) x :=
    evalZ_deriv_scale (-1) p x
  rw [polyScale_neg_one p] at h1
  omega

/-- Helper: `(p - q)'(x) = p'(x) - q'(x)`. -/
theorem evalZ_deriv_sub (p q : List Int) (x : Int) :
    evalZ (polyDerivZ (polySubZ p q)) x =
      evalZ (polyDerivZ p) x - evalZ (polyDerivZ q) x := by
  unfold polySubZ
  rw [evalZ_deriv_add, evalZ_deriv_neg]
  omega

/-- Helper: `(p + q)''(x) = p''(x) + q''(x)`. -/
theorem evalZ_deriv2_add (p q : List Int) (x : Int) :
    evalZ (polyDeriv2Z (polyAddZ p q)) x =
      evalZ (polyDeriv2Z p) x + evalZ (polyDeriv2Z q) x := by
  unfold polyDeriv2Z
  have hcoeff : ∀ k (a b : List Int),
      polyDerivAuxZ k (polyAddZ a b) = polyAddZ (polyDerivAuxZ k a) (polyDerivAuxZ k b) := by
    intro k a
    induction a generalizing k with
    | nil =>
      intro b; simp [polyAddZ, polyDerivAuxZ]
    | cons u us ih =>
      intro b
      cases b with
      | nil => simp [polyAddZ, polyDerivAuxZ]
      | cons v vs =>
        unfold polyAddZ polyDerivAuxZ
        rw [ih (k + 1) vs, Int.mul_add]
  have hd : polyDerivZ (polyAddZ p q) = polyAddZ (polyDerivZ p) (polyDerivZ q) := by
    cases p with
    | nil => simp [polyAddZ, polyDerivZ]
    | cons _ ps =>
      cases q with
      | nil => simp [polyAddZ, polyDerivZ, polyAddZ_nil_right]
      | cons _ qs =>
        change polyDerivAuxZ 1 (polyAddZ ps qs) = polyAddZ (polyDerivAuxZ 1 ps) (polyDerivAuxZ 1 qs)
        exact hcoeff 1 ps qs
  rw [hd, evalZ_deriv_add]

/-- Helper: `(c * p)''(x) = c * p''(x)`. -/
theorem evalZ_deriv2_scale (c : Int) (p : List Int) (x : Int) :
    evalZ (polyDeriv2Z (polyScaleZ c p)) x = c * evalZ (polyDeriv2Z p) x := by
  unfold polyDeriv2Z
  have hcoeff : ∀ k (a : List Int),
      polyDerivAuxZ k (polyScaleZ c a) = polyScaleZ c (polyDerivAuxZ k a) := by
    intro k a
    induction a generalizing k with
    | nil => rfl
    | cons u us ih =>
      unfold polyScaleZ polyDerivAuxZ
      rw [ih (k + 1)]
      congr 1
      ac_rfl
  have hd : polyDerivZ (polyScaleZ c p) = polyScaleZ c (polyDerivZ p) := by
    cases p with
    | nil => rfl
    | cons _ ps =>
      change polyDerivAuxZ 1 (polyScaleZ c ps) = polyScaleZ c (polyDerivAuxZ 1 ps)
      exact hcoeff 1 ps
  rw [hd, evalZ_deriv_scale]

/-- 1a. Additivity of constant-coefficient 2nd-order linear ODE operator. -/
theorem odeOp_add (a2 a1 a0 : Int) (y1 y2 : List Int) (x : Int) :
    evalZ (odeOp a2 a1 a0 (polyAddZ y1 y2)) x =
      evalZ (odeOp a2 a1 a0 y1) x + evalZ (odeOp a2 a1 a0 y2) x := by
  unfold odeOp
  simp only [evalZ_add, evalZ_scale, evalZ_deriv2_add, evalZ_deriv_add, Int.mul_add]
  omega

/-- 1b. Homogeneity of constant-coefficient 2nd-order linear ODE operator. -/
theorem odeOp_scale (a2 a1 a0 c : Int) (y : List Int) (x : Int) :
    evalZ (odeOp a2 a1 a0 (polyScaleZ c y)) x = c * evalZ (odeOp a2 a1 a0 y) x := by
  unfold odeOp
  simp only [evalZ_add, evalZ_scale, evalZ_deriv2_scale, evalZ_deriv_scale, Int.mul_add]
  have e1 : a2 * (c * evalZ (polyDeriv2Z y) x) = c * (a2 * evalZ (polyDeriv2Z y) x) := by ac_rfl
  have e2 : a1 * (c * evalZ (polyDerivZ y) x) = c * (a1 * evalZ (polyDerivZ y) x) := by ac_rfl
  have e3 : a0 * (c * evalZ y x) = c * (a0 * evalZ y x) := by ac_rfl
  omega

/-- 2. Homogeneous superposition principle: any linear combination of homogeneous solutions
       remains a homogeneous solution. -/
theorem ode_homogeneous_superposition {a2 a1 a0 c1 c2 : Int} {y1 y2 : List Int}
    (h1 : ∀ x, evalZ (odeOp a2 a1 a0 y1) x = 0)
    (h2 : ∀ x, evalZ (odeOp a2 a1 a0 y2) x = 0) (x : Int) :
    evalZ (odeOp a2 a1 a0 (polyAddZ (polyScaleZ c1 y1) (polyScaleZ c2 y2))) x = 0 := by
  rw [odeOp_add, odeOp_scale, odeOp_scale, h1 x, h2 x]
  simp

/-- 3. General = Particular + Homogeneous theorem. -/
theorem ode_particular_plus_homogeneous {a2 a1 a0 c : Int} {yp yh f : List Int}
    (hp : ∀ x, evalZ (odeOp a2 a1 a0 yp) x = evalZ f x)
    (hh : ∀ x, evalZ (odeOp a2 a1 a0 yh) x = 0) (x : Int) :
    evalZ (odeOp a2 a1 a0 (polyAddZ yp (polyScaleZ c yh))) x = evalZ f x := by
  rw [odeOp_add, odeOp_scale, hp x, hh x]
  simp

/-- 4. Difference of any two particular solutions solves the homogeneous ODE. -/
theorem ode_diff_is_homogeneous {a2 a1 a0 : Int} {y1 y2 f : List Int}
    (h1 : ∀ x, evalZ (odeOp a2 a1 a0 y1) x = evalZ f x)
    (h2 : ∀ x, evalZ (odeOp a2 a1 a0 y2) x = evalZ f x) (x : Int) :
    evalZ (odeOp a2 a1 a0 (polySubZ y1 y2)) x = 0 := by
  unfold polySubZ
  rw [← polyScale_neg_one y2, odeOp_add, odeOp_scale, h1 x, h2 x]
  omega

/-- 5. Arbitrary-degree Wronskian derivative identity (Abel's identity):
       `W(u, v)'(x) = u(x) * v''(x) - u''(x) * v(x)`. -/
theorem wronskian_deriv_identity (u v : List Int) (x : Int) :
    evalZ (polyDerivZ (wronskianZ u v)) x =
      evalZ u x * evalZ (polyDeriv2Z v) x - evalZ (polyDeriv2Z u) x * evalZ v x := by
  unfold wronskianZ polyDeriv2Z
  rw [evalZ_deriv_sub, evalZ_deriv_mul, evalZ_deriv_mul]
  have hcomm : evalZ (polyDerivZ u) x * evalZ (polyDerivZ v) x =
      evalZ (polyDerivZ u) x * evalZ (polyDerivZ v) x := rfl
  omega

end RustMath.Cert
