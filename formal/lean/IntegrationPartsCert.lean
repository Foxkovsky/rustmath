/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive arbitrary-degree polynomial calculus, product rule, zero-derivative constancy,
  Chasles interval additivity, and exact definite Integration by Parts over Z[x]:
    Represent polynomials `a_0 + a_1 x + ... + a_d x^d` as `List Int` (ascending degree).
    1. Exact polynomial derivative linearity:
         evalZ (polyDerivZ (polyAddZ p q)) x = evalZ (polyDerivZ p) x + evalZ (polyDerivZ q) x
         evalZ (polyDerivZ (polyScaleZ c p)) x = c * evalZ (polyDerivZ p) x
    2. Arbitrary-degree polynomial product rule:
         evalZ (polyDerivZ (polyMulZ u v)) x =
           evalZ (polyDerivZ u) x * evalZ v x + evalZ u x * evalZ (polyDerivZ v) x
    3. Zero-derivative implies constant polynomial (all degrees):
         allZeroZ (polyDerivZ p) -> forall a b : Int, evalZ p b = evalZ p a
    4. Exact Chasles FTC interval additivity & reversal:
         (F(b) - F(a)) + (F(c) - F(b)) = F(c) - F(a)
    5. Exact definite Integration-by-Parts formula (arbitrary degree):
         If `F' = u * v'` and `G' = u' * v` (meaning `allZeroZ (polyDerivZ (F + G - u*v))`),
         then `F(b) - F(a) = (u(b)*v(b) - u(a)*v(a)) - (G(b) - G(a))`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyRemainderFactorCert

namespace RustMath.Cert

/-- Polynomial addition over `Z[x]` (ascending coefficients). -/
def polyAddZ : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAddZ ps qs

/-- Polynomial negation over `Z[x]`. -/
def polyNegZ : List Int → List Int
  | [] => []
  | a :: ps => (-a) :: polyNegZ ps

/-- Polynomial subtraction `p - q` over `Z[x]`. -/
def polySubZ (p q : List Int) : List Int := polyAddZ p (polyNegZ q)

/-- Scalar multiplication `c * p` over `Z[x]`. -/
def polyScaleZ (c : Int) : List Int → List Int
  | [] => []
  | a :: ps => (c * a) :: polyScaleZ c ps

/-- Polynomial multiplication `p * q` over `Z[x]`. -/
def polyMulZ : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ ps q)

/-- Formal derivative helper scaling coefficient `k` by `idx + k`. -/
def polyDerivAuxZ (idx : Nat) : List Int → List Int
  | [] => []
  | a :: ps => ((idx : Int) * a) :: polyDerivAuxZ (idx + 1) ps

/-- Formal polynomial derivative `d/dx (a_0 + a_1 x + ...)` over `Z[x]`. -/
def polyDerivZ : List Int → List Int
  | [] => []
  | _ :: ps => polyDerivAuxZ 1 ps

/-- Predicate asserting every coefficient in a polynomial list is zero. -/
def allZeroZ : List Int → Prop
  | [] => True
  | a :: ps => a = 0 ∧ allZeroZ ps

theorem evalZ_add (p q : List Int) (x : Int) :
    evalZ (polyAddZ p q) x = evalZ p x + evalZ q x := by
  induction p generalizing q with
  | nil =>
    simp [polyAddZ, evalZ]
  | cons a ps ih =>
    cases q with
    | nil =>
      simp [polyAddZ, evalZ]
    | cons b qs =>
      change (a + b) + x * evalZ (polyAddZ ps qs) x = (a + x * evalZ ps x) + (b + x * evalZ qs x)
      rw [ih qs, Int.mul_add]
      omega

theorem evalZ_neg (p : List Int) (x : Int) :
    evalZ (polyNegZ p) x = -(evalZ p x) := by
  induction p with
  | nil =>
    unfold polyNegZ evalZ
    simp
  | cons a ps ih =>
    unfold polyNegZ evalZ
    rw [ih, Int.mul_neg]
    omega

theorem evalZ_sub (p q : List Int) (x : Int) :
    evalZ (polySubZ p q) x = evalZ p x - evalZ q x := by
  unfold polySubZ
  rw [evalZ_add, evalZ_neg]
  omega

theorem evalZ_scale (c : Int) (p : List Int) (x : Int) :
    evalZ (polyScaleZ c p) x = c * evalZ p x := by
  induction p with
  | nil =>
    unfold polyScaleZ evalZ
    simp
  | cons a ps ih =>
    unfold polyScaleZ evalZ
    rw [ih, Int.mul_add]
    have hcomm : x * (c * evalZ ps x) = c * (x * evalZ ps x) := by ac_rfl
    omega

theorem evalZ_mul (p q : List Int) (x : Int) :
    evalZ (polyMulZ p q) x = evalZ p x * evalZ q x := by
  induction p with
  | nil =>
    unfold polyMulZ evalZ
    simp
  | cons a ps ih =>
    unfold polyMulZ
    rw [evalZ_add, evalZ_scale]
    change a * evalZ q x + (0 + x * evalZ (polyMulZ ps q) x) = (a + x * evalZ ps x) * evalZ q x
    rw [ih, Int.add_mul]
    have hcomm : x * (evalZ ps x * evalZ q x) = x * evalZ ps x * evalZ q x := by ac_rfl
    omega

private theorem evalZ_derivAux_shift (k : Nat) (p : List Int) (x : Int) :
    evalZ (polyDerivAuxZ (k + 1) p) x = evalZ (polyDerivAuxZ k p) x + evalZ p x := by
  induction p generalizing k with
  | nil =>
    unfold polyDerivAuxZ evalZ
    simp
  | cons a ps ih =>
    unfold polyDerivAuxZ evalZ
    rw [ih (k + 1), Int.mul_add]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul]
    omega

/-- Helper: `d/dx (x * p(x)) = p(x) + x * p'(x)`. -/
theorem evalZ_deriv_cons_zero (p : List Int) (x : Int) :
    evalZ (polyDerivZ (0 :: p)) x = evalZ p x + x * evalZ (polyDerivZ p) x := by
  cases p with
  | nil =>
    unfold polyDerivZ polyDerivAuxZ evalZ
    simp
  | cons a ps =>
    change ((1 : Nat) : Int) * a + x * evalZ (polyDerivAuxZ 2 ps) x =
      (a + x * evalZ ps x) + x * evalZ (polyDerivAuxZ 1 ps) x
    rw [evalZ_derivAux_shift 1 ps x, Int.mul_add]
    have h1 : ((1 : Nat) : Int) * a = a := Int.one_mul a
    omega

private theorem evalZ_derivAux_add (k : Nat) (p q : List Int) (x : Int) :
    evalZ (polyDerivAuxZ k (polyAddZ p q)) x =
      evalZ (polyDerivAuxZ k p) x + evalZ (polyDerivAuxZ k q) x := by
  induction p generalizing k q with
  | nil =>
    simp [polyAddZ, polyDerivAuxZ, evalZ]
  | cons a ps ih =>
    cases q with
    | nil =>
      simp [polyAddZ, polyDerivAuxZ, evalZ]
    | cons b qs =>
      change (k : Int) * (a + b) + x * evalZ (polyDerivAuxZ (k + 1) (polyAddZ ps qs)) x =
        ((k : Int) * a + x * evalZ (polyDerivAuxZ (k + 1) ps) x) +
        ((k : Int) * b + x * evalZ (polyDerivAuxZ (k + 1) qs) x)
      rw [ih (k + 1) qs, Int.mul_add, Int.mul_add]
      omega

/-- 1a. Derivative additivity over `Z[x]`: `(p + q)'(x) = p'(x) + q'(x)`. -/
theorem evalZ_deriv_add (p q : List Int) (x : Int) :
    evalZ (polyDerivZ (polyAddZ p q)) x =
      evalZ (polyDerivZ p) x + evalZ (polyDerivZ q) x := by
  cases p with
  | nil =>
    simp [polyAddZ, polyDerivZ, evalZ]
  | cons a ps =>
    cases q with
    | nil =>
      simp [polyAddZ, polyDerivZ, evalZ]
    | cons b qs =>
      unfold polyAddZ polyDerivZ
      exact evalZ_derivAux_add 1 ps qs x

private theorem evalZ_derivAux_scale (k : Nat) (c : Int) (p : List Int) (x : Int) :
    evalZ (polyDerivAuxZ k (polyScaleZ c p)) x = c * evalZ (polyDerivAuxZ k p) x := by
  induction p generalizing k with
  | nil =>
    unfold polyScaleZ polyDerivAuxZ evalZ
    simp
  | cons a ps ih =>
    unfold polyScaleZ polyDerivAuxZ evalZ
    rw [ih (k + 1), Int.mul_add]
    have h1 : (k : Int) * (c * a) = c * ((k : Int) * a) := by ac_rfl
    have h2 : x * (c * evalZ (polyDerivAuxZ (k + 1) ps) x) =
        c * (x * evalZ (polyDerivAuxZ (k + 1) ps) x) := by ac_rfl
    omega

/-- 1b. Derivative homogeneity over `Z[x]`: `(c * p)'(x) = c * p'(x)`. -/
theorem evalZ_deriv_scale (c : Int) (p : List Int) (x : Int) :
    evalZ (polyDerivZ (polyScaleZ c p)) x = c * evalZ (polyDerivZ p) x := by
  cases p with
  | nil =>
    unfold polyScaleZ polyDerivZ evalZ
    simp
  | cons a ps =>
    unfold polyScaleZ polyDerivZ
    exact evalZ_derivAux_scale 1 c ps x

/-- 2. Arbitrary-degree polynomial product rule:
       `(u * v)'(x) = u'(x) * v(x) + u(x) * v'(x)`. -/
theorem evalZ_deriv_mul (u v : List Int) (x : Int) :
    evalZ (polyDerivZ (polyMulZ u v)) x =
      evalZ (polyDerivZ u) x * evalZ v x + evalZ u x * evalZ (polyDerivZ v) x := by
  induction u with
  | nil =>
    unfold polyMulZ polyDerivZ evalZ
    simp
  | cons a ps ih =>
    unfold polyMulZ
    rw [evalZ_deriv_add, evalZ_deriv_scale, evalZ_deriv_cons_zero, evalZ_mul, ih]
    have hderiv_u : evalZ (polyDerivZ (a :: ps)) x =
        evalZ ps x + x * evalZ (polyDerivZ ps) x := by
      have h0 := evalZ_deriv_cons_zero ps x
      unfold polyDerivZ at h0 ⊢
      exact h0
    rw [hderiv_u]
    change a * evalZ (polyDerivZ v) x +
      (evalZ ps x * evalZ v x + x * (evalZ (polyDerivZ ps) x * evalZ v x + evalZ ps x * evalZ (polyDerivZ v) x)) =
      (evalZ ps x + x * evalZ (polyDerivZ ps) x) * evalZ v x + (a + x * evalZ ps x) * evalZ (polyDerivZ v) x
    have hR1 : (evalZ ps x + x * evalZ (polyDerivZ ps) x) * evalZ v x =
        evalZ ps x * evalZ v x + x * (evalZ (polyDerivZ ps) x * evalZ v x) := by
      rw [Int.add_mul]; congr 1; ac_rfl
    have hR2 : (a + x * evalZ ps x) * evalZ (polyDerivZ v) x =
        a * evalZ (polyDerivZ v) x + x * (evalZ ps x * evalZ (polyDerivZ v) x) := by
      rw [Int.add_mul]; congr 1; ac_rfl
    rw [Int.mul_add, hR1, hR2]
    omega

private theorem allZeroZ_of_derivAux {k : Nat} (hk : k ≥ 1) {p : List Int}
    (hz : allZeroZ (polyDerivAuxZ k p)) : allZeroZ p := by
  induction p generalizing k with
  | nil => trivial
  | cons a ps ih =>
    unfold polyDerivAuxZ allZeroZ at hz
    rcases hz with ⟨ha, hps⟩
    have ha0 : a = 0 := by
      rcases Int.mul_eq_zero.mp ha with hk0 | ha0
      · omega
      · exact ha0
    exact ⟨ha0, ih (by omega) hps⟩

private theorem evalZ_zero_of_allZeroZ {p : List Int} (h : allZeroZ p) (x : Int) :
    evalZ p x = 0 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    rcases h with ⟨ha, hps⟩
    unfold evalZ
    rw [ha, ih hps]
    simp

/-- 3. Zero-derivative constancy theorem (arbitrary degree):
       if every coefficient of `p'` is zero, then `p(b) = p(a)` for all `a, b`. -/
theorem evalZ_const_of_deriv_zero {p : List Int} (hz : allZeroZ (polyDerivZ p)) (a b : Int) :
    evalZ p b = evalZ p a := by
  cases p with
  | nil => rfl
  | cons c ps =>
    unfold polyDerivZ at hz
    have htail : allZeroZ ps := allZeroZ_of_derivAux (by omega) hz
    unfold evalZ
    rw [evalZ_zero_of_allZeroZ htail b, evalZ_zero_of_allZeroZ htail a]
    simp

/-- 4. Chasles FTC interval additivity: `(F(b) - F(a)) + (F(c) - F(b)) = F(c) - F(a)`. -/
theorem ftc_chasles_add (F : List Int) (a b c : Int) :
    (evalZ F b - evalZ F a) + (evalZ F c - evalZ F b) = evalZ F c - evalZ F a := by
  omega

/-- 5. Arbitrary-degree definite Integration by Parts:
       if `F + G - u * v` has identically zero derivative (i.e. `F' = u * v'` and `G' = u' * v`),
       then `F(b) - F(a) = (u(b)*v(b) - u(a)*v(a)) - (G(b) - G(a))`. -/
theorem definite_ibp_exact {u v F G : List Int}
    (hibp : allZeroZ (polyDerivZ (polySubZ (polyAddZ F G) (polyMulZ u v))))
    (a b : Int) :
    evalZ F b - evalZ F a =
      (evalZ u b * evalZ v b - evalZ u a * evalZ v a) - (evalZ G b - evalZ G a) := by
  have hconst := evalZ_const_of_deriv_zero hibp a b
  rw [evalZ_sub, evalZ_add, evalZ_mul, evalZ_sub, evalZ_add, evalZ_mul] at hconst
  omega

end RustMath.Cert
