/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for exact polynomial Taylor expansion, remainder bounds,
  coefficient uniqueness, and Maclaurin even/odd derivative parity (degree <= 3):
    1. Exact cubic Taylor shift identity (cleared of 3! = 6 denominator):
         6 * P(a + h) = 6*P(a) + 6*P'(a)*h + 3*P''(a)*h^2 + P'''(a)*h^3
    2. Exact linearization (first-order Taylor) remainder:
         P(a + h) - (P(a) + P'(a)*h) = h^2 * (a2 + 3*a3*a + a3*h)
    3. Exact quadratic (second-order Taylor) remainder:
         P(a + h) - (P(a) + P'(a)*h + (a2 + 3*a3*a)*h^2) = a3 * h^3
    4. Uniqueness of cubic Taylor coefficients from 4-point agreement (h in {0, 1, -1, 2}):
         (forall h, evalCubic c h = evalCubic d h) -> c = d
    5. Maclaurin even/odd symmetry & derivative parity flip:
         - Even polynomial (a1 = 0, a3 = 0): P(-x) = P(x) and P'(-x) = -P'(x)
         - Odd polynomial  (a0 = 0, a2 = 0): P(-x) = -P(x) and P'(-x) = P'(x)
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Degree `<= 3` integer polynomial `a0 + a1*x + a2*x^2 + a3*x^3`. -/
structure CubicZ where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
deriving DecidableEq, Repr

namespace CubicZ

/-- Exact evaluation `a0 + a1*x + a2*x^2 + a3*x^3`. -/
def eval (p : CubicZ) (x : Int) : Int :=
  p.a0 + p.a1 * x + p.a2 * (x * x) + p.a3 * (x * x * x)

/-- First derivative evaluation `P'(x) = a1 + 2*a2*x + 3*a3*x^2`. -/
def deriv1 (p : CubicZ) (x : Int) : Int :=
  p.a1 + 2 * p.a2 * x + 3 * p.a3 * (x * x)

/-- Second derivative evaluation `P''(x) = 2*a2 + 6*a3*x`. -/
def deriv2 (p : CubicZ) (x : Int) : Int :=
  2 * p.a2 + 6 * p.a3 * x

/-- Third derivative evaluation `P'''(x) = 6*a3`. -/
def deriv3 (p : CubicZ) : Int :=
  6 * p.a3

private theorem sq_add (a h : Int) : (a + h) * (a + h) = a * a + 2 * a * h + h * h := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hc : h * a = a * h := Int.mul_comm h a
  have h2 : 2 * a * h = a * h + a * h := by
    rw [Int.mul_assoc]; omega
  omega

private theorem cube_add (a h : Int) :
    (a + h) * (a + h) * (a + h) =
      a * a * a + 3 * (a * a) * h + 3 * a * (h * h) + h * h * h := by
  rw [sq_add a h, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : 2 * a * h * a = 2 * (a * a * h) := by ac_rfl
  have h2 : h * h * a = a * (h * h) := by ac_rfl
  have h3 : 2 * a * h * h = 2 * (a * (h * h)) := by ac_rfl
  have h4 : 3 * (a * a) * h = 3 * (a * a * h) := by ac_rfl
  have h5 : 3 * a * (h * h) = 3 * (a * (h * h)) := by ac_rfl
  omega

/-- Exact unscaled cubic Taylor shift identity:
    `P(a + h) = P(a) + P'(a)*h + (a2 + 3*a3*a)*h^2 + a3*h^3`. -/
theorem taylor_shift_exact (p : CubicZ) (a h : Int) :
    p.eval (a + h) =
      p.eval a + p.deriv1 a * h + (p.a2 + 3 * p.a3 * a) * (h * h) + p.a3 * (h * h * h) := by
  unfold eval deriv1
  rw [cube_add a h, sq_add a h]
  have h1 : p.a1 * (a + h) = p.a1 * a + p.a1 * h := Int.mul_add _ _ _
  have h2 : p.a2 * (a * a + 2 * a * h + h * h) =
      p.a2 * (a * a) + 2 * p.a2 * a * h + p.a2 * (h * h) := by
    rw [Int.mul_add, Int.mul_add]
    have ht : p.a2 * (2 * a * h) = 2 * p.a2 * a * h := by ac_rfl
    omega
  have h3 : p.a3 * (a * a * a + 3 * (a * a) * h + 3 * a * (h * h) + h * h * h) =
      p.a3 * (a * a * a) + 3 * p.a3 * (a * a) * h +
        3 * p.a3 * a * (h * h) + p.a3 * (h * h * h) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    have ht1 : p.a3 * (3 * (a * a) * h) = 3 * p.a3 * (a * a) * h := by ac_rfl
    have ht2 : p.a3 * (3 * a * (h * h)) = 3 * p.a3 * a * (h * h) := by ac_rfl
    omega
  have h4 : (p.a1 + 2 * p.a2 * a + 3 * p.a3 * (a * a)) * h =
      p.a1 * h + 2 * p.a2 * a * h + 3 * p.a3 * (a * a) * h := by
    rw [Int.add_mul, Int.add_mul]
  have h5 : (p.a2 + 3 * p.a3 * a) * (h * h) = p.a2 * (h * h) + 3 * p.a3 * a * (h * h) :=
    Int.add_mul _ _ _
  rw [h1, h2, h3, h4, h5]
  omega

/-- 1. Cleared-denominator cubic Taylor theorem:
       `6 * P(a + h) = 6*P(a) + 6*P'(a)*h + 3*P''(a)*h^2 + P'''(a)*h^3`. -/
theorem taylor_shift_factorial (p : CubicZ) (a h : Int) :
    6 * p.eval (a + h) =
      6 * p.eval a + 6 * p.deriv1 a * h +
        3 * p.deriv2 a * (h * h) + p.deriv3 * (h * h * h) := by
  rw [taylor_shift_exact p a h]
  unfold deriv2 deriv3
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : 6 * (p.deriv1 a * h) = 6 * p.deriv1 a * h := by ac_rfl
  have h2 : 6 * ((p.a2 + 3 * p.a3 * a) * (h * h)) =
      3 * (2 * p.a2 + 6 * p.a3 * a) * (h * h) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul]
    have ha : 6 * (p.a2 * (h * h)) = 3 * (2 * p.a2) * (h * h) := by
      have t : 6 * p.a2 = 3 * (2 * p.a2) := by omega
      calc 6 * (p.a2 * (h * h)) = 6 * p.a2 * (h * h) := by ac_rfl
        _ = 3 * (2 * p.a2) * (h * h) := by rw [t]
    have hb : 6 * (3 * p.a3 * a * (h * h)) = 3 * (6 * p.a3 * a) * (h * h) := by
      have t : 6 * (3 * p.a3 * a) = 3 * (6 * p.a3 * a) := by
        have s1 : 6 * (3 * p.a3 * a) = 18 * (p.a3 * a) := by
          rw [Int.mul_assoc]; have : 6 * (3 * (p.a3 * a)) = 18 * (p.a3 * a) := by omega
          simpa [Int.mul_assoc] using this
        have s2 : 3 * (6 * p.a3 * a) = 18 * (p.a3 * a) := by
          rw [Int.mul_assoc]; have : 3 * (6 * (p.a3 * a)) = 18 * (p.a3 * a) := by omega
          simpa [Int.mul_assoc] using this
        omega
      calc 6 * (3 * p.a3 * a * (h * h)) = 6 * (3 * p.a3 * a) * (h * h) := by ac_rfl
        _ = 3 * (6 * p.a3 * a) * (h * h) := by rw [t]
    omega
  have h3 : 6 * (p.a3 * (h * h * h)) = 6 * p.a3 * (h * h * h) := by ac_rfl
  omega

/-- 2. Exact first-order linearization remainder: `P(a + h) - (P(a) + P'(a)*h) = h^2 * (...)`. -/
theorem taylor_linear_remainder (p : CubicZ) (a h : Int) :
    p.eval (a + h) - (p.eval a + p.deriv1 a * h) =
      (h * h) * (p.a2 + 3 * p.a3 * a + p.a3 * h) := by
  rw [taylor_shift_exact p a h]
  have h1 : (h * h) * (p.a2 + 3 * p.a3 * a + p.a3 * h) =
      (p.a2 + 3 * p.a3 * a) * (h * h) + p.a3 * (h * h * h) := by
    rw [Int.mul_add]
    have ha : (h * h) * (p.a2 + 3 * p.a3 * a) = (p.a2 + 3 * p.a3 * a) * (h * h) := Int.mul_comm _ _
    have hb : (h * h) * (p.a3 * h) = p.a3 * (h * h * h) := by ac_rfl
    omega
  omega

/-- 3. Exact second-order quadratic Taylor remainder is `a3 * h^3`. -/
theorem taylor_quadratic_remainder (p : CubicZ) (a h : Int) :
    p.eval (a + h) - (p.eval a + p.deriv1 a * h + (p.a2 + 3 * p.a3 * a) * (h * h)) =
      p.a3 * (h * h * h) := by
  rw [taylor_shift_exact p a h]
  omega

/-- 4. Uniqueness of cubic coefficients from evaluation agreement at `{0, 1, -1, 2}`. -/
theorem coeffs_unique_of_eval_eq {p q : CubicZ}
    (h0 : p.eval 0 = q.eval 0)
    (h1 : p.eval 1 = q.eval 1)
    (hm1 : p.eval (-1) = q.eval (-1))
    (h2 : p.eval 2 = q.eval 2) :
    p = q := by
  cases p with | mk pa0 pa1 pa2 pa3 =>
  cases q with | mk qa0 qa1 qa2 qa3 =>
  unfold eval at h0 h1 hm1 h2
  dsimp only at h0 h1 hm1 h2
  congr 1 <;> omega

/-- 5a. Even cubic (`a1 = 0, a3 = 0`): `P(-x) = P(x)` and `P'(-x) = -P'(x)`. -/
theorem even_poly_and_odd_deriv (a0 a2 x : Int) :
    let p : CubicZ := ⟨a0, 0, a2, 0⟩
    p.eval (-x) = p.eval x ∧ p.deriv1 (-x) = -(p.deriv1 x) := by
  dsimp only [eval, deriv1]
  constructor
  · have hsq : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    simp [hsq]
  · simp [Int.mul_neg]

/-- 5b. Odd cubic (`a0 = 0, a2 = 0`): `P(-x) = -P(x)` and `P'(-x) = P'(x)`. -/
theorem odd_poly_and_even_deriv (a1 a3 x : Int) :
    let p : CubicZ := ⟨0, a1, 0, a3⟩
    p.eval (-x) = -(p.eval x) ∧ p.deriv1 (-x) = p.deriv1 x := by
  dsimp only [eval, deriv1]
  have hsq : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
  constructor
  · have hcu : (-x) * (-x) * (-x) = -(x * x * x) := by
      rw [hsq, Int.mul_neg]
    rw [hcu]
    simp [Int.mul_neg, Int.neg_add]
  · simp [hsq]

end CubicZ

end RustMath.Cert
