/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive formal proofs for focal-directrix and asymptotic geometry of conic sections:
    1. Parabola focus-directrix equivalence:
         (x - p)^2 + y^2 = (x + p)^2  <->  y^2 = 4 * p * x
    2. Ellipse focal-radius identities (with a^2 = b^2 + c^2):
         b^2 * x^2 + a^2 * y^2 = a^2 * b^2  ->
           a^2 * ((x - c)^2 + y^2) = (a^2 - c * x)^2   and
           a^2 * ((x + c)^2 + y^2) = (a^2 + c * x)^2
    3. Hyperbola focal-radius & asymptote non-intersection (with c^2 = a^2 + b^2):
         b^2 * x^2 - a^2 * y^2 = a^2 * b^2  ->
           a^2 * ((x - c)^2 + y^2) = (c * x - a^2)^2
         a != 0 -> b != 0 -> b^2 * x^2 - a^2 * y^2 = a^2 * b^2 ->
           b * x - a * y != 0 /\ b * x + a * y != 0
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- 1. Parabola focus-directrix equivalence: `dist^2((x, y), (p, 0)) = (x + p)^2 <-> y^2 = 4*p*x`. -/
theorem parabola_focus_directrix_iff (p x y : Int) :
    (x - p) * (x - p) + y * y = (x + p) * (x + p) ↔ y * y = 4 * p * x := by
  have hl : (x - p) * (x - p) = x * x - 2 * (p * x) + p * p := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : x * p = p * x := Int.mul_comm x p
    omega
  have hr : (x + p) * (x + p) = x * x + 2 * (p * x) + p * p := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : x * p = p * x := Int.mul_comm x p
    omega
  have h4 : 4 * p * x = 4 * (p * x) := by ac_rfl
  rw [hl, hr, h4]
  omega

/-- 2a. Ellipse right-focus radius identity: `a^2 * ((x - c)^2 + y^2) = (a^2 - c*x)^2`. -/
theorem ellipse_right_focal_radius_sq {a b c x y : Int}
    (hfoc : a * a = b * b + c * c)
    (hon : b * b * (x * x) + a * a * (y * y) = a * a * (b * b)) :
    a * a * ((x - c) * (x - c) + y * y) = (a * a - c * x) * (a * a - c * x) := by
  have hy : a * a * (y * y) = a * a * (b * b) - b * b * (x * x) := by omega
  have hmul : a * a * ((x - c) * (x - c) + y * y) =
      a * a * ((x - c) * (x - c)) + a * a * (y * y) := Int.mul_add _ _ _
  rw [hmul, hy]
  have hb2 : b * b = a * a - c * c := by omega
  rw [hb2]
  simp only [Int.sub_mul, Int.mul_sub]
  have e1 : a * a * (x * c) = a * a * (c * x) := by ac_rfl
  have e2 : a * a * (c * x) = c * x * (a * a) := by ac_rfl
  have e3 : a * a * (c * c) = a * a * (c * c) := rfl
  have e4 : c * c * (x * x) = c * x * (c * x) := by ac_rfl
  omega

/-- 2b. Ellipse left-focus radius identity: `a^2 * ((x + c)^2 + y^2) = (a^2 + c*x)^2`. -/
theorem ellipse_left_focal_radius_sq {a b c x y : Int}
    (hfoc : a * a = b * b + c * c)
    (hon : b * b * (x * x) + a * a * (y * y) = a * a * (b * b)) :
    a * a * ((x + c) * (x + c) + y * y) = (a * a + c * x) * (a * a + c * x) := by
  have hneg_foc : a * a = b * b + (-c) * (-c) := by
    simpa [Int.neg_mul, Int.mul_neg] using hfoc
  have h := ellipse_right_focal_radius_sq (c := -c) hneg_foc hon
  have hl : (x - -c) = x + c := by omega
  have hr : (a * a - (-c) * x) = a * a + c * x := by
    rw [Int.neg_mul]; omega
  rw [hl, hr] at h
  exact h

/-- 3a. Hyperbola right-focus radius identity: `a^2 * ((x - c)^2 + y^2) = (c*x - a^2)^2`. -/
theorem hyperbola_right_focal_radius_sq {a b c x y : Int}
    (hfoc : c * c = a * a + b * b)
    (hon : b * b * (x * x) - a * a * (y * y) = a * a * (b * b)) :
    a * a * ((x - c) * (x - c) + y * y) = (c * x - a * a) * (c * x - a * a) := by
  have hy : a * a * (y * y) = b * b * (x * x) - a * a * (b * b) := by omega
  have hmul : a * a * ((x - c) * (x - c) + y * y) =
      a * a * ((x - c) * (x - c)) + a * a * (y * y) := Int.mul_add _ _ _
  rw [hmul, hy]
  have hb2 : b * b = c * c - a * a := by omega
  rw [hb2]
  simp only [Int.sub_mul, Int.mul_sub]
  have e1 : a * a * (x * c) = a * a * (c * x) := by ac_rfl
  have e2 : a * a * (c * x) = c * x * (a * a) := by ac_rfl
  have e3 : c * c * (x * x) = c * x * (c * x) := by ac_rfl
  omega

/-- 3b. Hyperbola never intersects its asymptotes `b*x = ±a*y` when `a != 0` and `b != 0`. -/
theorem hyperbola_avoids_asymptotes {a b x y : Int}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hon : b * b * (x * x) - a * a * (y * y) = a * a * (b * b)) :
    b * x - a * y ≠ 0 ∧ b * x + a * y ≠ 0 := by
  have hfac : (b * x - a * y) * (b * x + a * y) = a * a * (b * b) := by
    have hdiff : (b * x - a * y) * (b * x + a * y) = b * b * (x * x) - a * a * (y * y) := by
      simp only [Int.sub_mul, Int.mul_add]
      have e1 : b * x * (b * x) = b * b * (x * x) := by ac_rfl
      have e2 : a * y * (a * y) = a * a * (y * y) := by ac_rfl
      have e3 : b * x * (a * y) = a * y * (b * x) := by ac_rfl
      omega
    omega
  have hab_nz : a * a * (b * b) ≠ 0 := by
    intro hz
    rcases Int.mul_eq_zero.mp hz with ha2 | hb2
    · rcases Int.mul_eq_zero.mp ha2 with h | h <;> exact ha h
    · rcases Int.mul_eq_zero.mp hb2 with h | h <;> exact hb h
  constructor
  · intro h0; rw [h0, Int.zero_mul] at hfac; exact hab_nz hfac.symm
  · intro h0; rw [h0, Int.mul_zero] at hfac; exact hab_nz hfac.symm

end RustMath.Cert
