/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for Lagrange Polynomial Interpolation, Vandermonde Uniqueness,
  Quadratic Mean-Value Secant-Tangent Identity, and Simpson's Rule Exactness on Cubics over Int:
    1. 2-point Lagrange linear interpolation: exactness at both nodes + uniqueness of line
    2. 3-point Lagrange quadratic interpolation: exactness at all 3 nodes + Vandermonde uniqueness
    3. Exact quadratic Mean Value Theorem: `P(b) - P(a) = (a2*(a+b) + a1) * (b - a)`
    4. Exact Simpson's quadrature rule for every cubic polynomial on `[m - h, m + h]`:
         `12 * (F(m+h) - F(m-h)) = 4 * h * (P(m-h) + 4*P(m) + P(m+h))`
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Vandermonde determinant for 3 nodes `(x0, x1, x2)`. -/
def vandermonde3 (x0 x1 x2 : Int) : Int :=
  (x0 - x1) * (x0 - x2) * (x1 - x2)

/-- Numerator of 2-point Lagrange interpolant (shared denominator `x0 - x1`). -/
def lagrange2Num (x0 y0 x1 y1 x : Int) : Int :=
  y0 * (x - x1) - y1 * (x - x0)

/-- Numerator of 3-point Lagrange interpolant (shared denominator `vandermonde3 x0 x1 x2`). -/
def lagrange3Num (x0 y0 x1 y1 x2 y2 x : Int) : Int :=
  y0 * ((x1 - x2) * (x - x1) * (x - x2))
    - y1 * ((x0 - x2) * (x - x0) * (x - x2))
    + y2 * ((x0 - x1) * (x - x0) * (x - x1))

/-- 1a. Exactness of 2-point Lagrange interpolation at both nodes. -/
theorem lagrange2_exact_nodes (x0 y0 x1 y1 : Int) :
    lagrange2Num x0 y0 x1 y1 x0 = (x0 - x1) * y0 ∧
    lagrange2Num x0 y0 x1 y1 x1 = (x0 - x1) * y1 := by
  unfold lagrange2Num
  constructor
  · have h : x0 - x0 = 0 := by omega
    rw [h, Int.mul_zero, Int.sub_zero, Int.mul_comm]
  · have h : x1 - x1 = 0 := by omega
    rw [h, Int.mul_zero, Int.zero_sub]
    have h1 : x1 - x0 = -(x0 - x1) := by omega
    rw [h1, Int.mul_neg, Int.neg_neg, Int.mul_comm]

/-- 1b. Uniqueness of linear interpolation: every line `a*x + b` through `(x0, y0), (x1, y1)`
        satisfies `(x0 - x1) * (a*x + b) = lagrange2Num x0 y0 x1 y1 x` everywhere. -/
theorem lagrange2_linear_unique {x0 y0 x1 y1 a b : Int}
    (h0 : a * x0 + b = y0) (h1 : a * x1 + b = y1) (x : Int) :
    (x0 - x1) * (a * x + b) = lagrange2Num x0 y0 x1 y1 x := by
  unfold lagrange2Num
  rw [← h0, ← h1]
  have hL : (x0 - x1) * (a * x + b) = a * x0 * x + b * x0 - a * x1 * x - b * x1 := by
    simp only [Int.sub_mul, Int.mul_add]
    have e1 : x0 * (a * x) = a * x0 * x := by rw [← Int.mul_assoc, Int.mul_comm x0 a]
    have e2 : x1 * (a * x) = a * x1 * x := by rw [← Int.mul_assoc, Int.mul_comm x1 a]
    rw [e1, e2, Int.mul_comm x0 b, Int.mul_comm x1 b]
    omega
  have hR : (a * x0 + b) * (x - x1) - (a * x1 + b) * (x - x0) =
      a * x0 * x + b * x0 - a * x1 * x - b * x1 := by
    simp only [Int.add_mul, Int.mul_sub]
    have e1 : a * x0 * x1 = a * x1 * x0 := by
      rw [Int.mul_assoc, Int.mul_comm x0 x1, ← Int.mul_assoc]
    rw [e1]
    omega
  rw [hL, hR]

/-- 2a. Exactness of 3-point Lagrange interpolation at all 3 nodes. -/
theorem lagrange3_exact_nodes (x0 y0 x1 y1 x2 y2 : Int) :
    lagrange3Num x0 y0 x1 y1 x2 y2 x0 = vandermonde3 x0 x1 x2 * y0 ∧
    lagrange3Num x0 y0 x1 y1 x2 y2 x1 = vandermonde3 x0 x1 x2 * y1 ∧
    lagrange3Num x0 y0 x1 y1 x2 y2 x2 = vandermonde3 x0 x1 x2 * y2 := by
  unfold lagrange3Num vandermonde3
  refine ⟨?_, ?_, ?_⟩
  · have hz : x0 - x0 = 0 := by omega
    rw [hz]
    simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
    rw [Int.mul_comm y0, Int.mul_assoc (x1 - x2), Int.mul_comm (x1 - x2), Int.mul_assoc]
  · have hz : x1 - x1 = 0 := by omega
    rw [hz]
    simp only [Int.mul_zero, Int.zero_mul, Int.zero_sub, Int.add_zero]
    have hneg : x1 - x0 = -(x0 - x1) := by omega
    rw [hneg, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.mul_comm y1, Int.mul_comm (x0 - x2) (x0 - x1)]
  · have hz : x2 - x2 = 0 := by omega
    rw [hz]
    simp only [Int.mul_zero, Int.sub_zero, Int.zero_add]
    have h1 : x2 - x0 = -(x0 - x2) := by omega
    have h2 : x2 - x1 = -(x1 - x2) := by omega
    rw [h1, h2, Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm y2]

/-- 2b. Vandermonde non-vanishing for pairwise distinct nodes. -/
theorem vandermonde3_ne_zero {x0 x1 x2 : Int}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    vandermonde3 x0 x1 x2 ≠ 0 := by
  unfold vandermonde3
  have d01 : x0 - x1 ≠ 0 := by omega
  have d02 : x0 - x2 ≠ 0 := by omega
  have d12 : x1 - x2 ≠ 0 := by omega
  exact Int.mul_ne_zero (Int.mul_ne_zero d01 d02) d12

/-- 2c. Quadratic uniqueness: if `a*x^2 + b*x + c` vanishes at 3 pairwise distinct integers,
        then all coefficients `a = 0, b = 0, c = 0`. -/
theorem quadratic_three_roots_zero {a b c x0 x1 x2 : Int}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2)
    (r0 : a * (x0 * x0) + b * x0 + c = 0)
    (r1 : a * (x1 * x1) + b * x1 + c = 0)
    (r2 : a * (x2 * x2) + b * x2 + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h10 : (x1 - x0) * (a * (x1 + x0) + b) = 0 := by
    have hdiff : (a * (x1 * x1) + b * x1 + c) - (a * (x0 * x0) + b * x0 + c) = 0 := by omega
    have hfac : (x1 - x0) * (a * (x1 + x0) + b) =
        (a * (x1 * x1) + b * x1 + c) - (a * (x0 * x0) + b * x0 + c) := by
      simp only [Int.mul_add, Int.sub_mul]
      have e1 : x1 * (a * x1) = a * (x1 * x1) := by rw [← Int.mul_assoc, Int.mul_comm x1 a, Int.mul_assoc]
      have e2 : x0 * (a * x0) = a * (x0 * x0) := by rw [← Int.mul_assoc, Int.mul_comm x0 a, Int.mul_assoc]
      have e3 : x1 * (a * x0) = x0 * (a * x1) := by
        rw [← Int.mul_assoc, Int.mul_comm x1 a, Int.mul_assoc, Int.mul_comm x1 x0,
          ← Int.mul_assoc, Int.mul_comm a x0, Int.mul_assoc]
      rw [e1, e2, e3, Int.mul_comm x1 b, Int.mul_comm x0 b]
      omega
    rw [hfac, hdiff]
  have h20 : (x2 - x0) * (a * (x2 + x0) + b) = 0 := by
    have hdiff : (a * (x2 * x2) + b * x2 + c) - (a * (x0 * x0) + b * x0 + c) = 0 := by omega
    have hfac : (x2 - x0) * (a * (x2 + x0) + b) =
        (a * (x2 * x2) + b * x2 + c) - (a * (x0 * x0) + b * x0 + c) := by
      simp only [Int.mul_add, Int.sub_mul]
      have e1 : x2 * (a * x2) = a * (x2 * x2) := by rw [← Int.mul_assoc, Int.mul_comm x2 a, Int.mul_assoc]
      have e2 : x0 * (a * x0) = a * (x0 * x0) := by rw [← Int.mul_assoc, Int.mul_comm x0 a, Int.mul_assoc]
      have e3 : x2 * (a * x0) = x0 * (a * x2) := by
        rw [← Int.mul_assoc, Int.mul_comm x2 a, Int.mul_assoc, Int.mul_comm x2 x0,
          ← Int.mul_assoc, Int.mul_comm a x0, Int.mul_assoc]
      rw [e1, e2, e3, Int.mul_comm x2 b, Int.mul_comm x0 b]
      omega
    rw [hfac, hdiff]
  have d10 : x1 - x0 ≠ 0 := by omega
  have d20 : x2 - x0 ≠ 0 := by omega
  have d21 : x2 - x1 ≠ 0 := by omega
  have s1 : a * (x1 + x0) + b = 0 := (Int.mul_eq_zero.mp h10).resolve_left d10
  have s2 : a * (x2 + x0) + b = 0 := (Int.mul_eq_zero.mp h20).resolve_left d20
  have ha_mul : a * (x2 - x1) = 0 := by
    have hsub : (a * (x2 + x0) + b) - (a * (x1 + x0) + b) = 0 := by omega
    have hexp : a * (x2 - x1) = (a * (x2 + x0) + b) - (a * (x1 + x0) + b) := by
      simp only [Int.mul_sub, Int.mul_add]
      omega
    rw [hexp, hsub]
  have ha : a = 0 := (Int.mul_eq_zero.mp ha_mul).resolve_right d21
  subst ha
  simp only [Int.zero_mul, Int.zero_add] at s1 r0
  exact ⟨rfl, s1, by rw [s1, Int.zero_mul, Int.zero_add] at r0; exact r0⟩

/-- 3. Exact Quadratic Mean Value Theorem (Secant = Midpoint Tangent):
       for every quadratic `P(x) = a*x^2 + b*x + c`,
       `P(x1) - P(x0) = (a*(x0 + x1) + b) * (x1 - x0)`. -/
theorem quadratic_mean_value_exact (a b c x0 x1 : Int) :
    (a * (x1 * x1) + b * x1 + c) - (a * (x0 * x0) + b * x0 + c) =
      (a * (x0 + x1) + b) * (x1 - x0) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
  have e1 : a * x0 * x1 = a * x1 * x0 := by
    rw [Int.mul_assoc, Int.mul_comm x0 x1, ← Int.mul_assoc]
  rw [Int.mul_assoc a x1 x1, Int.mul_assoc a x0 x0, e1]
  omega

/-- Cubic polynomial evaluation `c3*x^3 + c2*x^2 + c1*x + c0`. -/
def evalCubic (c3 c2 c1 c0 x : Int) : Int :=
  c3 * (x * x * x) + c2 * (x * x) + c1 * x + c0

/-- 12x cleared antiderivative of `evalCubic c3 c2 c1 c0`:
    `12 * F(x) = 3*c3*x^4 + 4*c2*x^3 + 6*c1*x^2 + 12*c0*x`. -/
def antiderivCubic12 (c3 c2 c1 c0 x : Int) : Int :=
  3 * c3 * (x * x * x * x) + 4 * c2 * (x * x * x) + 6 * c1 * (x * x) + 12 * c0 * x

private theorem sq_expand_add (m h : Int) :
    (m + h) * (m + h) = m * m + 2 * (m * h) + h * h := by
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm h m]
  omega

private theorem sq_expand_sub (m h : Int) :
    (m - h) * (m - h) = m * m - 2 * (m * h) + h * h := by
  simp only [Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm h m]
  omega

private theorem cube_expand_add (m h : Int) :
    (m + h) * (m + h) * (m + h) =
      m * m * m + 3 * (m * m * h) + 3 * (m * (h * h)) + h * h * h := by
  rw [sq_expand_add]
  simp only [Int.add_mul, Int.mul_add]
  have e1 : 2 * (m * h) * m = 2 * (m * m * h) := by
    rw [Int.mul_assoc 2, Int.mul_assoc m h m, Int.mul_comm h m, ← Int.mul_assoc m m h]
  have e2 : 2 * (m * h) * h = 2 * (m * (h * h)) := by
    rw [Int.mul_assoc 2, Int.mul_assoc m h h]
  have e3 : h * h * m = m * (h * h) := by rw [Int.mul_comm]
  rw [e1, e2, e3]
  omega

private theorem cube_expand_sub (m h : Int) :
    (m - h) * (m - h) * (m - h) =
      m * m * m - 3 * (m * m * h) + 3 * (m * (h * h)) - h * h * h := by
  rw [sq_expand_sub]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
  have e1 : 2 * (m * h) * m = 2 * (m * m * h) := by
    rw [Int.mul_assoc 2, Int.mul_assoc m h m, Int.mul_comm h m, ← Int.mul_assoc m m h]
  have e2 : 2 * (m * h) * h = 2 * (m * (h * h)) := by
    rw [Int.mul_assoc 2, Int.mul_assoc m h h]
  have e3 : h * h * m = m * (h * h) := by rw [Int.mul_comm]
  rw [e1, e2, e3]
  omega

private theorem simpson_term_pow0 (m h : Int) :
    12 * (m + h) - 12 * (m - h) = 4 * h * (1 + 4 * 1 + 1) := by omega

private theorem simpson_term_pow1 (m h : Int) :
    6 * ((m + h) * (m + h)) - 6 * ((m - h) * (m - h)) =
      4 * h * ((m - h) + 4 * m + (m + h)) := by
  rw [sq_expand_add, sq_expand_sub]
  have hR : m - h + 4 * m + (m + h) = 6 * m := by omega
  rw [hR, Int.mul_assoc 4 h (6 * m), Int.mul_comm h (6 * m), Int.mul_assoc 6 m h]
  omega

private theorem simpson_term_pow2 (m h : Int) :
    4 * ((m + h) * (m + h) * (m + h)) - 4 * ((m - h) * (m - h) * (m - h)) =
      4 * h * ((m - h) * (m - h) + 4 * (m * m) + (m + h) * (m + h)) := by
  rw [cube_expand_add, cube_expand_sub, sq_expand_sub, sq_expand_add]
  have hsum : (m * m - 2 * (m * h) + h * h) + 4 * (m * m) + (m * m + 2 * (m * h) + h * h) =
      6 * (m * m) + 2 * (h * h) := by omega
  rw [hsum, Int.mul_add (4 * h)]
  have e1 : 4 * h * (6 * (m * m)) = 24 * (m * m * h) := by
    rw [Int.mul_assoc 4 h, Int.mul_comm h (6 * (m * m)), Int.mul_assoc 6 (m * m) h]
    omega
  have e2 : 4 * h * (2 * (h * h)) = 8 * (h * h * h) := by
    rw [Int.mul_assoc 4 h, Int.mul_comm h (2 * (h * h)), Int.mul_assoc 2 (h * h) h]
    omega
  rw [e1, e2]
  omega

private theorem simpson_term_pow3 (m h : Int) :
    3 * ((m + h) * (m + h) * (m + h) * (m + h)) -
      3 * ((m - h) * (m - h) * (m - h) * (m - h)) =
      4 * h * ((m - h) * (m - h) * (m - h) + 4 * (m * m * m) + (m + h) * (m + h) * (m + h)) := by
  rw [cube_expand_add, cube_expand_sub]
  have hsum : (m * m * m - 3 * (m * m * h) + 3 * (m * (h * h)) - h * h * h) +
      4 * (m * m * m) +
      (m * m * m + 3 * (m * m * h) + 3 * (m * (h * h)) + h * h * h) =
      6 * (m * m * m) + 6 * (m * (h * h)) := by omega
  rw [hsum, Int.mul_add (4 * h)]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  have f1 : m * m * h * m = m * m * m * h := by
    rw [Int.mul_assoc (m * m) h m, Int.mul_comm h m, ← Int.mul_assoc]
  have f2 : m * m * h * h = m * m * (h * h) := by rw [Int.mul_assoc]
  have f3 : m * (h * h) * m = m * m * (h * h) := by
    rw [Int.mul_assoc m (h * h) m, Int.mul_comm (h * h) m, ← Int.mul_assoc]
  have f4 : m * (h * h) * h = m * (h * h * h) := by rw [Int.mul_assoc]
  have f5 : h * h * h * m = m * (h * h * h) := by rw [Int.mul_comm]
  have f6 : 3 * (m * m * h) * m = 3 * (m * m * m * h) := by rw [Int.mul_assoc, f1]
  have f7 : 3 * (m * m * h) * h = 3 * (m * m * (h * h)) := by rw [Int.mul_assoc, f2]
  have f8 : 3 * (m * (h * h)) * m = 3 * (m * m * (h * h)) := by rw [Int.mul_assoc, f3]
  have f9 : 3 * (m * (h * h)) * h = 3 * (m * (h * h * h)) := by rw [Int.mul_assoc, f4]
  have f10 : 4 * h * (6 * (m * m * m)) = 24 * (m * m * m * h) := by
    rw [Int.mul_assoc 4 h, Int.mul_comm h (6 * (m * m * m)), Int.mul_assoc 6 (m * m * m) h]
    omega
  have f11 : 4 * h * (6 * (m * (h * h))) = 24 * (m * (h * h * h)) := by
    rw [Int.mul_assoc 4 h, Int.mul_comm h (6 * (m * (h * h))), Int.mul_assoc 6 (m * (h * h)) h, f4]
    omega
  rw [f6, f7, f8, f9, f5, f10, f11]
  omega

/-- 4. Exactness of Simpson's quadrature rule for EVERY cubic polynomial `c3*x^3 + c2*x^2 + c1*x + c0`
       on every symmetric interval `[m - h, m + h]`:
       `12 * ∫_{m-h}^{m+h} P(x) dx = 4 * h * (P(m - h) + 4 * P(m) + P(m + h))`. -/
theorem simpson_exact_for_cubic (c3 c2 c1 c0 m h : Int) :
    antiderivCubic12 c3 c2 c1 c0 (m + h) - antiderivCubic12 c3 c2 c1 c0 (m - h) =
      4 * h * (evalCubic c3 c2 c1 c0 (m - h) + 4 * evalCubic c3 c2 c1 c0 m +
        evalCubic c3 c2 c1 c0 (m + h)) := by
  unfold antiderivCubic12 evalCubic
  have h3 := congrArg (fun t => c3 * t) (simpson_term_pow3 m h)
  have h2 := congrArg (fun t => c2 * t) (simpson_term_pow2 m h)
  have h1 := congrArg (fun t => c1 * t) (simpson_term_pow1 m h)
  have h0 := congrArg (fun t => c0 * t) (simpson_term_pow0 m h)
  dsimp only at h3 h2 h1 h0
  have a3 : 3 * c3 * ((m + h) * (m + h) * (m + h) * (m + h)) -
      3 * c3 * ((m - h) * (m - h) * (m - h) * (m - h)) =
      4 * h * (c3 * ((m - h) * (m - h) * (m - h)) + 4 * (c3 * (m * m * m)) +
        c3 * ((m + h) * (m + h) * (m + h))) := by
    have l1 : 3 * c3 * ((m + h) * (m + h) * (m + h) * (m + h)) =
        c3 * (3 * ((m + h) * (m + h) * (m + h) * (m + h))) := by rw [Int.mul_comm 3 c3, Int.mul_assoc]
    have l2 : 3 * c3 * ((m - h) * (m - h) * (m - h) * (m - h)) =
        c3 * (3 * ((m - h) * (m - h) * (m - h) * (m - h))) := by rw [Int.mul_comm 3 c3, Int.mul_assoc]
    rw [l1, l2, ← Int.mul_sub, h3, ← Int.mul_assoc c3 (4 * h), Int.mul_comm c3 (4 * h),
      Int.mul_assoc (4 * h) c3]
    congr 1
    simp only [Int.mul_add]
    rw [← Int.mul_assoc c3 4, Int.mul_comm c3 4, Int.mul_assoc 4 c3]
  have a2 : 4 * c2 * ((m + h) * (m + h) * (m + h)) -
      4 * c2 * ((m - h) * (m - h) * (m - h)) =
      4 * h * (c2 * ((m - h) * (m - h)) + 4 * (c2 * (m * m)) + c2 * ((m + h) * (m + h))) := by
    have l1 : 4 * c2 * ((m + h) * (m + h) * (m + h)) =
        c2 * (4 * ((m + h) * (m + h) * (m + h))) := by rw [Int.mul_comm 4 c2, Int.mul_assoc]
    have l2 : 4 * c2 * ((m - h) * (m - h) * (m - h)) =
        c2 * (4 * ((m - h) * (m - h) * (m - h))) := by rw [Int.mul_comm 4 c2, Int.mul_assoc]
    rw [l1, l2, ← Int.mul_sub, h2, ← Int.mul_assoc c2 (4 * h), Int.mul_comm c2 (4 * h),
      Int.mul_assoc (4 * h) c2]
    congr 1
    simp only [Int.mul_add]
    rw [← Int.mul_assoc c2 4, Int.mul_comm c2 4, Int.mul_assoc 4 c2]
  have a1 : 6 * c1 * ((m + h) * (m + h)) - 6 * c1 * ((m - h) * (m - h)) =
      4 * h * (c1 * (m - h) + 4 * (c1 * m) + c1 * (m + h)) := by
    have l1 : 6 * c1 * ((m + h) * (m + h)) = c1 * (6 * ((m + h) * (m + h))) := by
      rw [Int.mul_comm 6 c1, Int.mul_assoc]
    have l2 : 6 * c1 * ((m - h) * (m - h)) = c1 * (6 * ((m - h) * (m - h))) := by
      rw [Int.mul_comm 6 c1, Int.mul_assoc]
    rw [l1, l2, ← Int.mul_sub, h1, ← Int.mul_assoc c1 (4 * h), Int.mul_comm c1 (4 * h),
      Int.mul_assoc (4 * h) c1]
    congr 1
    simp only [Int.mul_add]
    rw [← Int.mul_assoc c1 4, Int.mul_comm c1 4, Int.mul_assoc 4 c1]
  have a0 : 12 * c0 * (m + h) - 12 * c0 * (m - h) = 4 * h * (c0 + 4 * c0 + c0) := by
    have l1 : 12 * c0 * (m + h) = c0 * (12 * (m + h)) := by rw [Int.mul_comm 12 c0, Int.mul_assoc]
    have l2 : 12 * c0 * (m - h) = c0 * (12 * (m - h)) := by rw [Int.mul_comm 12 c0, Int.mul_assoc]
    rw [l1, l2, ← Int.mul_sub, h0, ← Int.mul_assoc c0 (4 * h), Int.mul_comm c0 (4 * h),
      Int.mul_assoc (4 * h) c0]
    congr 1
    omega
  simp only [Int.mul_add] at a3 a2 a1 a0 ⊢
  omega

end RustMath.Cert
