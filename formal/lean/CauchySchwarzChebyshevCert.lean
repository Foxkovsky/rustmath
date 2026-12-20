/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive arbitrary-length (n-dimensional) proofs of Classic Analytic Inequalities over Int:
    1. General n-dimensional Cauchy-Schwarz inequality:
         (∑_{k=0}^n a_k * b_k)^2 ≤ (∑_{k=0}^n a_k^2) * (∑_{k=0}^n b_k^2)
       proved via the exact Lagrange quadratic-form decomposition at each induction step
    2. General n-dimensional Chebyshev sum inequality (same-order monotone sequences):
         (∑_{k=0}^n a_k) * (∑_{k=0}^n b_k) ≤ (n + 1) * ∑_{k=0}^n (a_k * b_k)
    3. Reverse Chebyshev sum inequality (opposite-order monotone sequences):
         (n + 1) * ∑_{k=0}^n (a_k * b_k) ≤ (∑_{k=0}^n a_k) * (∑_{k=0}^n b_k)
    4. General n-dimensional QM-AM inequality as a direct corollary of Cauchy-Schwarz
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import ProbabilityDiscreteCert

namespace RustMath.Cert

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hmul

private theorem sq_mul_eq (u v : Int) : u * v * (u * v) = u * u * (v * v) := by
  rw [Int.mul_assoc u v (u * v), ← Int.mul_assoc v u v, Int.mul_comm v u,
    Int.mul_assoc u v v, ← Int.mul_assoc]

private theorem lagrange_term_expand (u v x y : Int) :
    (u * y - v * x) * (u * y - v * x) =
      u * u * (y * y) + v * v * (x * x) - 2 * (u * v) * (x * y) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have e3 : u * y * (v * x) = u * v * (x * y) := by
    rw [Int.mul_assoc u y, Int.mul_comm y (v * x), Int.mul_assoc v x y,
      ← Int.mul_assoc u v (x * y)]
  have e4 : v * x * (u * y) = u * v * (x * y) := by
    rw [Int.mul_comm (v * x) (u * y), e3]
  have e5 : 2 * (u * v) * (x * y) = 2 * (u * v * (x * y)) := Int.mul_assoc 2 (u * v) (x * y)
  rw [sq_mul_eq u y, sq_mul_eq v x, e3, e4, e5]
  omega

private theorem sumInt_nonneg_le {f : Nat → Int} (n : Nat) (h : ∀ k, k ≤ n → 0 ≤ f k) :
    0 ≤ sumInt f n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    change 0 ≤ sumInt f m + f (m + 1)
    have h1 : 0 ≤ sumInt f m := ih (fun k hk => h k (Nat.le_succ_of_le hk))
    have h2 : 0 ≤ f (m + 1) := h (m + 1) (Nat.le_refl (m + 1))
    omega

private theorem sumInt_const_int (c : Int) (n : Nat) :
    sumInt (fun _ => c) n = ((n + 1 : Nat) : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    change sumInt (fun _ => c) m + c = ((m + 1 + 1 : Nat) : Int) * c
    rw [ih]
    have hcast : ((m + 1 + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem sumInt_lagrange_step (a b : Nat → Int) (x y : Int) (n : Nat) :
    sumInt (fun k => (a k * y - b k * x) * (a k * y - b k * x)) n =
      sumInt (fun k => a k * a k) n * (y * y)
        + sumInt (fun k => b k * b k) n * (x * x)
        - 2 * sumInt (fun k => a k * b k) n * (x * y) := by
  induction n with
  | zero =>
    unfold sumInt
    exact lagrange_term_expand (a 0) (b 0) x y
  | succ m ih =>
    change sumInt (fun k => (a k * y - b k * x) * (a k * y - b k * x)) m +
        (a (m + 1) * y - b (m + 1) * x) * (a (m + 1) * y - b (m + 1) * x) =
      (sumInt (fun k => a k * a k) m + a (m + 1) * a (m + 1)) * (y * y)
        + (sumInt (fun k => b k * b k) m + b (m + 1) * b (m + 1)) * (x * x)
        - 2 * (sumInt (fun k => a k * b k) m + a (m + 1) * b (m + 1)) * (x * y)
    rw [ih, lagrange_term_expand]
    simp only [Int.add_mul, Int.mul_add]
    omega

/-- 1. General n-dimensional Cauchy-Schwarz inequality over Int:
       `(∑_{k=0}^n a_k * b_k)^2 ≤ (∑_{k=0}^n a_k^2) * (∑_{k=0}^n b_k^2)`. -/
theorem cauchy_schwarz_int (a b : Nat → Int) (n : Nat) :
    sumInt (fun k => a k * b k) n * sumInt (fun k => a k * b k) n ≤
      sumInt (fun k => a k * a k) n * sumInt (fun k => b k * b k) n := by
  induction n with
  | zero =>
    unfold sumInt
    rw [sq_mul_eq]
    exact Int.le_refl _
  | succ m ih =>
    change (sumInt (fun k => a k * b k) m + a (m + 1) * b (m + 1)) *
        (sumInt (fun k => a k * b k) m + a (m + 1) * b (m + 1)) ≤
      (sumInt (fun k => a k * a k) m + a (m + 1) * a (m + 1)) *
        (sumInt (fun k => b k * b k) m + b (m + 1) * b (m + 1))
    have hlag := sumInt_lagrange_step a b (a (m + 1)) (b (m + 1)) m
    have hnn : 0 ≤ sumInt (fun k => (a k * b (m + 1) - b k * a (m + 1)) *
        (a k * b (m + 1) - b k * a (m + 1))) m :=
      sumInt_nonneg_le m (fun k _ => int_sq_nonneg _)
    rw [hlag] at hnn
    have hc1 : sumInt (fun k => a k * b k) m * (a (m + 1) * b (m + 1)) =
        a (m + 1) * b (m + 1) * sumInt (fun k => a k * b k) m := Int.mul_comm _ _
    have hc2 : 2 * sumInt (fun k => a k * b k) m * (a (m + 1) * b (m + 1)) =
        2 * (sumInt (fun k => a k * b k) m * (a (m + 1) * b (m + 1))) := Int.mul_assoc _ _ _
    have hbx : a (m + 1) * a (m + 1) * sumInt (fun k => b k * b k) m =
        sumInt (fun k => b k * b k) m * (a (m + 1) * a (m + 1)) := Int.mul_comm _ _
    simp only [Int.add_mul, Int.mul_add]
    rw [sq_mul_eq (a (m + 1)) (b (m + 1)), ← hc1, hbx]
    rw [hc2] at hnn
    omega

private theorem sumInt_chebyshev_step (a b : Nat → Int) (x y : Int) (n : Nat) :
    sumInt (fun k => (x - a k) * (y - b k)) n =
      ((n + 1 : Nat) : Int) * (x * y) - sumInt a n * y - sumInt b n * x +
        sumInt (fun k => a k * b k) n := by
  induction n with
  | zero =>
    unfold sumInt
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm x (b 0)]
    omega
  | succ m ih =>
    change sumInt (fun k => (x - a k) * (y - b k)) m + (x - a (m + 1)) * (y - b (m + 1)) =
      ((m + 1 + 1 : Nat) : Int) * (x * y) - (sumInt a m + a (m + 1)) * y -
        (sumInt b m + b (m + 1)) * x + (sumInt (fun k => a k * b k) m + a (m + 1) * b (m + 1))
    rw [ih]
    have hcast : ((m + 1 + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    rw [hcast]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul]
    rw [Int.mul_comm x (b (m + 1))]
    omega

/-- 2. General n-dimensional Chebyshev sum inequality for same-order monotone sequences:
       if `a` and `b` are both non-decreasing, then
       `(∑_{k=0}^n a_k) * (∑_{k=0}^n b_k) ≤ (n + 1) * ∑_{k=0}^n (a_k * b_k)`. -/
theorem chebyshev_sum_ineq {a b : Nat → Int}
    (ha : ∀ i j, i ≤ j → a i ≤ a j) (hb : ∀ i j, i ≤ j → b i ≤ b j) (n : Nat) :
    sumInt a n * sumInt b n ≤ ((n + 1 : Nat) : Int) * sumInt (fun k => a k * b k) n := by
  induction n with
  | zero =>
    unfold sumInt
    simp
  | succ m ih =>
    change (sumInt a m + a (m + 1)) * (sumInt b m + b (m + 1)) ≤
      ((m + 1 + 1 : Nat) : Int) * (sumInt (fun k => a k * b k) m + a (m + 1) * b (m + 1))
    have hstep := sumInt_chebyshev_step a b (a (m + 1)) (b (m + 1)) m
    have hnn : 0 ≤ sumInt (fun k => (a (m + 1) - a k) * (b (m + 1) - b k)) m := by
      refine sumInt_nonneg_le m (fun k hk => ?_)
      have hle : k ≤ m + 1 := Nat.le_succ_of_le hk
      have hda : 0 ≤ a (m + 1) - a k := by have := ha k (m + 1) hle; omega
      have hdb : 0 ≤ b (m + 1) - b k := by have := hb k (m + 1) hle; omega
      exact Int.mul_nonneg hda hdb
    rw [hstep] at hnn
    have hcast : ((m + 1 + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    rw [hcast]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul]
    rw [Int.mul_comm (a (m + 1)) (sumInt b m)]
    omega

/-- 3. Reverse Chebyshev sum inequality for opposite-order monotone sequences:
       if `a` is non-decreasing and `b` is non-increasing, then
       `(n + 1) * ∑_{k=0}^n (a_k * b_k) ≤ (∑_{k=0}^n a_k) * (∑_{k=0}^n b_k)`. -/
theorem chebyshev_anti_ineq {a b : Nat → Int}
    (ha : ∀ i j, i ≤ j → a i ≤ a j) (hb : ∀ i j, i ≤ j → b j ≤ b i) (n : Nat) :
    ((n + 1 : Nat) : Int) * sumInt (fun k => a k * b k) n ≤ sumInt a n * sumInt b n := by
  have hb_neg : ∀ i j, i ≤ j → (-b i) ≤ (-b j) := by
    intro i j hij; have := hb i j hij; omega
  have h := chebyshev_sum_ineq ha hb_neg n
  have hsum_neg : ∀ (f : Nat → Int) (k : Nat), sumInt (fun j => -f j) k = -(sumInt f k) := by
    intro f k
    induction k with
    | zero => rfl
    | succ r ihr =>
      change sumInt (fun j => -f j) r + (-f (r + 1)) = -(sumInt f r + f (r + 1))
      rw [ihr]; omega
  have hprod_neg : sumInt (fun k => a k * (-b k)) n = -(sumInt (fun k => a k * b k) n) := by
    have hfun : (fun k => a k * (-b k)) = (fun k => -(a k * b k)) := by
      funext k; exact Int.mul_neg (a k) (b k)
    rw [hfun, hsum_neg]
  rw [hsum_neg b n, hprod_neg, Int.mul_neg, Int.mul_neg] at h
  omega

/-- 4. General n-dimensional QM-AM inequality as a direct corollary of Cauchy-Schwarz. -/
theorem qm_am_from_cauchy_schwarz (a : Nat → Int) (n : Nat) :
    sumInt a n * sumInt a n ≤ ((n + 1 : Nat) : Int) * sumInt (fun k => a k * a k) n := by
  have h := cauchy_schwarz_int a (fun _ => 1) n
  have h1 : (fun k => a k * (1 : Int)) = a := by funext k; exact Int.mul_one (a k)
  have h2 : sumInt (fun _ => (1 : Int) * 1) n = ((n + 1 : Nat) : Int) := by
    simpa using sumInt_const_int 1 n
  rw [h1, h2, Int.mul_comm _ ((n + 1 : Nat) : Int)] at h
  exact h

end RustMath.Cert
