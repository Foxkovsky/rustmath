/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for discrete probability, inclusion-exclusion,
  CDF monotonicity, symmetric Binomial expected value, and discrete variance non-negativity:
    1. Inclusion-Exclusion for 2 and 3 events over any finite sample space `0..n`:
         sum(A \/ B) = sum(A) + sum(B) - sum(A /\ B)
         sum(A \/ B \/ C) = sum(A) + sum(B) + sum(C)
                            - sum(A /\ B) - sum(A /\ C) - sum(B /\ C) + sum(A /\ B /\ C)
    2. Discrete CDF monotonicity and normalization bounds:
         k1 <= k2 -> cdf w k1 <= cdf w k2
         k <= n -> cdf w k <= cdf w n
    3. Exact symmetric Binomial expected value (cleared of 2^n):
         2 * sum_{k=0}^{n} k * C(n, k) = n * 2^n
    4. Discrete variance non-negativity & König-Huygens identity (cleared of N^2):
         sum_{k=0}^{n} (N * x_k - S)^2 = N * (N * sum_{k=0}^{n} x_k^2 - S^2)
         S^2 <= N * sum_{k=0}^{n} x_k^2
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import BinomialPascalCert

namespace RustMath.Cert

/-- Indicator function `1` if `b = true`, `0` if `b = false`. -/
def indZ (b : Bool) : Int := if b then 1 else 0

/-- Event count `|{k <= n | ev k = true}|` over `Int`. -/
def eventCount (ev : Nat → Bool) (n : Nat) : Int :=
  sumInt (fun k => indZ (ev k)) n

/-- Discrete CDF `F(k) = sum_{i=0}^{k} w(i)` for non-negative integer weights `w`. -/
def discreteCdf (w : Nat → Nat) (k : Nat) : Nat :=
  sumNat w k

/-- 1a. Inclusion-Exclusion Principle for 2 events on any finite sample space `0..n`. -/
theorem inclusion_exclusion_two (a b : Nat → Bool) (n : Nat) :
    eventCount (fun k => a k || b k) n =
      eventCount a n + eventCount b n - eventCount (fun k => a k && b k) n := by
  induction n with
  | zero =>
    unfold eventCount sumInt indZ
    dsimp only
    cases a 0 <;> cases b 0 <;> decide
  | succ m ih =>
    unfold eventCount at ih ⊢
    dsimp only at ih
    change sumInt (fun k => indZ (a k || b k)) m + indZ (a (m + 1) || b (m + 1)) =
      (sumInt (fun k => indZ (a k)) m + indZ (a (m + 1))) +
      (sumInt (fun k => indZ (b k)) m + indZ (b (m + 1))) -
      (sumInt (fun k => indZ (a k && b k)) m + indZ (a (m + 1) && b (m + 1)))
    have hpt : indZ (a (m + 1) || b (m + 1)) =
        indZ (a (m + 1)) + indZ (b (m + 1)) - indZ (a (m + 1) && b (m + 1)) := by
      unfold indZ
      cases a (m + 1) <;> cases b (m + 1) <;> decide
    omega

/-- 1b. Inclusion-Exclusion Principle for 3 events on any finite sample space `0..n`. -/
theorem inclusion_exclusion_three (a b c : Nat → Bool) (n : Nat) :
    eventCount (fun k => a k || b k || c k) n =
      eventCount a n + eventCount b n + eventCount c n
      - eventCount (fun k => a k && b k) n
      - eventCount (fun k => a k && c k) n
      - eventCount (fun k => b k && c k) n
      + eventCount (fun k => a k && b k && c k) n := by
  induction n with
  | zero =>
    unfold eventCount sumInt indZ
    dsimp only
    cases a 0 <;> cases b 0 <;> cases c 0 <;> decide
  | succ m ih =>
    unfold eventCount at ih ⊢
    dsimp only at ih
    change sumInt (fun k => indZ (a k || b k || c k)) m + indZ (a (m + 1) || b (m + 1) || c (m + 1)) =
      (sumInt (fun k => indZ (a k)) m + indZ (a (m + 1))) +
      (sumInt (fun k => indZ (b k)) m + indZ (b (m + 1))) +
      (sumInt (fun k => indZ (c k)) m + indZ (c (m + 1)))
      - (sumInt (fun k => indZ (a k && b k)) m + indZ (a (m + 1) && b (m + 1)))
      - (sumInt (fun k => indZ (a k && c k)) m + indZ (a (m + 1) && c (m + 1)))
      - (sumInt (fun k => indZ (b k && c k)) m + indZ (b (m + 1) && c (m + 1)))
      + (sumInt (fun k => indZ (a k && b k && c k)) m + indZ (a (m + 1) && b (m + 1) && c (m + 1)))
    have hpt : indZ (a (m + 1) || b (m + 1) || c (m + 1)) =
        indZ (a (m + 1)) + indZ (b (m + 1)) + indZ (c (m + 1))
        - indZ (a (m + 1) && b (m + 1))
        - indZ (a (m + 1) && c (m + 1))
        - indZ (b (m + 1) && c (m + 1))
        + indZ (a (m + 1) && b (m + 1) && c (m + 1)) := by
      unfold indZ
      cases a (m + 1) <;> cases b (m + 1) <;> cases c (m + 1) <;> decide
    omega

/-- 2. Discrete CDF monotonicity: `k1 <= k2 -> discreteCdf w k1 <= discreteCdf w k2`. -/
theorem discreteCdf_mono (w : Nat → Nat) {k1 k2 : Nat} (hle : k1 ≤ k2) :
    discreteCdf w k1 ≤ discreteCdf w k2 := by
  induction k2 with
  | zero =>
    have h0 : k1 = 0 := by omega
    rw [h0]
    exact Nat.le_refl _
  | succ m ih =>
    by_cases heq : k1 = m + 1
    · rw [heq]; exact Nat.le_refl _
    · have hlt : k1 ≤ m := by omega
      have hprev := ih hlt
      change discreteCdf w k1 ≤ discreteCdf w m + w (m + 1)
      omega

private theorem sumNat_congr_prob {f g : Nat → Nat} {n : Nat}
    (h : ∀ k, k ≤ n → f k = g k) : sumNat f n = sumNat g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    unfold sumNat
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private theorem sumNat_add_prob (f g : Nat → Nat) (n : Nat) :
    sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumNat
    rw [ih]
    omega

private theorem sumNat_split_first (f : Nat → Nat) (n : Nat) :
    sumNat f (n + 1) = f 0 + sumNat (fun k => f (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumNat
    rw [ih]
    omega

/-- 3. Exact symmetric Binomial expected value (cleared of `2^n`):
       `2 * sum_{k=0}^{n} k * C(n, k) = n * 2^n`. -/
theorem binomial_mean_exact (n : Nat) :
    2 * sumNat (fun k => k * pascal n k) n = n * (2 ^ n) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [sumNat_split_first (fun k => k * pascal (m + 1) k) m]
    have hzero : 0 * pascal (m + 1) 0 = 0 := by simp
    rw [hzero, Nat.zero_add]
    have hsplit :
        sumNat (fun k => (k + 1) * pascal (m + 1) (k + 1)) m =
          sumNat (fun k => k * pascal m k + pascal m k) m +
          sumNat (fun k => (k + 1) * pascal m (k + 1)) m := by
      rw [← sumNat_add_prob]
      apply sumNat_congr_prob
      intro k _
      change (k + 1) * (pascal m k + pascal m (k + 1)) = _
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    rw [hsplit, sumNat_add_prob]
    have hrow : sumNat (fun k => pascal m k) m = 2 ^ m := pascal_row_sum m
    have htail :
        sumNat (fun k => (k + 1) * pascal m (k + 1)) m =
          sumNat (fun k => k * pascal m k) m := by
      cases m with
      | zero =>
        unfold sumNat
        have hz : pascal 0 1 = 0 := pascal_gt 0 1 (by omega)
        simp [hz]
      | succ j =>
        have hstep :
            sumNat (fun k => k * pascal (j + 1) k) (j + 1) =
              0 * pascal (j + 1) 0 + sumNat (fun k => (k + 1) * pascal (j + 1) (k + 1)) j :=
          sumNat_split_first (fun k => k * pascal (j + 1) k) j
        have hlast : pascal (j + 1) (j + 2) = 0 := pascal_gt (j + 1) (j + 2) (by omega)
        change sumNat (fun k => (k + 1) * pascal (j + 1) (k + 1)) j +
          (j + 2) * pascal (j + 1) (j + 2) = _
        rw [hlast, hstep]
        simp
    rw [hrow, htail]
    have hpow : 2 ^ (m + 1) = 2 * (2 ^ m) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h1 : 2 * (sumNat (fun k => k * pascal m k) m + 2 ^ m + sumNat (fun k => k * pascal m k) m) =
        2 * (2 * sumNat (fun k => k * pascal m k) m) + 2 * 2 ^ m := by omega
    rw [h1, ih]
    have h2 : (m + 1) * (2 * 2 ^ m) = 2 * (m * 2 ^ m) + 2 * 2 ^ m := by
      rw [Nat.add_mul, Nat.one_mul]
      have hc : m * (2 * 2 ^ m) = 2 * (m * 2 ^ m) := by ac_rfl
      omega
    omega

private theorem prob_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : a ≥ 0
  · exact Int.mul_nonneg h h
  · have hn : -a ≥ 0 := by omega
    have hm : (-a) * (-a) ≥ 0 := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg] using hm

private theorem sumInt_nonneg {f : Nat → Int} (h : ∀ k, 0 ≤ f k) (n : Nat) :
    0 ≤ sumInt f n := by
  induction n with
  | zero => exact h 0
  | succ m ih =>
    unfold sumInt
    have hm := h (m + 1)
    omega

private theorem sumInt_const_prob (c : Int) (n : Nat) :
    sumInt (fun _ => c) n = ((n + 1 : Nat) : Int) * c := by
  induction n with
  | zero =>
    unfold sumInt
    simp
  | succ m ih =>
    unfold sumInt
    rw [ih]
    have h1 : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

private theorem sumInt_add_prob (f g : Nat → Int) (n : Nat) :
    sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumInt
    rw [ih]
    omega

private theorem sumInt_scale_prob (c : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun k => c * f k) n = c * sumInt f n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumInt
    rw [ih, Int.mul_add]

/-- 4a. Exact König-Huygens discrete variance identity (cleared of `N^2` where `N = n + 1`):
        `sum_{k=0}^{n} (N * x_k - S)^2 = N * (N * sum_{k=0}^{n} x_k^2 - S^2)`. -/
theorem discrete_variance_identity (x : Nat → Int) (n : Nat) :
    let N : Int := ((n + 1 : Nat) : Int)
    let S : Int := sumInt x n
    sumInt (fun k => (N * x k - S) * (N * x k - S)) n =
      N * (N * sumInt (fun k => x k * x k) n - S * S) := by
  intro N S
  have hexp :
      sumInt (fun k => (N * x k - S) * (N * x k - S)) n =
        sumInt (fun k => (N * N) * (x k * x k) + ((-(2 * N * S)) * x k + S * S)) n := by
    have hcongr : ∀ m, sumInt (fun k => (N * x k - S) * (N * x k - S)) m =
        sumInt (fun k => (N * N) * (x k * x k) + ((-(2 * N * S)) * x k + S * S)) m := by
      intro m
      induction m with
      | zero =>
        unfold sumInt
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have a1 : N * x 0 * (N * x 0) = N * N * (x 0 * x 0) := by ac_rfl
        have a2 : N * x 0 * S = N * S * x 0 := by ac_rfl
        have a3 : S * (N * x 0) = N * S * x 0 := by ac_rfl
        have a4 : -(2 * N * S) * x 0 = -(2 * (N * S * x 0)) := by
          rw [Int.neg_mul]
          congr 1
          ac_rfl
        omega
      | succ j ih =>
        unfold sumInt
        rw [ih]
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have a1 : N * x (j + 1) * (N * x (j + 1)) = N * N * (x (j + 1) * x (j + 1)) := by ac_rfl
        have a2 : N * x (j + 1) * S = N * S * x (j + 1) := by ac_rfl
        have a3 : S * (N * x (j + 1)) = N * S * x (j + 1) := by ac_rfl
        have a4 : -(2 * N * S) * x (j + 1) = -(2 * (N * S * x (j + 1))) := by
          rw [Int.neg_mul]
          congr 1
          ac_rfl
        omega
    exact hcongr n
  rw [hexp, sumInt_add_prob, sumInt_add_prob, sumInt_scale_prob, sumInt_scale_prob, sumInt_const_prob]
  change N * N * sumInt (fun k => x k * x k) n + (-(2 * N * S) * S + N * (S * S)) =
    N * (N * sumInt (fun k => x k * x k) n - S * S)
  rw [Int.mul_sub]
  have b1 : N * (N * sumInt (fun k => x k * x k) n) = N * N * sumInt (fun k => x k * x k) n := by
    ac_rfl
  have b2 : -(2 * N * S) * S = -(2 * (N * (S * S))) := by
    rw [Int.neg_mul]
    congr 1
    ac_rfl
  omega

/-- 4b. Discrete variance non-negativity: `S^2 <= (n + 1) * sum_{k=0}^{n} x_k^2`. -/
theorem discrete_variance_nonneg (x : Nat → Int) (n : Nat) :
    sumInt x n * sumInt x n ≤ ((n + 1 : Nat) : Int) * sumInt (fun k => x k * x k) n := by
  have hid := discrete_variance_identity x n
  dsimp only at hid
  have hnn : 0 ≤ sumInt (fun k => (((n + 1 : Nat) : Int) * x k - sumInt x n) *
      (((n + 1 : Nat) : Int) * x k - sumInt x n)) n :=
    sumInt_nonneg (fun k => prob_sq_nonneg _) n
  rw [hid] at hnn
  have hNpos : (0 : Int) < ((n + 1 : Nat) : Int) := by omega
  by_cases hle : sumInt x n * sumInt x n ≤ ((n + 1 : Nat) : Int) * sumInt (fun k => x k * x k) n
  · exact hle
  · have hneg : ((n + 1 : Nat) : Int) * sumInt (fun k => x k * x k) n - sumInt x n * sumInt x n < 0 := by
      omega
    have hpos : 0 < ((n + 1 : Nat) : Int) *
        (-(((n + 1 : Nat) : Int) * sumInt (fun k => x k * x k) n - sumInt x n * sumInt x n)) :=
      Int.mul_pos hNpos (by omega)
    rw [Int.mul_neg] at hpos
    omega

end RustMath.Cert
