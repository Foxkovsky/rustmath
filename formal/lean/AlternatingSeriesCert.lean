/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for the Leibniz Alternating Series Nested-Interval
  Theorem and exact truncation error bounds (over arbitrary non-increasing non-negative
  sequences `a : Nat -> Int`, lifting directly to `RatQ` by clearing finite denominators):
    Let `altSum a n = sum_{k=0}^{n} (-1)^k * a(k)`.
    Assuming `forall k, 0 <= a k` and `forall k, a (k + 1) <= a k`:
    1. Even partial sums are monotonically non-increasing:
         altSum a (2 * (k + 1)) <= altSum a (2 * k)
    2. Odd partial sums are monotonically non-decreasing:
         altSum a (2 * k + 1) <= altSum a (2 * (k + 1) + 1)
    3. Every odd partial sum lies below every even partial sum (nested brackets):
         forall j k : Nat, altSum a (2 * j + 1) <= altSum a (2 * k)
    4. Exact Leibniz truncation error bound for ALL `m >= n`:
         -(a (n + 1)) <= altSum a m - altSum a n <= a (n + 1)
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Alternating sign `(-1)^k` as `Int`. -/
def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1

/-- Alternating partial sum `S_n = sum_{k=0}^{n} (-1)^k * a(k)`. -/
def altSum (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | n + 1 => altSum a n + altSign (n + 1) * a (n + 1)

private theorem altSign_even (k : Nat) : altSign (2 * k) = 1 := by
  unfold altSign
  have h : (2 * k) % 2 = 0 := by omega
  simp [h]

private theorem altSign_odd (k : Nat) : altSign (2 * k + 1) = -1 := by
  unfold altSign
  have h : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [if_neg h]

/-- Helper: `S_{2k+1} = S_{2k} - a(2k+1)`. -/
theorem altSum_odd_step (a : Nat → Int) (k : Nat) :
    altSum a (2 * k + 1) = altSum a (2 * k) - a (2 * k + 1) := by
  change altSum a (2 * k) + altSign (2 * k + 1) * a (2 * k + 1) = _
  rw [altSign_odd]
  omega

/-- Helper: `S_{2k+2} = S_{2k+1} + a(2k+2)`. -/
theorem altSum_even_step (a : Nat → Int) (k : Nat) :
    altSum a (2 * k + 2) = altSum a (2 * k + 1) + a (2 * k + 2) := by
  change altSum a (2 * k + 1) + altSign (2 * (k + 1)) * a (2 * k + 2) = _
  rw [altSign_even]
  omega

/-- 1. Even partial sums are monotonically non-increasing: `S_{2(k+1)} <= S_{2k}`. -/
theorem altSum_even_antitone_step (a : Nat → Int) (hdec : ∀ k, a (k + 1) ≤ a k) (k : Nat) :
    altSum a (2 * (k + 1)) ≤ altSum a (2 * k) := by
  have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h1, altSum_even_step, altSum_odd_step]
  have hd := hdec (2 * k + 1)
  have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [hidx] at hd
  omega

/-- 1b. General even antitone monotonicity: `j <= k -> S_{2k} <= S_{2j}`. -/
theorem altSum_even_antitone (a : Nat → Int) (hdec : ∀ k, a (k + 1) ≤ a k)
    {j k : Nat} (hle : j ≤ k) :
    altSum a (2 * k) ≤ altSum a (2 * j) := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj]
    exact Int.le_refl _
  | succ m ih =>
    by_cases hEq : j = m + 1
    · rw [hEq]; exact Int.le_refl _
    · have hprev := ih (by omega)
      have hstep := altSum_even_antitone_step a hdec m
      omega

/-- 2. Odd partial sums are monotonically non-decreasing: `S_{2k+1} <= S_{2(k+1)+1}`. -/
theorem altSum_odd_monotone_step (a : Nat → Int) (hdec : ∀ k, a (k + 1) ≤ a k) (k : Nat) :
    altSum a (2 * k + 1) ≤ altSum a (2 * (k + 1) + 1) := by
  have h1 : 2 * (k + 1) + 1 = 2 * (k + 1) + 1 := rfl
  rw [altSum_odd_step a (k + 1)]
  have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2, altSum_even_step]
  have hd := hdec (2 * k + 2)
  omega

/-- 2b. General odd monotonicity: `j <= k -> S_{2j+1} <= S_{2k+1}`. -/
theorem altSum_odd_monotone (a : Nat → Int) (hdec : ∀ k, a (k + 1) ≤ a k)
    {j k : Nat} (hle : j ≤ k) :
    altSum a (2 * j + 1) ≤ altSum a (2 * k + 1) := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj]
    exact Int.le_refl _
  | succ m ih =>
    by_cases hEq : j = m + 1
    · rw [hEq]; exact Int.le_refl _
    · have hprev := ih (by omega)
      have hstep := altSum_odd_monotone_step a hdec m
      omega

/-- 3. Nested bracket theorem: every odd partial sum is <= every even partial sum. -/
theorem altSum_odd_le_even (a : Nat → Int)
    (hnn : ∀ k, 0 ≤ a k) (hdec : ∀ k, a (k + 1) ≤ a k) (j k : Nat) :
    altSum a (2 * j + 1) ≤ altSum a (2 * k) := by
  by_cases hjk : j ≤ k
  · have h1 := altSum_odd_monotone a hdec hjk
    have h2 : altSum a (2 * k + 1) ≤ altSum a (2 * k) := by
      rw [altSum_odd_step]; have := hnn (2 * k + 1); omega
    omega
  · have hkj : k ≤ j := by omega
    have h1 := altSum_even_antitone a hdec hkj
    have h2 : altSum a (2 * j + 1) ≤ altSum a (2 * j) := by
      rw [altSum_odd_step]; have := hnn (2 * j + 1); omega
    omega

/-- 4a. Even tail bracket: for all `m >= 2k`, `S_{2k} - a(2k+1) <= S_m <= S_{2k}`. -/
theorem altSum_tail_bracket_even (a : Nat → Int)
    (hnn : ∀ k, 0 ≤ a k) (hdec : ∀ k, a (k + 1) ≤ a k)
    {k m : Nat} (hm : 2 * k ≤ m) :
    altSum a (2 * k) - a (2 * k + 1) ≤ altSum a m ∧ altSum a m ≤ altSum a (2 * k) := by
  rw [← altSum_odd_step a k]
  by_cases heven : m % 2 = 0
  · let q := m / 2
    have hmq : m = 2 * q := by omega
    rw [hmq]
    have hkq : k ≤ q := by omega
    exact ⟨altSum_odd_le_even a hnn hdec k q, altSum_even_antitone a hdec hkq⟩
  · let q := m / 2
    have hmq : m = 2 * q + 1 := by omega
    rw [hmq]
    have hkq : k ≤ q := by omega
    exact ⟨altSum_odd_monotone a hdec hkq, altSum_odd_le_even a hnn hdec q k⟩

/-- 4b. Odd tail bracket: for all `m >= 2k + 1`, `S_{2k+1} <= S_m <= S_{2k+1} + a(2k+2)`. -/
theorem altSum_tail_bracket_odd (a : Nat → Int)
    (hnn : ∀ k, 0 ≤ a k) (hdec : ∀ k, a (k + 1) ≤ a k)
    {k m : Nat} (hm : 2 * k + 1 ≤ m) :
    altSum a (2 * k + 1) ≤ altSum a m ∧ altSum a m ≤ altSum a (2 * k + 1) + a (2 * k + 2) := by
  rw [← altSum_even_step a k]
  by_cases heven : m % 2 = 0
  · let q := m / 2
    have hmq : m = 2 * q := by omega
    rw [hmq]
    have hkq : k + 1 ≤ q := by omega
    have hstep : altSum a (2 * q) ≤ altSum a (2 * (k + 1)) := altSum_even_antitone a hdec hkq
    have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hidx] at hstep
    exact ⟨altSum_odd_le_even a hnn hdec k q, hstep⟩
  · let q := m / 2
    have hmq : m = 2 * q + 1 := by omega
    rw [hmq]
    have hkq : k ≤ q := by omega
    have hidx : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [hidx]
    exact ⟨altSum_odd_monotone a hdec hkq, altSum_odd_le_even a hnn hdec q (k + 1)⟩

/-- 4. Universal Leibniz Truncation Error Bound for ALL `m >= n`:
       `-(a (n + 1)) <= altSum a m - altSum a n <= a (n + 1)`. -/
theorem altSum_truncation_bound (a : Nat → Int)
    (hnn : ∀ k, 0 ≤ a k) (hdec : ∀ k, a (k + 1) ≤ a k)
    {n m : Nat} (hnm : n ≤ m) :
    -(a (n + 1)) ≤ altSum a m - altSum a n ∧ altSum a m - altSum a n ≤ a (n + 1) := by
  have han : 0 ≤ a (n + 1) := hnn (n + 1)
  by_cases heven : n % 2 = 0
  · let k := n / 2
    have hnk : n = 2 * k := by omega
    rw [hnk] at hnm ⊢
    have ⟨hlo, hhi⟩ := altSum_tail_bracket_even a hnn hdec hnm
    omega
  · let k := n / 2
    have hnk : n = 2 * k + 1 := by omega
    rw [hnk] at hnm ⊢
    have ⟨hlo, hhi⟩ := altSum_tail_bracket_odd a hnn hdec hnm
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [hidx]
    omega

end RustMath.Cert
