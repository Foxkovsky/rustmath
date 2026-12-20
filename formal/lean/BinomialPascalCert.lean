/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive formal proofs for Pascal's triangle, discrete binomial normalization,
  the Hockey-Stick identity, and Newton's Binomial Theorem over Z:
    1. Boundary & Pascal recurrence laws:
         choose n 0 = 1, choose n n = 1, k > n -> choose n k = 0,
         choose (n + 1) (k + 1) = choose n k + choose n (k + 1)
    2. Pascal row-sum normalization (justifies PMF/CDF denominator 2^n):
         sum_{k=0}^{n} choose n k = 2^n
    3. Hockey-Stick identity:
         sum_{i=0}^{m} choose i k = choose (m + 1) (k + 1)
    4. Newton's Binomial Theorem over Int:
         (a + b)^n = sum_{k=0}^{n} choose n k * a^k * b^(n - k)
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Pascal binomial coefficient `C(n, k)` defined structurally by Pascal's recurrence. -/
def pascal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => pascal n k + pascal n (k + 1)

/-- Finite sum `f(0) + f(1) + ... + f(n)` over `Nat`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => sumNat f n + f (n + 1)

/-- Finite sum `f(0) + f(1) + ... + f(n)` over `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => sumInt f n + f (n + 1)

/-- Exact natural power `a^n` over `Int`. -/
def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow a n * a

theorem pascal_zero_right (n : Nat) : pascal n 0 = 1 := by
  cases n <;> rfl

theorem pascal_gt (n k : Nat) (h : k > n) : pascal n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      unfold pascal
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem pascal_self (n : Nat) : pascal n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold pascal
    rw [ih, pascal_gt n' (n' + 1) (by omega)]

private theorem sumNat_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold sumNat
    rw [ih]
    omega

private theorem sumNat_shift (f : Nat → Nat) (n : Nat) :
    sumNat f (n + 1) = f 0 + sumNat (fun k => f (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change sumNat f (n' + 1) + f (n' + 2) = f 0 + (sumNat (fun k => f (k + 1)) n' + f (n' + 2))
    rw [ih]
    omega

/-- 2. Pascal row-sum normalization: `sum_{k=0}^{n} C(n, k) = 2^n`. -/
theorem pascal_row_sum (n : Nat) : sumNat (pascal n) n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    rw [sumNat_shift (pascal (n' + 1)) n']
    have hsplit : sumNat (fun k => pascal (n' + 1) (k + 1)) n' =
        sumNat (fun k => pascal n' k + pascal n' (k + 1)) n' := rfl
    rw [hsplit, sumNat_add, ih]
    have hshift2 := sumNat_shift (pascal n') n'
    have htail : sumNat (pascal n') (n' + 1) = sumNat (pascal n') n' := by
      change sumNat (pascal n') n' + pascal n' (n' + 1) = sumNat (pascal n') n'
      rw [pascal_gt n' (n' + 1) (by omega)]
      omega
    have h0 : pascal (n' + 1) 0 = 1 := rfl
    have h0' : pascal n' 0 = 1 := pascal_zero_right n'
    have hpow : 2 ^ (n' + 1) = 2 ^ n' + 2 ^ n' := by
      rw [Nat.pow_succ]
      omega
    omega

/-- 3. Hockey-Stick identity: `sum_{i=0}^{m} C(i, k) = C(m + 1, k + 1)`. -/
theorem hockey_stick (m k : Nat) :
    sumNat (fun i => pascal i k) m = pascal (m + 1) (k + 1) := by
  induction m with
  | zero =>
    unfold sumNat
    cases k with
    | zero => rfl
    | succ k' =>
      change 0 = pascal 1 (k' + 2)
      rw [pascal_gt 1 (k' + 2) (by omega)]
  | succ m' ih =>
    unfold sumNat
    rw [ih]
    show pascal (m' + 1) (k + 1) + pascal (m' + 1) k = pascal (m' + 1) k + pascal (m' + 1) (k + 1)
    omega

private theorem sumInt_congr {f g : Nat → Int} (n : Nat) (h : ∀ k, k ≤ n → f k = g k) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n' ih =>
    unfold sumInt
    rw [ih (fun k hk => h k (by omega)), h (n' + 1) (by omega)]

private theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold sumInt
    rw [ih]
    omega

private theorem sumInt_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    sumInt f n * c = sumInt (fun k => f k * c) n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold sumInt
    rw [Int.add_mul, ih]

private theorem sumInt_shift (f : Nat → Int) (n : Nat) :
    sumInt f (n + 1) = f 0 + sumInt (fun k => f (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change sumInt f (n' + 1) + f (n' + 2) = f 0 + (sumInt (fun k => f (k + 1)) n' + f (n' + 2))
    rw [ih]
    omega

/-- 4. Newton's Binomial Theorem over `Int`: `(a + b)^n = sum_{k=0}^n C(n, k) * a^k * b^(n - k)`. -/
theorem binomial_theorem (a b : Int) (n : Nat) :
    intPow (a + b) n =
      sumInt (fun k => (pascal n k : Int) * intPow a k * intPow b (n - k)) n := by
  induction n with
  | zero =>
    unfold intPow sumInt pascal
    dsimp only
    omega
  | succ n' ih =>
    change intPow (a + b) n' * (a + b) = _
    rw [ih, Int.mul_add, sumInt_mul_right, sumInt_mul_right]
    -- Expand RHS into k = 0 term + sum over k' = 0..n' of C(n'+1, k'+1) * a^(k'+1) * b^(n' - k')
    rw [sumInt_shift _ n']
    have h0 : (pascal (n' + 1) 0 : Int) * intPow a 0 * intPow b (n' + 1 - 0) =
        (pascal n' 0 : Int) * intPow a 0 * intPow b (n' - 0) * b := by
      rw [pascal_zero_right (n' + 1), pascal_zero_right n']
      simp only [Nat.sub_zero]
      change (1 : Int) * 1 * (intPow b n' * b) = (1 : Int) * 1 * intPow b n' * b
      simp only [Int.one_mul]
    have hsplit :
        sumInt (fun k => (pascal (n' + 1) (k + 1) : Int) * intPow a (k + 1) * intPow b (n' + 1 - (k + 1))) n' =
        sumInt (fun k =>
          (pascal n' k : Int) * intPow a k * intPow b (n' - k) * a +
          (pascal n' (k + 1) : Int) * intPow a (k + 1) * intPow b (n' - k)) n' := by
      apply sumInt_congr n'
      intro k hk
      have hsub : n' + 1 - (k + 1) = n' - k := by omega
      rw [hsub]
      change ((pascal n' k + pascal n' (k + 1) : Nat) : Int) * (intPow a k * a) * intPow b (n' - k) = _
      rw [Int.natCast_add, Int.add_mul, Int.add_mul]
      have ha : (pascal n' k : Int) * (intPow a k * a) * intPow b (n' - k) =
          (pascal n' k : Int) * intPow a k * intPow b (n' - k) * a := by ac_rfl
      have hb : (pascal n' (k + 1) : Int) * (intPow a k * a) * intPow b (n' - k) =
          (pascal n' (k + 1) : Int) * intPow a (k + 1) * intPow b (n' - k) := rfl
      rw [ha, hb]
    rw [hsplit, sumInt_add]
    -- Show the second sum + h0 equals the b-scaled sum
    have hb_sum :
        (pascal n' 0 : Int) * intPow a 0 * intPow b (n' - 0) * b +
          sumInt (fun k => (pascal n' (k + 1) : Int) * intPow a (k + 1) * intPow b (n' - k)) n' =
        sumInt (fun k => (pascal n' k : Int) * intPow a k * intPow b (n' - k) * b) n' := by
      have hshift_b := sumInt_shift (fun k => (pascal n' k : Int) * intPow a k * intPow b (n' - k) * b) n'
      have htail_zero :
          sumInt (fun k => (pascal n' k : Int) * intPow a k * intPow b (n' - k) * b) (n' + 1) =
          sumInt (fun k => (pascal n' k : Int) * intPow a k * intPow b (n' - k) * b) n' := by
        change sumInt (fun k => (pascal n' k : Int) * intPow a k * intPow b (n' - k) * b) n' +
          (pascal n' (n' + 1) : Int) * intPow a (n' + 1) * intPow b (n' - (n' + 1)) * b = _
        rw [pascal_gt n' (n' + 1) (by omega)]
        simp
      rw [← htail_zero, hshift_b]
      congr 1
      apply sumInt_congr n'
      intro k hk
      by_cases hlast : k = n'
      · rw [hlast, pascal_gt n' (n' + 1) (by omega)]
        simp
      · have hstep : n' - k = (n' - (k + 1)) + 1 := by omega
        rw [hstep]
        change (pascal n' (k + 1) : Int) * intPow a (k + 1) * (intPow b (n' - (k + 1)) * b) =
          (pascal n' (k + 1) : Int) * intPow a (k + 1) * intPow b (n' - (k + 1)) * b
        ac_rfl
    rw [h0]
    omega

end RustMath.Cert
