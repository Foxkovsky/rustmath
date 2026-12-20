/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for exact combinatorics certificates (`CombinatoricsQ`):
  factorial `n!`, permutation `P(n, k)`, and binomial coefficient `C(n, k)`.
  Proves:
    1. Pascal's recurrence: C(n + 1, k + 1) = C(n, k) + C(n, k + 1)
    2. Exact factorial identity: C(n, k) * k! * (n - k)! = n! (for k ≤ n)
    3. Symmetry: C(n, k) = C(n, n - k) (for k ≤ n)
    4. Permutation identity: P(n, k) * (n - k)! = n! and P(n, k) = C(n, k) * k! (for k ≤ n)
    5. Checker soundness: checkComb op n k claimed = true -> exact combinatorial value equals claimed
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/

namespace RustMath.Cert

/-- Exact natural factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : fact n > 0 := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Exact binomial coefficient `C(n, k)` defined structurally via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : choose n (n + 1) = 0 := by
      clear ih
      induction n with
      | zero => rfl
      | succ m ihm =>
        simp only [choose]
        have hm2 : choose m (m + 2) = 0 := by
          clear ihm
          suffices ∀ a b, b > a → choose a b = 0 from this m (m + 2) (by omega)
          intro a
          induction a with
          | zero =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' => rfl
          | succ a' iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b' =>
              simp only [choose, iha b' (by omega), iha (b' + 1) (by omega)]
        rw [ihm, hm2]
    simp only [choose, ih, hgt, Nat.add_zero]

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih (k := k') (by omega), ih (k := k' + 1) (by omega)]

/-- Pascal's identity: `C(n + 1, k + 1) = C(n, k) + C(n, k + 1)`. -/
theorem choose_pascal (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

/-- Exact factorial identity: `C(n, k) * k! * (n - k)! = n!` for `k ≤ n`. -/
theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose_zero_right, fact]
    | succ k =>
      have hkn : k ≤ n := by omega
      by_cases hlt : k < n
      · have hsub : n + 1 - (k + 1) = n - k := by omega
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := ih k hkn
        have ih2 := ih (k + 1) (by omega)
        rw [choose_pascal, hsub, Nat.add_mul, Nat.add_mul]
        -- Term 1: C(n, k) * (k+1)! * (n-k)! = (k+1) * (C(n, k) * k! * (n-k)!) = (k+1) * n!
        have t1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          calc choose n k * fact (k + 1) * fact (n - k)
              = choose n k * ((k + 1) * fact k) * fact (n - k) := rfl
            _ = (k + 1) * (choose n k * fact k * fact (n - k)) := by ac_rfl
            _ = (k + 1) * fact n := by rw [ih1]
        -- Term 2: C(n, k+1) * (k+1)! * (n-k)! = (n-k) * (C(n, k+1) * (k+1)! * (n-k-1)!) = (n-k) * n!
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          have hfact_nk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv => lhs; rw [hnk]
            simp only [fact]
            rw [← hnk]
          calc choose n (k + 1) * fact (k + 1) * fact (n - k)
              = choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by rw [hfact_nk]
            _ = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by ac_rfl
            _ = (n - k) * fact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]
        rfl
      · have hkeq : k = n := by omega
        subst hkeq
        simp [choose_self, fact]

/-- Binomial symmetry: `C(n, k) = C(n, n - k)` for `k ≤ n`. -/
theorem choose_symm (n k : Nat) (h : k ≤ n) : choose n k = choose n (n - k) := by
  have h1 := choose_mul_fact n k h
  have h2 := choose_mul_fact n (n - k) (Nat.sub_le n k)
  have hsub : n - (n - k) = k := Nat.sub_sub_self h
  rw [hsub] at h2
  have hden_pos : fact k * fact (n - k) > 0 := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  have heq : choose n k * (fact k * fact (n - k)) = choose n (n - k) * (fact k * fact (n - k)) := by
    calc choose n k * (fact k * fact (n - k))
        = choose n k * fact k * fact (n - k) := by ac_rfl
      _ = fact n := h1
      _ = choose n (n - k) * fact (n - k) * fact k := h2.symm
      _ = choose n (n - k) * (fact k * fact (n - k)) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hden_pos heq

/-- Falling permutation count `P(n, k) = n * (n - 1) * ... * (n - k + 1)`. -/
def perm (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    if k + 1 ≤ n then
      (n - k) * perm n k
    else
      0

/-- Permutation-factorial relation: `P(n, k) * (n - k)! = n!` for `k ≤ n`. -/
theorem perm_mul_fact (n k : Nat) (h : k ≤ n) : perm n k * fact (n - k) = fact n := by
  induction k with
  | zero =>
    simp [perm]
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have hstep : perm n (k + 1) = (n - k) * perm n k := by
      simp only [perm, h, ↓reduceIte]
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have hfact_nk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
      conv => lhs; rw [hnk]
      simp only [fact]
      rw [← hnk]
    rw [hstep]
    calc (n - k) * perm n k * fact (n - (k + 1))
        = perm n k * ((n - k) * fact (n - (k + 1))) := by ac_rfl
      _ = perm n k * fact (n - k) := by rw [← hfact_nk]
      _ = fact n := ih hkn

/-- Permutation-combination relation: `P(n, k) = C(n, k) * k!` for `k ≤ n`. -/
theorem perm_eq_choose_mul_fact (n k : Nat) (h : k ≤ n) : perm n k = choose n k * fact k := by
  have h1 := perm_mul_fact n k h
  have h2 := choose_mul_fact n k h
  have hpos := fact_pos (n - k)
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)

/-- Combinatorial operation tag for `CombinatoricsQ` certificates. -/
inductive CombOp where
  | factorial
  | choose
  | perm
deriving DecidableEq, Repr

/-- Exact specification function for each combinatorial operation. -/
def evalComb : CombOp → Nat → Nat → Option Nat
  | .factorial, n, 0 => some (fact n)
  | .factorial, _, _ + 1 => none
  | .choose, n, k => if k ≤ n then some (choose n k) else none
  | .perm, n, k => if k ≤ n then some (perm n k) else none

/-- Executable Micro-TCB checker for `CombinatoricsQ`. -/
def checkComb (op : CombOp) (n k claimed : Nat) : Bool :=
  match evalComb op n k with
  | some v => v == claimed
  | none => false

/-- Soundness & domain completeness of `checkComb`: acceptance implies domain validity (`k ≤ n`)
    and exact equality with the proved combinatorial function. -/
theorem checkComb_sound (op : CombOp) (n k claimed : Nat)
    (h : checkComb op n k claimed = true) :
    evalComb op n k = some claimed := by
  unfold checkComb at h
  cases he : evalComb op n k with
  | none => simp [he] at h
  | some v =>
    simp only [he, beq_iff_eq] at h
    subst h
    rfl

end RustMath.Cert

#print axioms RustMath.Cert.choose_pascal
#print axioms RustMath.Cert.choose_mul_fact
#print axioms RustMath.Cert.choose_symm
#print axioms RustMath.Cert.perm_mul_fact
#print axioms RustMath.Cert.perm_eq_choose_mul_fact
#print axioms RustMath.Cert.checkComb_sound
