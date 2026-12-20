/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive Classical Growth & Inequality Bounds (Bernoulli's Inequality over Int & RatQ,
  Exponential vs Polynomial Dominance, and Factorial Growth Bounds):
    1. Bernoulli's Inequality over `Int`:
         `∀ x ≥ -1, ∀ n : Nat, 1 + n * x ≤ (1 + x)^n`
    2. Strict Bernoulli's Inequality (`x ≥ 1, n ≥ 2`):
         `1 + n * x < (1 + x)^n`
    3. Bernoulli's Inequality over exact `RatQ`:
         `∀ x ≥ -1, ∀ n : Nat, 1 + n * x ≤ (1 + x)^n`
    4. Exponential dominates linear & quadratic:
         `∀ n : Nat, n < 2 ^ n`  and  `∀ n ≥ 5, n * n < 2 ^ n`
    5. Factorial growth lower bound:
         `∀ n : Nat, 2 ^ n ≤ (n + 1)!`
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import RatIntervalCert

namespace RustMath.Cert

/-- Integer power `a^n` on `Int`. -/
def bIntPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => bIntPow a n * a

/-- Rational power `a^n` on `RatQ`. -/
def bRatPow (a : RatQ) : Nat → RatQ
  | 0 => RatQ.ofInt 1
  | n + 1 => RatQ.mul (bRatPow a n) a

/-- Natural factorial `n!`. -/
def bFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * bFact n

/-- 1. Bernoulli's Inequality over `Int`: for all `x ≥ -1` and `n : Nat`,
       `1 + n * x ≤ (1 + x)^n`. -/
theorem bernoulli_int_general {x : Int} (hx : -1 ≤ x) (n : Nat) :
    1 + (n : Int) * x ≤ bIntPow (1 + x) n := by
  induction n with
  | zero =>
    unfold bIntPow
    omega
  | succ k ih =>
    unfold bIntPow
    have hnonneg : 0 ≤ 1 + x := by omega
    have hmul : (1 + (k : Int) * x) * (1 + x) ≤ bIntPow (1 + x) k * (1 + x) :=
      Int.mul_le_mul_of_nonneg_right ih hnonneg
    have hsq : 0 ≤ (k : Int) * (x * x) :=
      Int.mul_nonneg (Int.natCast_nonneg k) (by
        by_cases hsign : 0 ≤ x
        · exact Int.mul_nonneg hsign hsign
        · have hneg : 0 ≤ -x := by omega
          have hprod : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
          simpa [Int.neg_mul, Int.mul_neg] using hprod)
    have hexp : (1 + (k : Int) * x) * (1 + x) =
        1 + ((k + 1 : Nat) : Int) * x + (k : Int) * (x * x) := by
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add,
        Int.one_mul, Int.mul_one, Int.mul_assoc]
      omega
    omega

/-- 2. Strict Bernoulli's Inequality for `x ≥ 1` and `n ≥ 2`:
       `1 + n * x < (1 + x)^n`. -/
theorem bernoulli_int_strict {x : Int} (hx : 1 ≤ x) {n : Nat} (hn : 2 ≤ n) :
    1 + (n : Int) * x < bIntPow (1 + x) n := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : 1 ≤ k := by omega
    have ih := bernoulli_int_general (by omega : -1 ≤ x) k
    unfold bIntPow
    have hnonneg : 0 ≤ 1 + x := by omega
    have hmul : (1 + (k : Int) * x) * (1 + x) ≤ bIntPow (1 + x) k * (1 + x) :=
      Int.mul_le_mul_of_nonneg_right ih hnonneg
    have hxx : 1 ≤ x * x := by
      have h1 : 1 * x ≤ x * x := Int.mul_le_mul_of_nonneg_right hx (by omega)
      omega
    have hkxx : 1 ≤ (k : Int) * (x * x) := by
      have h1 : 1 * (x * x) ≤ (k : Int) * (x * x) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hexp : (1 + (k : Int) * x) * (1 + x) =
        1 + ((k + 1 : Nat) : Int) * x + (k : Int) * (x * x) := by
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add,
        Int.one_mul, Int.mul_one, Int.mul_assoc]
      omega
    omega

/-- 3. Bernoulli's Inequality over exact `RatQ`:
       for every `x ≥ -1` in `RatQ` and every `n : Nat`,
       `1 + n * x ≤ (1 + x)^n`. -/
theorem bernoulli_rat_general {x : RatQ} (hx : ratLe (RatQ.ofInt (-1)) x) (n : Nat) :
    ratLe (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt n) x))
      (bRatPow (RatQ.add (RatQ.ofInt 1) x) n) := by
  induction n with
  | zero =>
    unfold bRatPow
    have hzero : RatQ.Equiv (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt (0 : Nat)) x)) (RatQ.ofInt 1) := by
      have hm := RatQ.mul_equiv_raw (RatQ.ofInt (0 : Nat)) x
      have ha := RatQ.add_equiv_raw (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt (0 : Nat)) x)
      apply RatQ.equiv_trans ha
      unfold RatQ.Equiv RatQ.ofInt at hm ⊢
      dsimp only at hm ⊢
      simp only [Int.one_mul, Int.natCast_mul, Int.natCast_one] at hm ⊢
      have hpos : (x.den : Int) ≠ 0 := by
        have := Int.natCast_pos.mpr x.den_pos
        omega
      have hm0 : (RatQ.mul ⟨(0 : Nat), 1, by omega⟩ x).num = 0 := by
        have hmul0 : (RatQ.mul ⟨(0 : Nat), 1, by omega⟩ x).num * (x.den : Int) = 0 := by
          simpa using hm
        rcases Int.mul_eq_zero.mp hmul0 with hL | hR
        · exact hL
        · exact absurd hR hpos
      rw [hm0]
      omega
    exact ratLe_of_equiv_left hzero (ratLe_refl _)
  | succ k ih =>
    unfold bRatPow
    have h1x_nonneg : ratLe (RatQ.ofInt 0) (RatQ.add (RatQ.ofInt 1) x) := by
      apply ratLe_of_equiv_right (RatQ.equiv_symm (RatQ.add_equiv_raw (RatQ.ofInt 1) x))
      unfold ratLe RatQ.ofInt at hx ⊢
      dsimp only at hx ⊢
      omega
    have h1x_num : 0 ≤ (RatQ.add (RatQ.ofInt 1) x).num := by
      unfold ratLe at h1x_nonneg
      dsimp only [RatQ.ofInt] at h1x_nonneg ⊢
      omega
    have hstep := ratLe_mul_nonneg_right ih h1x_num
    -- Algebraic lower bound: `1 + (k + 1) * x ≤ (1 + k * x) * (1 + x)`
    -- Because `(1 + k*x)(1 + x) - (1 + (k+1)*x) = k * x^2 ≥ 0`.
    have halg : ratLe (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt (k + 1 : Nat)) x))
        (RatQ.mul (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x))
          (RatQ.add (RatQ.ofInt 1) x)) := by
      have hLHS : RatQ.Equiv (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt (k + 1 : Nat)) x))
          ⟨(x.den : Int) + ((k + 1 : Nat) : Int) * x.num, x.den, x.den_pos⟩ := by
        have hm := RatQ.mul_equiv_raw (RatQ.ofInt (k + 1 : Nat)) x
        have ha := RatQ.add_equiv_raw (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt (k + 1 : Nat)) x)
        apply RatQ.equiv_trans ha
        unfold RatQ.Equiv RatQ.ofInt at hm ⊢
        dsimp only at hm ⊢
        simp only [Int.one_mul, Int.mul_one, Int.natCast_mul, Int.natCast_one] at hm ⊢
        rw [Int.add_mul, Int.add_mul, hm, Int.mul_comm _ (x.den : Int)]
      have hF1 : RatQ.Equiv (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x))
          ⟨(x.den : Int) + (k : Int) * x.num, x.den, x.den_pos⟩ := by
        have hm := RatQ.mul_equiv_raw (RatQ.ofInt k) x
        have ha := RatQ.add_equiv_raw (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x)
        apply RatQ.equiv_trans ha
        unfold RatQ.Equiv RatQ.ofInt at hm ⊢
        dsimp only at hm ⊢
        simp only [Int.one_mul, Int.mul_one, Int.natCast_mul, Int.natCast_one] at hm ⊢
        rw [Int.add_mul, Int.add_mul, hm, Int.mul_comm _ (x.den : Int)]
      have hF2 : RatQ.Equiv (RatQ.add (RatQ.ofInt 1) x)
          ⟨(x.den : Int) + x.num, x.den, x.den_pos⟩ := by
        apply RatQ.equiv_trans (RatQ.add_equiv_raw (RatQ.ofInt 1) x)
        unfold RatQ.Equiv RatQ.ofInt
        dsimp only
        simp only [Int.one_mul, Int.mul_one, Int.natCast_mul, Int.natCast_one]
      have hRHS : RatQ.Equiv
          (RatQ.mul (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x))
            (RatQ.add (RatQ.ofInt 1) x))
          ⟨((x.den : Int) + (k : Int) * x.num) * ((x.den : Int) + x.num),
            x.den * x.den, Nat.mul_pos x.den_pos x.den_pos⟩ := by
        apply RatQ.equiv_trans (RatQ.mul_equiv_raw _ _)
        unfold RatQ.Equiv at hF1 hF2 ⊢
        dsimp only at hF1 hF2 ⊢
        simp only [Int.natCast_mul]
        have eqL : (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x)).num *
              (RatQ.add (RatQ.ofInt 1) x).num * ((x.den : Int) * (x.den : Int)) =
            ((RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x)).num * (x.den : Int)) *
              ((RatQ.add (RatQ.ofInt 1) x).num * (x.den : Int)) := by ac_rfl
        have eqR : ((x.den : Int) + (k : Int) * x.num) * ((x.den : Int) + x.num) *
              (((RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x)).den : Int) *
                ((RatQ.add (RatQ.ofInt 1) x).den : Int)) =
            (((x.den : Int) + (k : Int) * x.num) *
              ((RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt k) x)).den : Int)) *
            (((x.den : Int) + x.num) * ((RatQ.add (RatQ.ofInt 1) x).den : Int)) := by ac_rfl
        rw [eqL, eqR, hF1, hF2]
      apply ratLe_of_equiv_left hLHS
      apply ratLe_of_equiv_right (RatQ.equiv_symm hRHS)
      unfold ratLe
      dsimp only
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      have hsq : 0 ≤ (k : Int) * (x.num * x.num) :=
        Int.mul_nonneg (Int.natCast_nonneg k) (by
          by_cases hs : 0 ≤ x.num
          · exact Int.mul_nonneg hs hs
          · have hneg : 0 ≤ -x.num := by omega
            have hprod : 0 ≤ (-x.num) * (-x.num) := Int.mul_nonneg hneg hneg
            simpa [Int.neg_mul, Int.mul_neg] using hprod)
      have hdx : 0 ≤ (x.den : Int) := Int.natCast_nonneg x.den
      have hdiff : 0 ≤ (k : Int) * (x.num * x.num) * (x.den : Int) :=
        Int.mul_nonneg hsq hdx
      have hexpL : ((x.den : Int) + ((k : Int) + 1) * x.num) * ((x.den : Int) * (x.den : Int)) =
          (x.den : Int) * (x.den : Int) * (x.den : Int) +
          (k : Int) * x.num * (x.den : Int) * (x.den : Int) +
          x.num * (x.den : Int) * (x.den : Int) := by
        simp only [Int.add_mul, Int.one_mul, Int.mul_assoc]
        omega
      have hexpR : ((x.den : Int) + (k : Int) * x.num) * ((x.den : Int) + x.num) * (x.den : Int) =
          (x.den : Int) * (x.den : Int) * (x.den : Int) +
          (k : Int) * x.num * (x.den : Int) * (x.den : Int) +
          x.num * (x.den : Int) * (x.den : Int) +
          (k : Int) * (x.num * x.num) * (x.den : Int) := by
        simp only [Int.add_mul, Int.mul_add]
        have e1 : (x.den : Int) * x.num * (x.den : Int) = x.num * (x.den : Int) * (x.den : Int) := by ac_rfl
        have e2 : (k : Int) * x.num * x.num * (x.den : Int) = (k : Int) * (x.num * x.num) * (x.den : Int) := by ac_rfl
        rw [e1, e2]
        omega
      rw [hexpL, hexpR]
      omega
    exact ratLe_trans halg hstep

/-- 4a. Exponential strictly dominates linear: `n < 2^n` for all `n : Nat`. -/
theorem two_pow_gt_nat (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- 4b. Exponential strictly dominates quadratic for `n ≥ 5`: `n * n < 2^n`. -/
theorem two_pow_gt_sq {n : Nat} (hn : 5 ≤ n) : n * n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · rw [hk]; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ]
      have hquad : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have h2k : 2 * k + 1 ≤ k * k := by
        have h3 : 5 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        omega
      omega

/-- 5. Factorial exponential lower bound: `2^n ≤ (n + 1)!` for all `n : Nat`. -/
theorem fact_ge_two_pow (n : Nat) : 2 ^ n ≤ bFact (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    unfold bFact
    have hmul : 2 * bFact (k + 1) ≤ (k + 1 + 1) * bFact (k + 1) :=
      Nat.mul_le_mul_right (bFact (k + 1)) (by omega)
    omega

end RustMath.Cert
