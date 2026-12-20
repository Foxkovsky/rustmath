/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive formal proofs for classical algebraic inequalities over Int and RatQ:
    1. Two-variable AM-GM:
         4 * a * b <= (a + b)^2,  with equality iff a = b
    2. Two-variable QM-AM (root-mean-square >= arithmetic mean):
         (a + b)^2 <= 2 * (a^2 + b^2),  with equality iff a = b
    3. Two-pair Rearrangement / Chebyshev inequality:
         a <= b -> c <= d -> a * d + b * c <= a * c + b * d
    4. Bernoulli's inequality over Q for rational x >= -1 and all n : Nat:
         1 + n * x <= (1 + x)^n
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import AbsExpIneqCert

namespace RustMath.Cert

private theorem int_sq_nonneg_m (u : Int) : 0 ≤ u * u := by
  by_cases h : u ≥ 0
  · exact Int.mul_nonneg h h
  · have hn : -u ≥ 0 := by omega
    have hm : (-u) * (-u) ≥ 0 := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg] using hm

/-- 1a. Two-variable AM-GM: `4 * a * b <= (a + b)^2`. -/
theorem am_gm_two (a b : Int) : 4 * a * b ≤ (a + b) * (a + b) := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg_m (a - b)
  have hdiff : (a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hc : b * a = a * b := Int.mul_comm b a
    have h4 : 4 * a * b = 4 * (a * b) := by ac_rfl
    omega
  omega

/-- 1b. AM-GM equality condition: `4 * a * b = (a + b)^2 <-> a = b`. -/
theorem am_gm_two_eq_iff (a b : Int) :
    4 * a * b = (a + b) * (a + b) ↔ a = b := by
  have hdiff : (a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hc : b * a = a * b := Int.mul_comm b a
    have h4 : 4 * a * b = 4 * (a * b) := by ac_rfl
    omega
  constructor
  · intro heq
    have hzero : (a - b) * (a - b) = 0 := by omega
    rcases Int.mul_eq_zero.mp hzero with h | h <;> omega
  · intro heq
    subst heq
    have h4 : 4 * a * a = 4 * (a * a) := by ac_rfl
    simp only [Int.add_mul, Int.mul_add]
    omega

/-- 2a. Two-variable QM-AM: `(a + b)^2 <= 2 * (a^2 + b^2)`. -/
theorem qm_am_two (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg_m (a - b)
  have hdiff : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hc : b * a = a * b := Int.mul_comm b a
    omega
  omega

/-- 2b. QM-AM equality condition: `(a + b)^2 = 2 * (a^2 + b^2) <-> a = b`. -/
theorem qm_am_two_eq_iff (a b : Int) :
    (a + b) * (a + b) = 2 * (a * a + b * b) ↔ a = b := by
  have hdiff : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hc : b * a = a * b := Int.mul_comm b a
    omega
  constructor
  · intro heq
    have hzero : (a - b) * (a - b) = 0 := by omega
    rcases Int.mul_eq_zero.mp hzero with h | h <;> omega
  · intro heq
    subst heq
    simp only [Int.add_mul, Int.mul_add]
    omega

/-- 3. Two-pair Rearrangement / Chebyshev inequality: `a <= b -> c <= d -> a*d + b*c <= a*c + b*d`. -/
theorem rearrangement_two {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  have hprod : 0 ≤ (b - a) * (d - c) := Int.mul_nonneg (by omega) (by omega)
  have hexp : (b - a) * (d - c) = (a * c + b * d) - (a * d + b * c) := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  omega

private theorem den_pos_m (a : RatQ) : (a.den : Int) > 0 :=
  Int.natCast_pos.mpr a.den_pos

private theorem absLe_trans_m {a b c : RatQ} (h1 : absLe a b) (h2 : absLe b c) :
    absLe a c := by
  unfold absLe at h1 h2 ⊢
  have hda : (a.den : Int) > 0 := den_pos_m a
  have hdb : (b.den : Int) > 0 := den_pos_m b
  have hdc : (c.den : Int) > 0 := den_pos_m c
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hda)
  have eq1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have eq2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have eq3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    omega
  exact Int.le_of_mul_le_mul_right hcomb hdb

private theorem absLe_congr_m {a a' b b' : RatQ}
    (ha : RatQ.Equiv a a') (hb : RatQ.Equiv b b') (h : absLe a b) : absLe a' b' := by
  have hstep1 : absLe a' b := by
    unfold RatQ.Equiv at ha
    unfold absLe at h ⊢
    have hda : (a.den : Int) > 0 := den_pos_m a
    have h1 : a'.num * (b.den : Int) * (a.den : Int) = a.num * (b.den : Int) * (a'.den : Int) := by
      have hmul : a'.num * (a.den : Int) = a.num * (a'.den : Int) := ha.symm
      calc
        a'.num * (b.den : Int) * (a.den : Int) = a'.num * (a.den : Int) * (b.den : Int) := by ac_rfl
        _ = a.num * (a'.den : Int) * (b.den : Int) := by rw [hmul]
        _ = a.num * (b.den : Int) * (a'.den : Int) := by ac_rfl
    have h2 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (den_pos_m a'))
    have hcomm : b.num * (a.den : Int) * (a'.den : Int) = b.num * (a'.den : Int) * (a.den : Int) := by ac_rfl
    have h3 : a'.num * (b.den : Int) * (a.den : Int) ≤ b.num * (a'.den : Int) * (a.den : Int) := by omega
    exact Int.le_of_mul_le_mul_right h3 hda
  unfold RatQ.Equiv at hb
  unfold absLe at hstep1 ⊢
  have hdb : (b.den : Int) > 0 := den_pos_m b
  have h1 : b.num * (a'.den : Int) * (b'.den : Int) = b'.num * (a'.den : Int) * (b.den : Int) := by
    calc
      b.num * (a'.den : Int) * (b'.den : Int) = b.num * (b'.den : Int) * (a'.den : Int) := by ac_rfl
      _ = b'.num * (b.den : Int) * (a'.den : Int) := by rw [hb]
      _ = b'.num * (a'.den : Int) * (b.den : Int) := by ac_rfl
  have h2 := Int.mul_le_mul_of_nonneg_right hstep1 (Int.le_of_lt (den_pos_m b'))
  have hcomm : a'.num * (b'.den : Int) * (b.den : Int) = a'.num * (b.den : Int) * (b'.den : Int) := by ac_rfl
  have h3 : a'.num * (b'.den : Int) * (b.den : Int) ≤ b'.num * (a'.den : Int) * (b.den : Int) := by omega
  exact Int.le_of_mul_le_mul_right h3 hdb

private theorem mul_le_mul_nonneg_right_m {a b c : RatQ}
    (hab : absLe a b) (hc : absLe RatQ.zero c) :
    absLe (RatQ.mul a c) (RatQ.mul b c) := by
  apply absLe_congr_m (RatQ.equiv_symm (RatQ.mul_equiv_raw a c))
    (RatQ.equiv_symm (RatQ.mul_equiv_raw b c))
  unfold absLe RatQ.zero at hc
  dsimp only at hc
  have hc' : c.num ≥ 0 := by omega
  unfold absLe at hab ⊢
  dsimp only
  simp only [Int.natCast_mul]
  have hdc : (c.den : Int) > 0 := den_pos_m c
  have h1 : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have h2 : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [h1, h2]
  exact Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc' (Int.le_of_lt hdc))

/-- 4. Bernoulli's inequality over `Q`: for `x >= -1` (`1 + x >= 0`) and all `n : Nat`,
    `1 + n * x <= (1 + x)^n`. -/
theorem bernoulli_rat (x : RatQ) (hx : absLe RatQ.zero (RatQ.add RatQ.one x)) :
    ∀ n : Nat, absLe (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt n) x))
      (qPow (RatQ.add RatQ.one x) n)
  | 0 => by
    have h0 : RatQ.Equiv (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 0) x)) RatQ.one := by
      apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one)
        (RatQ.mul_equiv_raw (RatQ.ofInt 0) x))
      apply RatQ.equiv_trans (RatQ.add_equiv_raw RatQ.one _)
      unfold RatQ.Equiv RatQ.one RatQ.ofInt
      dsimp only
      simp
    exact absLe_congr_m (RatQ.equiv_symm h0) (RatQ.equiv_refl RatQ.one) (by unfold absLe; omega)
  | n + 1 => by
    have ih := bernoulli_rat x hx n
    have hstep := mul_le_mul_nonneg_right_m ih hx
    -- Show `1 + (n + 1)*x <= (1 + n*x) * (1 + x)` because RHS - LHS = n * x^2 >= 0
    have hquad : absLe
        (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt ((n + 1 : Nat) : Int)) x))
        (RatQ.mul (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt n) x)) (RatQ.add RatQ.one x)) := by
      -- Reduce both sides to raw common denominator `x.den * x.den`
      have h1x : RatQ.Equiv (RatQ.add RatQ.one x)
          ⟨(x.den : Int) + x.num, x.den, x.den_pos⟩ := by
        apply RatQ.equiv_trans (RatQ.add_equiv_raw RatQ.one x)
        unfold RatQ.Equiv RatQ.one; dsimp only; simp
      have hnx : RatQ.Equiv (RatQ.mul (RatQ.ofInt n) x)
          ⟨(n : Int) * x.num, x.den, x.den_pos⟩ := by
        apply RatQ.equiv_trans (RatQ.mul_equiv_raw (RatQ.ofInt n) x)
        unfold RatQ.Equiv RatQ.ofInt; dsimp only; simp
      have h1nx : RatQ.Equiv (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt n) x))
          ⟨(x.den : Int) + (n : Int) * x.num, x.den, x.den_pos⟩ := by
        apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) hnx)
        apply RatQ.equiv_trans (RatQ.add_equiv_raw RatQ.one _)
        unfold RatQ.Equiv RatQ.one; dsimp only; simp
      have hrhs : RatQ.Equiv
          (RatQ.mul (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt n) x)) (RatQ.add RatQ.one x))
          ⟨((x.den : Int) + (n : Int) * x.num) * ((x.den : Int) + x.num),
            x.den * x.den, Nat.mul_pos x.den_pos x.den_pos⟩ := by
        apply RatQ.equiv_trans (RatQ.mul_congr h1nx h1x)
        exact RatQ.mul_equiv_raw _ _
      have hlhs : RatQ.Equiv
          (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt ((n + 1 : Nat) : Int)) x))
          ⟨(x.den : Int) + ((n + 1 : Nat) : Int) * x.num, x.den, x.den_pos⟩ := by
        have hm : RatQ.Equiv (RatQ.mul (RatQ.ofInt ((n + 1 : Nat) : Int)) x)
            ⟨((n + 1 : Nat) : Int) * x.num, x.den, x.den_pos⟩ := by
          apply RatQ.equiv_trans (RatQ.mul_equiv_raw _ x)
          unfold RatQ.Equiv RatQ.ofInt; dsimp only; simp
        apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) hm)
        apply RatQ.equiv_trans (RatQ.add_equiv_raw RatQ.one _)
        unfold RatQ.Equiv RatQ.one; dsimp only; simp
      apply absLe_congr_m (RatQ.equiv_symm hlhs) (RatQ.equiv_symm hrhs)
      unfold absLe
      dsimp only
      have hdx : (x.den : Int) > 0 := den_pos_m x
      have hnn : (n : Int) ≥ 0 := Int.natCast_nonneg n
      have hsq : 0 ≤ x.num * x.num := int_sq_nonneg_m x.num
      have hnx2 : 0 ≤ (n : Int) * (x.num * x.num) := Int.mul_nonneg hnn hsq
      have hmul_dx : 0 ≤ (n : Int) * (x.num * x.num) * (x.den : Int) :=
        Int.mul_nonneg hnx2 (Int.le_of_lt hdx)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add, Int.one_mul]
      have e1 : (x.den : Int) * ((x.den : Int) * (x.den : Int)) =
          (x.den : Int) * (x.den : Int) * (x.den : Int) := by ac_rfl
      have e2 : (n : Int) * x.num * ((x.den : Int) * (x.den : Int)) =
          (n : Int) * x.num * (x.den : Int) * (x.den : Int) := by ac_rfl
      have e3 : x.num * ((x.den : Int) * (x.den : Int)) =
          (x.den : Int) * x.num * (x.den : Int) := by ac_rfl
      have e4 : (n : Int) * x.num * x.num * (x.den : Int) =
          (n : Int) * (x.num * x.num) * (x.den : Int) := by ac_rfl
      omega
    exact absLe_trans_m hquad hstep

end RustMath.Cert
