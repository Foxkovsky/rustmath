/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Formal soundness proofs for absolute-value equations/inequalities and exponential
  monotonicity over Q (including sign reversal for base 0 < b < 1):
    1. Absolute value laws over Q:
       - nonnegativity: 0 <= |x|
       - symmetry: |-x| = |x|
       - zero characterization: |x| = 0 <-> x = 0
       - triangle inequality: |x + y| <= |x| + |y|
    2. Absolute-value equation & inequality reduction soundness:
       - |x| = a with a < 0 has NO solution
       - |x| = a with a >= 0 <-> x = a \/ x = -a
       - |x| <= a <-> -a <= x /\ x <= a
       - |x| >= a <-> x <= -a \/ a <= x
    3. Exponential positivity & monotonicity over Q (natural powers b^n):
       - b > 0 -> b^n > 0 (so b^n = c with c <= 0 has NO solution)
       - b > 1 -> m < n -> b^m < b^n (strictly increasing, preserves inequality sign)
       - 0 < b < 1 -> m < n -> b^n < b^m (strictly decreasing, reverses inequality sign)
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Order `a <= b` on `RatQ` via cross-multiplication with positive denominators. -/
def absLe (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Strict order `a < b` on `RatQ` via cross-multiplication with positive denominators. -/
def absLt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

/-- Exact rational absolute value `|x| = (|x.num|, x.den)`. -/
def qAbs (x : RatQ) : RatQ :=
  ⟨(x.num.natAbs : Int), x.den, x.den_pos⟩

/-- Exact natural power `b^n` on `RatQ`. -/
def qPow (b : RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | n + 1 => RatQ.mul (qPow b n) b

private theorem den_pos_int (a : RatQ) : (a.den : Int) > 0 :=
  Int.natCast_pos.mpr a.den_pos

private theorem absLe_congr_left {a a' b : RatQ} (heq : RatQ.Equiv a a') (h : absLe a b) :
    absLe a' b := by
  unfold RatQ.Equiv at heq
  unfold absLe at h ⊢
  have hda : (a.den : Int) > 0 := den_pos_int a
  have h1 : a'.num * (b.den : Int) * (a.den : Int) = a.num * (b.den : Int) * (a'.den : Int) := by
    have hmul : a'.num * (a.den : Int) = a.num * (a'.den : Int) := heq.symm
    calc
      a'.num * (b.den : Int) * (a.den : Int) = a'.num * (a.den : Int) * (b.den : Int) := by ac_rfl
      _ = a.num * (a'.den : Int) * (b.den : Int) := by rw [hmul]
      _ = a.num * (b.den : Int) * (a'.den : Int) := by ac_rfl
  have h2 : a.num * (b.den : Int) * (a'.den : Int) ≤ b.num * (a.den : Int) * (a'.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (den_pos_int a'))
  have h3 : a'.num * (b.den : Int) * (a.den : Int) ≤ b.num * (a'.den : Int) * (a.den : Int) := by
    rw [h1]
    have hcomm : b.num * (a.den : Int) * (a'.den : Int) = b.num * (a'.den : Int) * (a.den : Int) := by
      ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right h3 hda

private theorem absLe_congr_right {a b b' : RatQ} (heq : RatQ.Equiv b b') (h : absLe a b) :
    absLe a b' := by
  unfold RatQ.Equiv at heq
  unfold absLe at h ⊢
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have h1 : b.num * (a.den : Int) * (b'.den : Int) = b'.num * (a.den : Int) * (b.den : Int) := by
    calc
      b.num * (a.den : Int) * (b'.den : Int) = b.num * (b'.den : Int) * (a.den : Int) := by ac_rfl
      _ = b'.num * (b.den : Int) * (a.den : Int) := by rw [heq]
      _ = b'.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have h2 : a.num * (b.den : Int) * (b'.den : Int) ≤ b.num * (a.den : Int) * (b'.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (den_pos_int b'))
  have h3 : a.num * (b'.den : Int) * (b.den : Int) ≤ b'.num * (a.den : Int) * (b.den : Int) := by
    rw [← h1]
    have hcomm : a.num * (b'.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (b'.den : Int) := by
      ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right h3 hdb

private theorem absLt_congr_left {a a' b : RatQ} (heq : RatQ.Equiv a a') (h : absLt a b) :
    absLt a' b := by
  unfold RatQ.Equiv at heq
  unfold absLt at h ⊢
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hda' : (a'.den : Int) > 0 := den_pos_int a'
  have h1 : a'.num * (b.den : Int) * (a.den : Int) = a.num * (b.den : Int) * (a'.den : Int) := by
    have hmul : a'.num * (a.den : Int) = a.num * (a'.den : Int) := heq.symm
    calc
      a'.num * (b.den : Int) * (a.den : Int) = a'.num * (a.den : Int) * (b.den : Int) := by ac_rfl
      _ = a.num * (a'.den : Int) * (b.den : Int) := by rw [hmul]
      _ = a.num * (b.den : Int) * (a'.den : Int) := by ac_rfl
  have h2 : a.num * (b.den : Int) * (a'.den : Int) < b.num * (a.den : Int) * (a'.den : Int) :=
    Int.mul_lt_mul_of_pos_right h hda'
  have h3 : a'.num * (b.den : Int) * (a.den : Int) < b.num * (a'.den : Int) * (a.den : Int) := by
    rw [h1]
    have hcomm : b.num * (a.den : Int) * (a'.den : Int) = b.num * (a'.den : Int) * (a.den : Int) := by
      ac_rfl
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hda)

private theorem absLt_congr_right {a b b' : RatQ} (heq : RatQ.Equiv b b') (h : absLt a b) :
    absLt a b' := by
  unfold RatQ.Equiv at heq
  unfold absLt at h ⊢
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have hdb' : (b'.den : Int) > 0 := den_pos_int b'
  have h1 : b.num * (a.den : Int) * (b'.den : Int) = b'.num * (a.den : Int) * (b.den : Int) := by
    calc
      b.num * (a.den : Int) * (b'.den : Int) = b.num * (b'.den : Int) * (a.den : Int) := by ac_rfl
      _ = b'.num * (b.den : Int) * (a.den : Int) := by rw [heq]
      _ = b'.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have h2 : a.num * (b.den : Int) * (b'.den : Int) < b.num * (a.den : Int) * (b'.den : Int) :=
    Int.mul_lt_mul_of_pos_right h hdb'
  have h3 : a.num * (b'.den : Int) * (b.den : Int) < b'.num * (a.den : Int) * (b.den : Int) := by
    rw [← h1]
    have hcomm : a.num * (b'.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (b'.den : Int) := by
      ac_rfl
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdb)

/-- 1a. Nonnegativity: `0 <= |x|`. -/
theorem qAbs_nonneg (x : RatQ) : absLe RatQ.zero (qAbs x) := by
  unfold absLe RatQ.zero qAbs
  dsimp only
  simp only [Int.zero_mul]
  exact Int.natCast_nonneg _

/-- 1b. Even symmetry: `|-x| = |x|`. -/
theorem qAbs_neg (x : RatQ) : qAbs (RatQ.neg x) = qAbs x := by
  unfold qAbs RatQ.neg
  simp

/-- 1c. Zero characterization: `|x| ~ 0 <-> x ~ 0`. -/
theorem qAbs_eq_zero_iff (x : RatQ) :
    RatQ.Equiv (qAbs x) RatQ.zero ↔ RatQ.Equiv x RatQ.zero := by
  unfold RatQ.Equiv qAbs RatQ.zero
  dsimp only
  simp only [Int.zero_mul]
  omega

/-- 1d. Triangle inequality: `|x + y| <= |x| + |y|`. -/
theorem qAbs_triangle (x y : RatQ) :
    absLe (qAbs (RatQ.add x y)) (RatQ.add (qAbs x) (qAbs y)) := by
  have hsum : RatQ.Equiv (RatQ.add x y)
      ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den,
        Nat.mul_pos x.den_pos y.den_pos⟩ := RatQ.add_equiv_raw x y
  have hraw : RatQ.Equiv (RatQ.add (qAbs x) (qAbs y))
      ⟨(qAbs x).num * (y.den : Int) + (qAbs y).num * (x.den : Int), x.den * y.den,
        Nat.mul_pos x.den_pos y.den_pos⟩ := RatQ.add_equiv_raw (qAbs x) (qAbs y)
  have hqabs_congr : RatQ.Equiv (qAbs (RatQ.add x y))
      (qAbs ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den,
        Nat.mul_pos x.den_pos y.den_pos⟩) := by
    unfold RatQ.Equiv at hsum ⊢
    unfold qAbs
    dsimp only at hsum ⊢
    have hnat : ((RatQ.add x y).num * ((x.den * y.den : Nat) : Int)).natAbs =
        ((x.num * (y.den : Int) + y.num * (x.den : Int)) * ((RatQ.add x y).den : Int)).natAbs :=
      congrArg Int.natAbs hsum
    simp only [Int.natAbs_mul] at hnat
    have hd1 : (((RatQ.add x y).den : Int)).natAbs = (RatQ.add x y).den := by omega
    have hd2 : (((x.den * y.den : Nat) : Int)).natAbs = x.den * y.den := by omega
    rw [hd1, hd2] at hnat
    have hcast : (((RatQ.add x y).num.natAbs * (x.den * y.den) : Nat) : Int) =
        (((x.num * (y.den : Int) + y.num * (x.den : Int)).natAbs * (RatQ.add x y).den : Nat) : Int) :=
      congrArg Int.ofNat hnat
    simpa only [Int.natCast_mul] using hcast
  apply absLe_congr_left (RatQ.equiv_symm hqabs_congr)
  apply absLe_congr_right (RatQ.equiv_symm hraw)
  unfold absLe qAbs
  dsimp only
  have hdx : (x.den : Int) > 0 := den_pos_int x
  have hdy : (y.den : Int) > 0 := den_pos_int y
  have hdxy : ((x.den * y.den : Nat) : Int) > 0 := Int.natCast_pos.mpr (Nat.mul_pos x.den_pos y.den_pos)
  apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt hdxy)
  have hx : -((x.num.natAbs : Nat) : Int) ≤ x.num ∧ x.num ≤ ((x.num.natAbs : Nat) : Int) := by omega
  have hy : -((y.num.natAbs : Nat) : Int) ≤ y.num ∧ y.num ≤ ((y.num.natAbs : Nat) : Int) := by omega
  have hx1 : x.num * (y.den : Int) ≤ ((x.num.natAbs : Nat) : Int) * (y.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hx.2 (Int.le_of_lt hdy)
  have hx2 : -(((x.num.natAbs : Nat) : Int) * (y.den : Int)) ≤ x.num * (y.den : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hx.1 (Int.le_of_lt hdy)
    simpa [Int.neg_mul] using this
  have hy1 : y.num * (x.den : Int) ≤ ((y.num.natAbs : Nat) : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hy.2 (Int.le_of_lt hdx)
  have hy2 : -(((y.num.natAbs : Nat) : Int) * (x.den : Int)) ≤ y.num * (x.den : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hy.1 (Int.le_of_lt hdx)
    simpa [Int.neg_mul] using this
  omega

/-- 2a. Negative-RHS impossibility: if `a < 0`, `|x| = a` has no rational solution. -/
theorem qAbs_eq_neg_impossible (x a : RatQ) (hneg : absLt a RatQ.zero) :
    ¬ RatQ.Equiv (qAbs x) a := by
  intro heq
  unfold absLt RatQ.zero at hneg
  dsimp only at hneg
  have ha_neg : a.num < 0 := by omega
  unfold RatQ.Equiv qAbs at heq
  dsimp only at heq
  have hdx : (x.den : Int) > 0 := den_pos_int x
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hpos : ((x.num.natAbs : Nat) : Int) * (a.den : Int) ≥ 0 :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hda)
  have hneg2 : a.num * (x.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha_neg hdx
  omega

/-- 2b. Absolute-value equation reduction: for `a >= 0`, `|x| ~ a <-> x ~ a \/ x ~ -a`. -/
theorem qAbs_eq_iff (x a : RatQ) (ha : absLe RatQ.zero a) :
    RatQ.Equiv (qAbs x) a ↔ RatQ.Equiv x a ∨ RatQ.Equiv x (RatQ.neg a) := by
  unfold absLe RatQ.zero at ha
  dsimp only at ha
  have ha_nn : a.num ≥ 0 := by omega
  unfold RatQ.Equiv qAbs RatQ.neg
  dsimp only
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hdx : (x.den : Int) > 0 := den_pos_int x
  have hcases : ((x.num.natAbs : Nat) : Int) = x.num ∨ ((x.num.natAbs : Nat) : Int) = -x.num := by
    omega
  constructor
  · intro heq
    rcases hcases with h1 | h2
    · left; rw [h1] at heq; exact heq
    · right
      rw [h2, Int.neg_mul] at heq
      have hneg_eq : x.num * (a.den : Int) = -(a.num * (x.den : Int)) := by omega
      simpa [Int.neg_mul] using hneg_eq
  · intro hdisj
    rcases hdisj with h1 | h2
    · have hmul : x.num * (a.den : Int) ≥ 0 := by
        rw [h1]; exact Int.mul_nonneg ha_nn (Int.le_of_lt hdx)
      have hx_nn : x.num ≥ 0 := by
        by_cases hxn : x.num < 0
        · have := Int.mul_neg_of_neg_of_pos hxn hda; omega
        · omega
      have habs : ((x.num.natAbs : Nat) : Int) = x.num := by omega
      rw [habs]; exact h1
    · have hmul : x.num * (a.den : Int) ≤ 0 := by
        rw [h2, Int.neg_mul]
        have := Int.mul_nonneg ha_nn (Int.le_of_lt hdx)
        omega
      have hx_np : x.num ≤ 0 := by
        by_cases hxp : x.num > 0
        · have := Int.mul_pos hxp hda; omega
        · omega
      have habs : ((x.num.natAbs : Nat) : Int) = -x.num := by omega
      rw [habs, Int.neg_mul, h2, Int.neg_mul]
      omega

/-- 2c. Bounded absolute-value inequality: `|x| <= a <-> -a <= x /\ x <= a`. -/
theorem qAbs_le_iff (x a : RatQ) :
    absLe (qAbs x) a ↔ absLe (RatQ.neg a) x ∧ absLe x a := by
  unfold absLe qAbs RatQ.neg
  dsimp only
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hcases : (((x.num.natAbs : Nat) : Int) = x.num ∧ x.num ≥ 0) ∨
      (((x.num.natAbs : Nat) : Int) = -x.num ∧ x.num < 0) := by omega
  constructor
  · intro h
    rcases hcases with ⟨heq, hxnn⟩ | ⟨heq, hxn⟩
    · rw [heq] at h
      have hnonneg : x.num * (a.den : Int) ≥ 0 := Int.mul_nonneg hxnn (Int.le_of_lt hda)
      simp only [Int.neg_mul]
      omega
    · rw [heq, Int.neg_mul] at h
      have hneg : x.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hxn hda
      simp only [Int.neg_mul]
      omega
  · rintro ⟨hlo, hhi⟩
    simp only [Int.neg_mul] at hlo
    rcases hcases with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact hhi
    · rw [heq, Int.neg_mul]; omega

/-- 2d. Unbounded absolute-value inequality: `|x| >= a <-> x <= -a \/ a <= x`. -/
theorem qAbs_ge_iff (x a : RatQ) :
    absLe a (qAbs x) ↔ absLe x (RatQ.neg a) ∨ absLe a x := by
  unfold absLe qAbs RatQ.neg
  dsimp only
  have hcases : ((x.num.natAbs : Nat) : Int) = x.num ∨ ((x.num.natAbs : Nat) : Int) = -x.num := by
    omega
  constructor
  · intro h
    rcases hcases with heq | heq
    · right; rw [heq] at h; exact h
    · left; rw [heq, Int.neg_mul] at h; simp only [Int.neg_mul]; omega
  · intro hdisj
    have hmax : x.num * (a.den : Int) ≤ ((x.num.natAbs : Nat) : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (den_pos_int a))
    have hmin : (-x.num) * (a.den : Int) ≤ ((x.num.natAbs : Nat) : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (den_pos_int a))
    rcases hdisj with hlo | hhi
    · simp only [Int.neg_mul] at hlo hmin
      omega
    · omega

private theorem mul_pos_rat {a b : RatQ} (ha : absLt RatQ.zero a) (hb : absLt RatQ.zero b) :
    absLt RatQ.zero (RatQ.mul a b) := by
  apply absLt_congr_right (RatQ.equiv_symm (RatQ.mul_equiv_raw a b))
  unfold absLt RatQ.zero at ha hb ⊢
  dsimp only at ha hb ⊢
  have ha' : a.num > 0 := by omega
  have hb' : b.num > 0 := by omega
  have hprod : a.num * b.num > 0 := Int.mul_pos ha' hb'
  omega

private theorem mul_lt_mul_pos_left {c a b : RatQ}
    (hc : absLt RatQ.zero c) (hab : absLt a b) :
    absLt (RatQ.mul c a) (RatQ.mul c b) := by
  apply absLt_congr_left (RatQ.equiv_symm (RatQ.mul_equiv_raw c a))
  apply absLt_congr_right (RatQ.equiv_symm (RatQ.mul_equiv_raw c b))
  unfold absLt RatQ.zero at hc
  dsimp only at hc
  have hc' : c.num > 0 := by omega
  unfold absLt at hab ⊢
  dsimp only
  simp only [Int.natCast_mul]
  have hdc : (c.den : Int) > 0 := den_pos_int c
  have h1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have h2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc' hdc)

private theorem absLt_trans {a b c : RatQ} (h1 : absLt a b) (h2 : absLt b c) :
    absLt a c := by
  unfold absLt at h1 h2 ⊢
  have hda : (a.den : Int) > 0 := den_pos_int a
  have hdb : (b.den : Int) > 0 := den_pos_int b
  have hdc : (c.den : Int) > 0 := den_pos_int c
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hdc
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hda
  have eq1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have eq2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have eq3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    omega
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hdb)

/-- 3a. Positivity of powers: if `b > 0`, then `b^n > 0` for all `n : Nat`. -/
theorem qPow_pos (b : RatQ) (hb : absLt RatQ.zero b) : ∀ n : Nat, absLt RatQ.zero (qPow b n)
  | 0 => by unfold qPow absLt RatQ.zero RatQ.one; dsimp only; omega
  | n + 1 => mul_pos_rat (qPow_pos b hb n) hb

/-- 3b. No nonpositive-RHS exponential solution: `b > 0` and `c <= 0` implies `b^n != c`. -/
theorem qPow_eq_nonpos_impossible (b c : RatQ) (n : Nat)
    (hb : absLt RatQ.zero b) (hc : absLe c RatQ.zero) :
    ¬ RatQ.Equiv (qPow b n) c := by
  intro heq
  have hpos := qPow_pos b hb n
  have hpos_c : absLt RatQ.zero c := absLt_congr_right heq hpos
  unfold absLt RatQ.zero at hpos_c
  unfold absLe RatQ.zero at hc
  dsimp only at hpos_c hc
  omega

/-- 3c. Step monotonicity for `b > 1`: `b^n < b^(n+1)`. -/
theorem qPow_step_gt_one (b : RatQ) (hb : absLt RatQ.one b) (n : Nat) :
    absLt (qPow b n) (qPow b (n + 1)) := by
  have hb_pos : absLt RatQ.zero b := by
    apply absLt_trans _ hb
    unfold absLt RatQ.zero RatQ.one; dsimp only; omega
  have hpn : absLt RatQ.zero (qPow b n) := qPow_pos b hb_pos n
  have hmul := mul_lt_mul_pos_left hpn hb
  have hone : RatQ.Equiv (RatQ.mul (qPow b n) RatQ.one) (qPow b n) := by
    apply RatQ.equiv_trans (RatQ.mul_equiv_raw (qPow b n) RatQ.one)
    unfold RatQ.Equiv RatQ.one
    simp
  exact absLt_congr_left hone hmul

/-- 3d. Strict increasing monotonicity for `b > 1`: `m < n -> b^m < b^n`. -/
theorem qPow_strict_inc (b : RatQ) (hb : absLt RatQ.one b) :
    ∀ {m n : Nat}, m < n → absLt (qPow b m) (qPow b n)
  | m, n + 1, hlt => by
    by_cases heq : m = n
    · subst heq; exact qPow_step_gt_one b hb m
    · have hlt' : m < n := by omega
      exact absLt_trans (qPow_strict_inc b hb hlt') (qPow_step_gt_one b hb n)

/-- 3e. Step anti-monotonicity for `0 < b < 1`: `b^(n+1) < b^n` (inequality sign reversal). -/
theorem qPow_step_lt_one (b : RatQ) (hb_pos : absLt RatQ.zero b) (hb_lt1 : absLt b RatQ.one)
    (n : Nat) :
    absLt (qPow b (n + 1)) (qPow b n) := by
  have hpn : absLt RatQ.zero (qPow b n) := qPow_pos b hb_pos n
  have hmul := mul_lt_mul_pos_left hpn hb_lt1
  have hone : RatQ.Equiv (RatQ.mul (qPow b n) RatQ.one) (qPow b n) := by
    apply RatQ.equiv_trans (RatQ.mul_equiv_raw (qPow b n) RatQ.one)
    unfold RatQ.Equiv RatQ.one
    simp
  exact absLt_congr_right hone hmul

/-- 3f. Strict decreasing monotonicity for `0 < b < 1`: `m < n -> b^n < b^m`. -/
theorem qPow_strict_dec (b : RatQ) (hb_pos : absLt RatQ.zero b) (hb_lt1 : absLt b RatQ.one) :
    ∀ {m n : Nat}, m < n → absLt (qPow b n) (qPow b m)
  | m, n + 1, hlt => by
    by_cases heq : m = n
    · subst heq; exact qPow_step_lt_one b hb_pos hb_lt1 m
    · have hlt' : m < n := by omega
      exact absLt_trans (qPow_step_lt_one b hb_pos hb_lt1 n) (qPow_strict_dec b hb_pos hb_lt1 hlt')

end RustMath.Cert
