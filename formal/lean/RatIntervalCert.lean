/-
  RustMath v5.3 Formal Verification:
  Soundness of Exact Rational Interval Arithmetic (`RatIntervalCert`).
  Proves the Fundamental Enclosure Theorems over `RatQ` for:
    - Addition:       x ∈ I ∧ y ∈ J → x + y ∈ I + J
    - Negation:       x ∈ I → -x ∈ -I
    - Subtraction:    x ∈ I ∧ y ∈ J → x - y ∈ I - J
    - Multiplication: x ∈ I ∧ y ∈ J → x * y ∈ I * J (via corner min4/max4)
    - Zero-exclusion: 0 ∉ I → ∀ x ∈ I, x ≠ 0 (certifies nonzero denominators / root-free intervals)
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Order relation `a ≤ b` on `RatQ` via cross-multiplication (denominators are positive). -/
def ratLe (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def ratLeBool (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

theorem ratLeBool_true_iff (a b : RatQ) : ratLeBool a b = true ↔ ratLe a b := by
  unfold ratLeBool ratLe
  simp

theorem ratLeBool_false_iff (a b : RatQ) : ratLeBool a b = false ↔ ¬ ratLe a b := by
  unfold ratLeBool ratLe
  simp

theorem ratLe_refl (a : RatQ) : ratLe a a := Int.le_refl _

theorem ratLe_total (a b : RatQ) : ratLe a b ∨ ratLe b a := by
  unfold ratLe
  omega

theorem ratLe_trans {a b c : RatQ} (h1 : ratLe a b) (h2 : ratLe b c) : ratLe a c := by
  unfold ratLe at *
  have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have hc : (c.den : Int) > 0 := Int.natCast_pos.mpr c.den_pos
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have eq1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
    omega
  if hle : a.num * (c.den : Int) ≤ c.num * (a.den : Int) then
    exact hle
  else
    have hgt : c.num * (a.den : Int) * (b.den : Int) < a.num * (c.den : Int) * (b.den : Int) :=
      Int.mul_lt_mul_of_pos_right (by omega) hb
    omega

theorem ratLe_of_equiv_left {a a' b : RatQ} (heq : RatQ.Equiv a a') (h : ratLe a' b) :
    ratLe a b := by
  have ha : ratLe a a' := by
    unfold ratLe RatQ.Equiv at *
    omega
  exact ratLe_trans ha h

theorem ratLe_of_equiv_right {a b b' : RatQ} (heq : RatQ.Equiv b b') (h : ratLe a b) :
    ratLe a b' := by
  have hb : ratLe b b' := by
    unfold ratLe RatQ.Equiv at *
    omega
  exact ratLe_trans h hb

theorem ratLe_add {a a' b b' : RatQ} (ha : ratLe a a') (hb : ratLe b b') :
    ratLe (RatQ.add a b) (RatQ.add a' b') := by
  apply ratLe_of_equiv_left (RatQ.add_equiv_raw a b)
  apply ratLe_of_equiv_right (RatQ.equiv_symm (RatQ.add_equiv_raw a' b'))
  unfold ratLe at *
  simp only [Int.natCast_mul]
  have hda : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hdb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have hda' : (a'.den : Int) > 0 := Int.natCast_pos.mpr a'.den_pos
  have hdb' : (b'.den : Int) > 0 := Int.natCast_pos.mpr b'.den_pos
  have h1 : a.num * (a'.den : Int) * ((b.den : Int) * (b'.den : Int)) ≤
      a'.num * (a.den : Int) * ((b.den : Int) * (b'.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (by omega) (by omega))
  have h2 : b.num * (b'.den : Int) * ((a.den : Int) * (a'.den : Int)) ≤
      b'.num * (b.den : Int) * ((a.den : Int) * (a'.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hb (Int.mul_nonneg (by omega) (by omega))
  have hlhs : (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
      a.num * (a'.den : Int) * ((b.den : Int) * (b'.den : Int)) +
      b.num * (b'.den : Int) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  have hrhs : (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
      a'.num * (a.den : Int) * ((b.den : Int) * (b'.den : Int)) +
      b'.num * (b.den : Int) * ((a.den : Int) * (a'.den : Int)) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hlhs, hrhs]
  omega

theorem ratLe_neg {a b : RatQ} (h : ratLe a b) : ratLe (RatQ.neg b) (RatQ.neg a) := by
  unfold ratLe RatQ.neg at *
  simp only [Int.neg_mul]
  omega

theorem ratLe_mul_nonneg_right {a b c : RatQ} (hab : ratLe a b) (hc : 0 ≤ c.num) :
    ratLe (RatQ.mul a c) (RatQ.mul b c) := by
  apply ratLe_of_equiv_left (RatQ.mul_equiv_raw a c)
  apply ratLe_of_equiv_right (RatQ.equiv_symm (RatQ.mul_equiv_raw b c))
  unfold ratLe at *
  simp only [Int.natCast_mul]
  have hdc : (c.den : Int) > 0 := Int.natCast_pos.mpr c.den_pos
  have hmul : a.num * (b.den : Int) * (c.num * (c.den : Int)) ≤
      b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (by omega))
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      a.num * (b.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact hmul

theorem ratLe_mul_nonpos_right {a b c : RatQ} (hab : ratLe a b) (hc : c.num ≤ 0) :
    ratLe (RatQ.mul b c) (RatQ.mul a c) := by
  apply ratLe_of_equiv_left (RatQ.mul_equiv_raw b c)
  apply ratLe_of_equiv_right (RatQ.equiv_symm (RatQ.mul_equiv_raw a c))
  unfold ratLe at *
  simp only [Int.natCast_mul]
  have hdc : (c.den : Int) > 0 := Int.natCast_pos.mpr c.den_pos
  have hneg : 0 ≤ -c.num := by omega
  have hmul : a.num * (b.den : Int) * ((-c.num) * (c.den : Int)) ≤
      b.num * (a.den : Int) * ((-c.num) * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hneg (by omega))
  have e1 : a.num * (b.den : Int) * ((-c.num) * (c.den : Int)) =
      -(a.num * c.num * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.neg_mul, Int.mul_neg]
    congr 1
    ac_rfl
  have e2 : b.num * (a.den : Int) * ((-c.num) * (c.den : Int)) =
      -(b.num * c.num * ((a.den : Int) * (c.den : Int))) := by
    simp only [Int.neg_mul, Int.mul_neg]
    congr 1
    ac_rfl
  rw [e1, e2] at hmul
  omega

theorem ratLe_mul_nonneg_left {a b c : RatQ} (hab : ratLe a b) (hc : 0 ≤ c.num) :
    ratLe (RatQ.mul c a) (RatQ.mul c b) := by
  apply ratLe_of_equiv_left (RatQ.mul_comm c a)
  apply ratLe_of_equiv_right (RatQ.mul_comm b c)
  exact ratLe_mul_nonneg_right hab hc

theorem ratLe_mul_nonpos_left {a b c : RatQ} (hab : ratLe a b) (hc : c.num ≤ 0) :
    ratLe (RatQ.mul c b) (RatQ.mul c a) := by
  apply ratLe_of_equiv_left (RatQ.mul_comm c b)
  apply ratLe_of_equiv_right (RatQ.mul_comm a c)
  exact ratLe_mul_nonpos_right hab hc

def ratMin (a b : RatQ) : RatQ :=
  if ratLeBool a b then a else b

def ratMax (a b : RatQ) : RatQ :=
  if ratLeBool a b then b else a

theorem ratMin_le_left (a b : RatQ) : ratLe (ratMin a b) a := by
  unfold ratMin
  cases h : ratLeBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot := (ratLeBool_false_iff a b).mp h
    rcases ratLe_total a b with hab | hba
    · exact False.elim (hnot hab)
    · exact hba
  · simp only [↓reduceIte]
    exact ratLe_refl a

theorem ratMin_le_right (a b : RatQ) : ratLe (ratMin a b) b := by
  unfold ratMin
  cases h : ratLeBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ratLe_refl b
  · simp only [↓reduceIte]
    exact (ratLeBool_true_iff a b).mp h

theorem le_ratMax_left (a b : RatQ) : ratLe a (ratMax a b) := by
  unfold ratMax
  cases h : ratLeBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ratLe_refl a
  · simp only [↓reduceIte]
    exact (ratLeBool_true_iff a b).mp h

theorem le_ratMax_right (a b : RatQ) : ratLe b (ratMax a b) := by
  unfold ratMax
  cases h : ratLeBool a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot := (ratLeBool_false_iff a b).mp h
    rcases ratLe_total a b with hab | hba
    · exact False.elim (hnot hab)
    · exact hba
  · simp only [↓reduceIte]
    exact ratLe_refl b

/-- Closed exact rational interval `[lo, hi]`. -/
structure ClosedRatInterval where
  lo : RatQ
  hi : RatQ
deriving DecidableEq, Repr

/-- Exact point interval `[a, a]`. -/
def ClosedRatInterval.point (a : RatQ) : ClosedRatInterval := ⟨a, a⟩

/-- Enclosure predicate `x ∈ [I.lo, I.hi]`. -/
def ClosedRatInterval.mem (I : ClosedRatInterval) (x : RatQ) : Prop :=
  ratLe I.lo x ∧ ratLe x I.hi

theorem intervalPoint_sound (a : RatQ) : (ClosedRatInterval.point a).mem a :=
  ⟨ratLe_refl a, ratLe_refl a⟩

def intervalAdd (I J : ClosedRatInterval) : ClosedRatInterval :=
  ⟨RatQ.add I.lo J.lo, RatQ.add I.hi J.hi⟩

def intervalNeg (I : ClosedRatInterval) : ClosedRatInterval :=
  ⟨RatQ.neg I.hi, RatQ.neg I.lo⟩

def intervalSub (I J : ClosedRatInterval) : ClosedRatInterval :=
  intervalAdd I (intervalNeg J)

def intervalMul (I J : ClosedRatInterval) : ClosedRatInterval :=
  let p1 := RatQ.mul I.lo J.lo
  let p2 := RatQ.mul I.lo J.hi
  let p3 := RatQ.mul I.hi J.lo
  let p4 := RatQ.mul I.hi J.hi
  ⟨ratMin (ratMin p1 p2) (ratMin p3 p4), ratMax (ratMax p1 p2) (ratMax p3 p4)⟩

/-- Decidable check that `[I.lo, I.hi]` is strictly separated from `0`. -/
def intervalDisjointZero (I : ClosedRatInterval) : Bool :=
  decide (0 < I.lo.num) || decide (I.hi.num < 0)

theorem intervalAdd_sound (I J : ClosedRatInterval) (x y : RatQ)
    (hx : I.mem x) (hy : J.mem y) :
    (intervalAdd I J).mem (RatQ.add x y) :=
  ⟨ratLe_add hx.1 hy.1, ratLe_add hx.2 hy.2⟩

theorem intervalNeg_sound (I : ClosedRatInterval) (x : RatQ) (hx : I.mem x) :
    (intervalNeg I).mem (RatQ.neg x) :=
  ⟨ratLe_neg hx.2, ratLe_neg hx.1⟩

theorem intervalSub_sound (I J : ClosedRatInterval) (x y : RatQ)
    (hx : I.mem x) (hy : J.mem y) :
    (intervalSub I J).mem (RatQ.sub x y) :=
  intervalAdd_sound I (intervalNeg J) x (RatQ.neg y) hx (intervalNeg_sound J y hy)

/-- Multiplication enclosure: for all `x ∈ [I.lo, I.hi]` and `y ∈ [J.lo, J.hi]`,
    `x * y` lies between the minimum and maximum of the four corner products. -/
theorem intervalMul_sound (I J : ClosedRatInterval) (x y : RatQ)
    (hx : I.mem x) (hy : J.mem y) :
    (intervalMul I J).mem (RatQ.mul x y) := by
  unfold intervalMul ClosedRatInterval.mem
  let p1 := RatQ.mul I.lo J.lo
  let p2 := RatQ.mul I.lo J.hi
  let p3 := RatQ.mul I.hi J.lo
  let p4 := RatQ.mul I.hi J.hi
  let loM := ratMin (ratMin p1 p2) (ratMin p3 p4)
  let hiM := ratMax (ratMax p1 p2) (ratMax p3 p4)
  have hp1_lo : ratLe loM p1 := ratLe_trans (ratMin_le_left _ _) (ratMin_le_left _ _)
  have hp2_lo : ratLe loM p2 := ratLe_trans (ratMin_le_left _ _) (ratMin_le_right _ _)
  have hp3_lo : ratLe loM p3 := ratLe_trans (ratMin_le_right _ _) (ratMin_le_left _ _)
  have hp4_lo : ratLe loM p4 := ratLe_trans (ratMin_le_right _ _) (ratMin_le_right _ _)
  have hp1_hi : ratLe p1 hiM := ratLe_trans (le_ratMax_left _ _) (le_ratMax_left _ _)
  have hp2_hi : ratLe p2 hiM := ratLe_trans (le_ratMax_right _ _) (le_ratMax_left _ _)
  have hp3_hi : ratLe p3 hiM := ratLe_trans (le_ratMax_left _ _) (le_ratMax_right _ _)
  have hp4_hi : ratLe p4 hiM := ratLe_trans (le_ratMax_right _ _) (le_ratMax_right _ _)
  -- First bracket `x * y` by `I.lo * y` and `I.hi * y`, then bracket each by corner products.
  if hy0 : 0 ≤ y.num then
    have hxy_lo : ratLe (RatQ.mul I.lo y) (RatQ.mul x y) := ratLe_mul_nonneg_right hx.1 hy0
    have hxy_hi : ratLe (RatQ.mul x y) (RatQ.mul I.hi y) := ratLe_mul_nonneg_right hx.2 hy0
    constructor
    · if hlo0 : 0 ≤ I.lo.num then
        exact ratLe_trans hp1_lo (ratLe_trans (ratLe_mul_nonneg_left hy.1 hlo0) hxy_lo)
      else
        exact ratLe_trans hp2_lo (ratLe_trans (ratLe_mul_nonpos_left hy.2 (by omega)) hxy_lo)
    · if hhi0 : 0 ≤ I.hi.num then
        exact ratLe_trans hxy_hi (ratLe_trans (ratLe_mul_nonneg_left hy.2 hhi0) hp4_hi)
      else
        exact ratLe_trans hxy_hi (ratLe_trans (ratLe_mul_nonpos_left hy.1 (by omega)) hp3_hi)
  else
    have hy_le : y.num ≤ 0 := by omega
    have hxy_lo : ratLe (RatQ.mul I.hi y) (RatQ.mul x y) := ratLe_mul_nonpos_right hx.2 hy_le
    have hxy_hi : ratLe (RatQ.mul x y) (RatQ.mul I.lo y) := ratLe_mul_nonpos_right hx.1 hy_le
    constructor
    · if hhi0 : 0 ≤ I.hi.num then
        exact ratLe_trans hp3_lo (ratLe_trans (ratLe_mul_nonneg_left hy.1 hhi0) hxy_lo)
      else
        exact ratLe_trans hp4_lo (ratLe_trans (ratLe_mul_nonpos_left hy.2 (by omega)) hxy_lo)
    · if hlo0 : 0 ≤ I.lo.num then
        exact ratLe_trans hxy_hi (ratLe_trans (ratLe_mul_nonneg_left hy.2 hlo0) hp2_hi)
      else
        exact ratLe_trans hxy_hi (ratLe_trans (ratLe_mul_nonpos_left hy.1 (by omega)) hp1_hi)

/-- Zero-exclusion soundness: if `intervalDisjointZero I = true`, then `0 ∉ I`. -/
theorem intervalDisjointZero_sound (I : ClosedRatInterval) (x : RatQ)
    (hdisj : intervalDisjointZero I = true) (hx : I.mem x) :
    x.num ≠ 0 := by
  unfold intervalDisjointZero at hdisj
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
  rcases hx with ⟨hlo, hhi⟩
  unfold ratLe at hlo hhi
  have hx_den : (x.den : Int) > 0 := Int.natCast_pos.mpr x.den_pos
  have hlo_den : (I.lo.den : Int) > 0 := Int.natCast_pos.mpr I.lo.den_pos
  have hhi_den : (I.hi.den : Int) > 0 := Int.natCast_pos.mpr I.hi.den_pos
  rcases hdisj with hpos | hneg
  · intro hx0
    rw [hx0, Int.zero_mul] at hlo
    have hmul_pos : 0 < I.lo.num * (x.den : Int) := Int.mul_pos hpos hx_den
    omega
  · intro hx0
    rw [hx0, Int.zero_mul] at hhi
    have hmul_neg : I.hi.num * (x.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg hx_den
    omega

end RustMath.Cert

#print axioms RustMath.Cert.intervalAdd_sound
#print axioms RustMath.Cert.intervalSub_sound
#print axioms RustMath.Cert.intervalMul_sound
#print axioms RustMath.Cert.intervalDisjointZero_sound
