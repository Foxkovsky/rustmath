/-
  RustMath v5.3 Formal Verification:
  Soundness of Algebraic, Radical & Logarithmic Reductions (`AlgRadLogCert`).
  Proves:
    1. Principal square-root reduction `√a = b ↔ b ≥ 0 ∧ b^2 = a` (automatically guaranteeing
       `a ≥ 0`), uniqueness of the principal root over Q, and the negative-RHS counterexample
       proving squaring alone is sound-only without `b ≥ 0`.
    2. Exact identity `√(x^2) = |x|` for all `x ∈ Q` and counterexample `√((-3)^2) ≠ -3`.
    3. Logarithmic sum/product & equality reductions under strict positivity (`u > 0 ∧ v > 0`),
       plus the formal domain-widening counterexample `(-2)*(-3) = 6 > 0` proving `log(u)+log(v)`
       cannot drop the individual positivity guards `u > 0 ∧ v > 0` when combined into `log(u*v)`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Exact rational absolute value `|x| = |x.num| / x.den`. -/
def ratAbsRad (x : RatQ) : RatQ :=
  ⟨(x.num.natAbs : Int), x.den, x.den_pos⟩

/-- Principal square root relation `√a = b` over `Q`: `a ≥ 0 ∧ b ≥ 0 ∧ b^2 = a`. -/
def isPrincipalSqrt (a b : RatQ) : Prop :=
  0 ≤ a.num ∧ 0 ≤ b.num ∧ RatQ.Equiv (RatQ.mul b b) a

private theorem int_sq_nonneg_rad (n : Int) : 0 ≤ n * n := by
  if h : 0 ≤ n then
    exact Int.mul_nonneg h h
  else
    have hpos : 0 ≤ -n := by omega
    have hmul := Int.mul_nonneg hpos hpos
    have heq : (-n) * (-n) = n * n := by simp [Int.neg_mul, Int.mul_neg]
    rw [heq] at hmul
    exact hmul

private theorem rat_equiv_nonneg {a b : RatQ} (h : RatQ.Equiv a b) (ha : 0 ≤ a.num) :
    0 ≤ b.num := by
  unfold RatQ.Equiv at h
  have hda : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hdb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have hprod : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (by omega)
  rw [h] at hprod
  if hb : 0 ≤ b.num then
    exact hb
  else
    have hneg : b.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hda
    omega

private theorem rat_sq_num_nonneg (b : RatQ) : 0 ≤ (RatQ.mul b b).num := by
  have hraw := RatQ.mul_equiv_raw b b
  have hsq : 0 ≤ b.num * b.num := int_sq_nonneg_rad b.num
  exact rat_equiv_nonneg (RatQ.equiv_symm hraw) hsq

/-- Exact bidirectional soundness of principal-square-root reduction:
    `√a = b ↔ b ≥ 0 ∧ b^2 = a` (nonnegativity of `a` follows automatically from `b^2 = a`). -/
theorem principalSqrt_eq_iff (a b : RatQ) :
    isPrincipalSqrt a b ↔ (0 ≤ b.num ∧ RatQ.Equiv (RatQ.mul b b) a) := by
  constructor
  · rintro ⟨_, hb, hsq⟩
    exact ⟨hb, hsq⟩
  · rintro ⟨hb, hsq⟩
    have ha : 0 ≤ a.num := rat_equiv_nonneg hsq (rat_sq_num_nonneg b)
    exact ⟨ha, hb, hsq⟩

/-- Uniqueness of the principal square root over `Q`: if `√a = b1` and `√a = b2`, then `b1 = b2`. -/
theorem principalSqrt_unique {a b1 b2 : RatQ}
    (h1 : isPrincipalSqrt a b1) (h2 : isPrincipalSqrt a b2) :
    RatQ.Equiv b1 b2 := by
  rcases h1 with ⟨_, hb1, hsq1⟩
  rcases h2 with ⟨_, hb2, hsq2⟩
  have hsq : RatQ.Equiv (RatQ.mul b1 b1) (RatQ.mul b2 b2) :=
    RatQ.equiv_trans hsq1 (RatQ.equiv_symm hsq2)
  have hraw1 := RatQ.mul_equiv_raw b1 b1
  have hraw2 := RatQ.mul_equiv_raw b2 b2
  have hcross := RatQ.equiv_trans (RatQ.equiv_symm hraw1) (RatQ.equiv_trans hsq hraw2)
  unfold RatQ.Equiv at hcross ⊢
  simp only [Int.natCast_mul] at hcross
  let x : Int := b1.num * (b2.den : Int)
  let y : Int := b2.num * (b1.den : Int)
  have hx_nonneg : 0 ≤ x := Int.mul_nonneg hb1 (by omega)
  have hy_nonneg : 0 ≤ y := Int.mul_nonneg hb2 (by omega)
  have hxy_sq : x * x = y * y := by
    have e1 : x * x = b1.num * b1.num * ((b2.den : Int) * (b2.den : Int)) := by
      dsimp only [x]; ac_rfl
    have e2 : y * y = b2.num * b2.num * ((b1.den : Int) * (b1.den : Int)) := by
      dsimp only [y]; ac_rfl
    rw [e1, e2]
    exact hcross
  have hdiff : (x - y) * (x + y) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x, hxy_sq]
    omega
  rcases Int.mul_eq_zero.mp hdiff with hsub | hadd
  · omega
  · omega

/-- Counterexample: squaring `b = -2` gives `4 = a`, yet `-2` is NOT the principal root `√4`. -/
theorem principalSqrt_counterexample_neg_rhs :
    RatQ.Equiv (RatQ.mul (RatQ.ofInt (-2)) (RatQ.ofInt (-2))) (RatQ.ofInt 4) ∧
    ¬ isPrincipalSqrt (RatQ.ofInt 4) (RatQ.ofInt (-2)) := by
  refine ⟨by unfold RatQ.Equiv; decide, ?_⟩
  rintro ⟨_, hnonneg, _⟩
  simp [RatQ.ofInt] at hnonneg

/-- Exact algebraic law `√(x^2) = |x|` for every rational `x ∈ Q`. -/
theorem sqrt_sq_eq_abs (x : RatQ) :
    isPrincipalSqrt (RatQ.mul x x) (ratAbsRad x) := by
  rw [principalSqrt_eq_iff]
  constructor
  · exact Int.natCast_nonneg x.num.natAbs
  · apply RatQ.equiv_trans (RatQ.mul_equiv_raw (ratAbsRad x) (ratAbsRad x))
    apply RatQ.equiv_symm
    apply RatQ.equiv_trans (RatQ.mul_equiv_raw x x)
    unfold RatQ.Equiv ratAbsRad
    simp only [Int.natCast_mul]
    have habs : (x.num.natAbs : Int) * (x.num.natAbs : Int) = x.num * x.num := by
      cases x.num with
      | ofNat n => rfl
      | negSucc n =>
        have hnat : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [hnat, Int.negSucc_eq]
        simp [Int.neg_mul, Int.mul_neg]
    rw [← habs]

/-- Counterexample proving `√(x^2) = x` is unsound for negative `x = -3`. -/
theorem sqrt_sq_ne_self_neg :
    ¬ isPrincipalSqrt (RatQ.mul (RatQ.ofInt (-3)) (RatQ.ofInt (-3))) (RatQ.ofInt (-3)) := by
  rintro ⟨_, hnonneg, _⟩
  simp [RatQ.ofInt] at hnonneg

/-- Decidable principal-root checker for `√a = b`. -/
def checkRadEqStep (a b : RatQ) : Bool :=
  a.isCanonical && b.isCanonical &&
  decide (0 ≤ b.num) &&
  (RatQ.mul b b == a)

theorem checkRadEqStep_sound (a b : RatQ) (h : checkRadEqStep a b = true) :
    isPrincipalSqrt a b := by
  unfold checkRadEqStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, _⟩, hb⟩, hsq⟩
  rw [principalSqrt_eq_iff]
  refine ⟨hb, ?_⟩
  rw [hsq]
  exact RatQ.equiv_refl a

/-- Abstract real-domain logarithm model over strictly positive rationals. -/
structure PosLogModel where
  val : RatQ → RatQ
  log_congr : ∀ {u v : RatQ}, 0 < u.num → 0 < v.num → RatQ.Equiv u v → RatQ.Equiv (val u) (val v)
  log_mul : ∀ {u v : RatQ}, 0 < u.num → 0 < v.num →
    RatQ.Equiv (RatQ.add (val u) (val v)) (val (RatQ.mul u v))
  log_inj : ∀ {u v : RatQ}, 0 < u.num → 0 < v.num → RatQ.Equiv (val u) (val v) → RatQ.Equiv u v

private theorem rat_equiv_pos {a b : RatQ} (h : RatQ.Equiv a b) (ha : 0 < a.num) :
    0 < b.num := by
  unfold RatQ.Equiv at h
  have hda : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hdb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have hprod : 0 < a.num * (b.den : Int) := Int.mul_pos ha hdb
  rw [h] at hprod
  if hb : 0 < b.num then
    exact hb
  else
    have hle : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega

/-- Decidable positivity guard for combining `log(u) + log(v) = log(u * v)`. -/
def checkLogSumGuard (u v : RatQ) : Bool :=
  u.isCanonical && v.isCanonical && decide (0 < u.num) && decide (0 < v.num)

/-- Soundness of `checkLogSumGuard`: `u > 0 ∧ v > 0` entails `u * v > 0` and validates the sum law. -/
theorem checkLogSumGuard_sound (L : PosLogModel) (u v : RatQ)
    (h : checkLogSumGuard u v = true) :
    0 < u.num ∧ 0 < v.num ∧ 0 < (RatQ.mul u v).num ∧
    RatQ.Equiv (RatQ.add (L.val u) (L.val v)) (L.val (RatQ.mul u v)) := by
  unfold checkLogSumGuard at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨_, _⟩, hu⟩, hv⟩
  have huv_raw : 0 < u.num * v.num := Int.mul_pos hu hv
  have huv : 0 < (RatQ.mul u v).num :=
    rat_equiv_pos (RatQ.equiv_symm (RatQ.mul_equiv_raw u v)) huv_raw
  exact ⟨hu, hv, huv, L.log_mul hu hv⟩

/-- Bidirectional soundness of logarithmic equality reduction under `u > 0 ∧ v > 0`. -/
theorem log_eq_reduction_iff (L : PosLogModel) {u v : RatQ} (hu : 0 < u.num) (hv : 0 < v.num) :
    RatQ.Equiv (L.val u) (L.val v) ↔ RatQ.Equiv u v :=
  ⟨L.log_inj hu hv, L.log_congr hu hv⟩

/-- Domain-widening counterexample: `(-2) * (-3) = 6 > 0`, yet `log(-2) + log(-3)` is undefined!
    Proves that combining `log(u) + log(v) ↦ log(u * v)` MUST retain `u > 0 ∧ v > 0`. -/
theorem log_product_domain_strictly_wider :
    0 < (RatQ.mul (RatQ.ofInt (-2)) (RatQ.ofInt (-3))).num ∧
    ¬ (0 < (RatQ.ofInt (-2)).num ∧ 0 < (RatQ.ofInt (-3)).num) := by
  constructor
  · decide
  · rintro ⟨h1, _⟩
    simp [RatQ.ofInt] at h1

end RustMath.Cert

#print axioms RustMath.Cert.principalSqrt_eq_iff
#print axioms RustMath.Cert.principalSqrt_unique
#print axioms RustMath.Cert.sqrt_sq_eq_abs
#print axioms RustMath.Cert.checkRadEqStep_sound
#print axioms RustMath.Cert.checkLogSumGuard_sound
#print axioms RustMath.Cert.log_eq_reduction_iff
#print axioms RustMath.Cert.log_product_domain_strictly_wider
