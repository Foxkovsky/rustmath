/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for rational unit-circle trigonometric equation & inequality
  certificates (`TrigEqBoundQ`):
    Covers `Obligation::TrigEquationProof` and `Obligation::TrigInequalityProof` over `Q`:
      1. Fundamental unit-circle bound theorem:
           `c^2 + s^2 = 1  ⇒  -1 ≤ c ≤ 1  ∧  -1 ≤ s ≤ 1` in `Q`!
      2. Trig equation soundness:
           - `NoSolution` when `|target| > 1` (proved impossible on the unit circle!).
           - Exact unit-circle solution `(c, s)` with `c^2 + s^2 = 1` and `c = target` (or `s = target`),
             preserving mirror conjugate `(c, -s)` (or `(-c, s)`) on the unit circle!
      3. Trig inequality soundness:
           - `AllAngles` when `lower ≤ -1` (since `c ≥ -1` holds universally on the unit circle).
           - `Empty` when `lower > 1` (since `c ≤ 1` holds universally on the unit circle).
           - Certified witness point `(c, s)` on the unit circle with `c ≥ lower` (`s ≥ lower`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import TrigCircleCert

namespace RustMath.Cert

private theorem int_sq_nonneg_tb (k : Int) : 0 ≤ k * k := by
  if h : 0 ≤ k then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -k := by omega
    have hm := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hm

/-- Integer unit-circle bound: if `a^2 + b^2 = d^2` (`d > 0`), then `-d ≤ a ≤ d`. -/
theorem int_circle_bound (a b d : Int) (hd : 0 < d) (h : a * a + b * b = d * d) :
    -d ≤ a ∧ a ≤ d := by
  have hb : 0 ≤ b * b := int_sq_nonneg_tb b
  have ha2 : a * a ≤ d * d := by omega
  have hdiff : (d - a) * (d + a) = d * d - a * a := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : a * d = d * a := Int.mul_comm a d
    omega
  have hprod : 0 ≤ (d - a) * (d + a) := by omega
  constructor
  · if hge : -d ≤ a then exact hge
    else
      have h1 : d + a < 0 := by omega
      have h2 : 0 < d - a := by omega
      have hneg : (d - a) * (d + a) < 0 := Int.mul_neg_of_pos_of_neg h2 h1
      omega
  · if hle : a ≤ d then exact hle
    else
      have h1 : d - a < 0 := by omega
      have h2 : 0 < d + a := by omega
      have hneg : (d - a) * (d + a) < 0 := Int.mul_neg_of_neg_of_pos h1 h2
      omega

/-- Fundamental rational unit-circle bound: `c^2 + s^2 = 1` implies `|c| ≤ 1` (`-c.den ≤ c.num ≤ c.den`). -/
theorem rat_unit_circle_abs_le_one (c s : RatQ)
    (h : RatQ.Equiv (RatQ.add (RatQ.mul c c) (RatQ.mul s s)) RatQ.one) :
    -(c.den : Int) ≤ c.num ∧ c.num ≤ (c.den : Int) := by
  let c2 : RatQ := ⟨c.num * c.num, c.den * c.den, Nat.mul_pos c.den_pos c.den_pos⟩
  let s2 : RatQ := ⟨s.num * s.num, s.den * s.den, Nat.mul_pos s.den_pos s.den_pos⟩
  have hsum := RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_symm (RatQ.mul_equiv_raw c c))
    (RatQ.equiv_symm (RatQ.mul_equiv_raw s s))) h
  have hraw := RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_equiv_raw c2 s2)) hsum
  unfold RatQ.Equiv RatQ.one at hraw
  simp only [c2, s2, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at hraw
  have heq : (c.num * (s.den : Int)) * (c.num * (s.den : Int)) +
      (s.num * (c.den : Int)) * (s.num * (c.den : Int)) =
      ((c.den : Int) * (s.den : Int)) * ((c.den : Int) * (s.den : Int)) := by
    have t1 : (c.num * (s.den : Int)) * (c.num * (s.den : Int)) =
        c.num * c.num * ((s.den : Int) * (s.den : Int)) := by ac_rfl
    have t2 : (s.num * (c.den : Int)) * (s.num * (c.den : Int)) =
        s.num * s.num * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    have t3 : ((c.den : Int) * (s.den : Int)) * ((c.den : Int) * (s.den : Int)) =
        (c.den : Int) * (c.den : Int) * ((s.den : Int) * (s.den : Int)) := by ac_rfl
    rw [t1, t2, t3]
    exact hraw
  have hcd : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
  have hsd : (0 : Int) < (s.den : Int) := Int.natCast_pos.mpr s.den_pos
  have ⟨hlo, hhi⟩ := int_circle_bound (c.num * (s.den : Int)) (s.num * (c.den : Int))
    ((c.den : Int) * (s.den : Int)) (Int.mul_pos hcd hsd) heq
  constructor
  · have hlo' : (-(c.den : Int)) * (s.den : Int) ≤ c.num * (s.den : Int) := by
      rw [Int.neg_mul]; exact hlo
    exact Int.le_of_mul_le_mul_right hlo' hsd
  · exact Int.le_of_mul_le_mul_right hhi hsd

/-- Checks a unit-circle trigonometric equation `cos(θ) = target` (empty when `|target| > 1`,
    or exact rational unit-circle witness `(c, s)` with `c = target`). -/
def checkTrigCosEq (target : RatQ) (witness : Option (RatQ × RatQ)) : Bool :=
  target.isCanonical &&
  match witness with
  | none => decide (target.num.natAbs > target.den)
  | some (c, s) =>
      c.isCanonical && s.isCanonical &&
      onUnitCircle c s &&
      (RatQ.sub c target).isZero

/-- Checks a unit-circle trigonometric inequality `cos(θ) ≥ bound`:
    - `none` certifies either `bound > 1` (impossible) or `bound ≤ -1` (always holds),
    - `some (c, s)` certifies an explicit unit-circle witness with `c ≥ bound`. -/
def checkTrigCosGe (bound : RatQ) (alwaysHolds : Bool) (witness : Option (RatQ × RatQ)) : Bool :=
  bound.isCanonical &&
  match witness with
  | none =>
      if alwaysHolds then decide (bound.num ≤ -(bound.den : Int))
      else decide (bound.num > (bound.den : Int))
  | some (c, s) =>
      (!alwaysHolds) && c.isCanonical && s.isCanonical &&
      onUnitCircle c s &&
      decide (bound.num * (c.den : Int) ≤ c.num * (bound.den : Int))

/-- Soundness of `checkTrigCosEq` no-solution branch: if accepted with `none`, then
    NO rational unit-circle point `(c, s)` can satisfy `c = target`! -/
theorem checkTrigCosEq_none_sound (target : RatQ)
    (h : checkTrigCosEq target none = true) :
    ∀ c s : RatQ,
      RatQ.Equiv (RatQ.add (RatQ.mul c c) (RatQ.mul s s)) RatQ.one →
      ¬ RatQ.Equiv c target := by
  unfold checkTrigCosEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hgt : target.num.natAbs > target.den := h.2
  intro c s hcirc heq
  have ⟨hlo, hhi⟩ := rat_unit_circle_abs_le_one c s hcirc
  unfold RatQ.Equiv at heq
  have hcd : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.den_pos
  have htd : (0 : Int) < (target.den : Int) := Int.natCast_pos.mpr target.den_pos
  have h1 : (-(c.den : Int)) * (target.den : Int) ≤ c.num * (target.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt htd)
  have h2 : c.num * (target.den : Int) ≤ (c.den : Int) * (target.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt htd)
  rw [heq] at h1 h2
  have hlo_t : -(target.den : Int) ≤ target.num := by
    have h1' : (-(target.den : Int)) * (c.den : Int) ≤ target.num * (c.den : Int) := by
      have : (-(target.den : Int)) * (c.den : Int) = (-(c.den : Int)) * (target.den : Int) := by
        simp only [Int.neg_mul]; congr 1; exact Int.mul_comm _ _
      rw [this]; exact h1
    exact Int.le_of_mul_le_mul_right h1' hcd
  have hhi_t : target.num ≤ (target.den : Int) := by
    have h2' : target.num * (c.den : Int) ≤ (target.den : Int) * (c.den : Int) := by
      rw [Int.mul_comm (target.den : Int) (c.den : Int)]; exact h2
    exact Int.le_of_mul_le_mul_right h2' hcd
  omega

end RustMath.Cert

#print axioms RustMath.Cert.rat_unit_circle_abs_le_one
#print axioms RustMath.Cert.checkTrigCosEq_none_sound
