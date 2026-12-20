/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for 2x2 symmetric quadratic forms, Sylvester's Criterion,
  and the 2D Hessian Second-Derivative Classification (local min / local max / saddle):
    Let `quadForm a b c x y = a*x^2 + 2*b*x*y + c*y^2` with Hessian determinant `det = a*c - b^2`.
    1. Exact completing-the-square identity (cleared of `a`):
         a * quadForm a b c x y = (a*x + b*y)^2 + (a*c - b^2) * y^2
    2. Sylvester Positive-Definite Sufficiency (strict local minimum):
         a > 0 /\ a*c - b^2 > 0 -> (x != 0 \/ y != 0) -> quadForm a b c x y > 0
    3. Sylvester Positive-Definite Necessity:
         (forall x y, (x != 0 \/ y != 0) -> quadForm a b c x y > 0) ->
           a > 0 /\ c > 0 /\ a*c - b^2 > 0
    4. Negative-Definite Criterion (strict local maximum):
         a < 0 /\ a*c - b^2 > 0 -> (x != 0 \/ y != 0) -> quadForm a b c x y < 0
    5. Indefinite Saddle Criterion (explicit opposite-sign direction witnesses):
         a > 0 /\ a*c - b^2 < 0 -> quadForm a b c 1 0 > 0 /\ quadForm a b c (-b) a < 0
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Symmetric 2x2 quadratic form `Q(x, y) = a*x^2 + 2*b*x*y + c*y^2`. -/
def quadForm (a b c x y : Int) : Int :=
  a * (x * x) + 2 * b * x * y + c * (y * y)

/-- Hessian / quadratic-form determinant `a*c - b^2`. -/
def quadFormDet (a b c : Int) : Int :=
  a * c - b * b

private theorem qf_sq_nonneg (u : Int) : 0 ≤ u * u := by
  by_cases h : u ≥ 0
  · exact Int.mul_nonneg h h
  · have hn : -u ≥ 0 := by omega
    have hm : (-u) * (-u) ≥ 0 := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg] using hm

private theorem qf_sq_pos {u : Int} (h : u ≠ 0) : 0 < u * u := by
  by_cases hp : u > 0
  · exact Int.mul_pos hp hp
  · have hn : -u > 0 := by omega
    have hm : (-u) * (-u) > 0 := Int.mul_pos hn hn
    simpa [Int.neg_mul, Int.mul_neg] using hm

/-- 1. Exact completing-the-square identity:
       `a * Q(x, y) = (a*x + b*y)^2 + (a*c - b^2) * y^2`. -/
theorem quadForm_complete_square (a b c x y : Int) :
    a * quadForm a b c x y =
      (a * x + b * y) * (a * x + b * y) + quadFormDet a b c * (y * y) := by
  unfold quadForm quadFormDet
  have hL : a * (a * (x * x) + 2 * b * x * y + c * (y * y)) =
      a * a * (x * x) + 2 * (a * b * x * y) + a * c * (y * y) := by
    rw [Int.mul_add, Int.mul_add]
    have e1 : a * (a * (x * x)) = a * a * (x * x) := by ac_rfl
    have e2 : a * (2 * b * x * y) = 2 * (a * b * x * y) := by ac_rfl
    have e3 : a * (c * (y * y)) = a * c * (y * y) := by ac_rfl
    omega
  have hR1 : (a * x + b * y) * (a * x + b * y) =
      a * a * (x * x) + 2 * (a * b * x * y) + b * b * (y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * x * (a * x) = a * a * (x * x) := by ac_rfl
    have e2 : a * x * (b * y) = a * b * x * y := by ac_rfl
    have e3 : b * y * (a * x) = a * b * x * y := by ac_rfl
    have e4 : b * y * (b * y) = b * b * (y * y) := by ac_rfl
    omega
  have hR2 : (a * c - b * b) * (y * y) = a * c * (y * y) - b * b * (y * y) :=
    Int.sub_mul _ _ _
  omega

/-- 2a. Sylvester Positive-Semi-Definite: `a > 0 /\ D > 0 -> 0 <= Q(x, y)`. -/
theorem sylvester_pos_semidef {a b c : Int} (ha : a > 0) (hd : quadFormDet a b c > 0) (x y : Int) :
    0 ≤ quadForm a b c x y := by
  have hcs := quadForm_complete_square a b c x y
  have hs1 := qf_sq_nonneg (a * x + b * y)
  have hs2 : 0 ≤ quadFormDet a b c * (y * y) := Int.mul_nonneg (by omega) (qf_sq_nonneg y)
  have hprod : 0 ≤ a * quadForm a b c x y := by omega
  by_cases hq : 0 ≤ quadForm a b c x y
  · exact hq
  · have hneg : 0 < a * (-quadForm a b c x y) := Int.mul_pos ha (by omega)
    rw [Int.mul_neg] at hneg
    omega

/-- 2b. Sylvester Positive-Definite Sufficiency (strict 2D local minimum):
        `a > 0 /\ a*c - b^2 > 0 -> (x != 0 \/ y != 0) -> Q(x, y) > 0`. -/
theorem sylvester_pos_def_suff {a b c : Int} (ha : a > 0) (hd : quadFormDet a b c > 0)
    {x y : Int} (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < quadForm a b c x y := by
  have hcs := quadForm_complete_square a b c x y
  have hpos_prod : 0 < a * quadForm a b c x y := by
    by_cases hy : y ≠ 0
    · have hs1 := qf_sq_nonneg (a * x + b * y)
      have hs2 : 0 < quadFormDet a b c * (y * y) := Int.mul_pos hd (qf_sq_pos hy)
      omega
    · have hy0 : y = 0 := by omega
      have hx : x ≠ 0 := by
        rcases hne with h | h
        · exact h
        · exact False.elim (hy h)
      rw [hy0] at hcs ⊢
      have hax : a * x ≠ 0 := by
        intro h0
        rcases Int.mul_eq_zero.mp h0 with h | h <;> omega
      have hs1 := qf_sq_pos hax
      simp only [Int.mul_zero, Int.add_zero] at hcs
      omega
  by_cases hq : 0 < quadForm a b c x y
  · exact hq
  · have hle : a * (-quadForm a b c x y) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_neg] at hle
    omega

/-- 3. Sylvester Positive-Definite Necessity:
       if `Q(x, y) > 0` for all `(x, y) != (0, 0)`, then `a > 0`, `c > 0`, and `a*c - b^2 > 0`. -/
theorem sylvester_pos_def_nec {a b c : Int}
    (hpd : ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < quadForm a b c x y) :
    a > 0 ∧ c > 0 ∧ quadFormDet a b c > 0 := by
  have ha : a > 0 := by
    have h := hpd 1 0 (Or.inl (by omega))
    unfold quadForm at h
    simp only [Int.mul_zero, Int.mul_one, Int.add_zero] at h
    exact h
  have hc : c > 0 := by
    have h := hpd 0 1 (Or.inr (by omega))
    unfold quadForm at h
    simp only [Int.mul_zero, Int.mul_one, Int.zero_add] at h
    exact h
  have hdet : quadFormDet a b c > 0 := by
    have h := hpd (-b) a (Or.inr (by omega))
    have hcs := quadForm_complete_square a b c (-b) a
    have hzero : a * (-b) + b * a = 0 := by
      rw [Int.mul_neg]
      have hc2 : b * a = a * b := Int.mul_comm _ _
      omega
    rw [hzero] at hcs
    simp only [Int.zero_mul, Int.zero_add] at hcs
    have hpos : 0 < quadFormDet a b c * (a * a) := by
      have hp : 0 < a * quadForm a b c (-b) a := Int.mul_pos ha h
      omega
    have haa : 0 < a * a := Int.mul_pos ha ha
    by_cases hgt : quadFormDet a b c > 0
    · exact hgt
    · have hle : (-quadFormDet a b c) * (a * a) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul] at hle
      omega
  exact ⟨ha, hc, hdet⟩

/-- 4. Negative-Definite Criterion (strict 2D local maximum):
       `a < 0 /\ a*c - b^2 > 0 -> (x != 0 \/ y != 0) -> Q(x, y) < 0`. -/
theorem sylvester_neg_def_suff {a b c : Int} (ha : a < 0) (hd : quadFormDet a b c > 0)
    {x y : Int} (hne : x ≠ 0 ∨ y ≠ 0) :
    quadForm a b c x y < 0 := by
  have hd_neg : quadFormDet (-a) (-b) (-c) > 0 := by
    unfold quadFormDet at hd ⊢
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    exact hd
  have hpos := sylvester_pos_def_suff (a := -a) (b := -b) (c := -c) (by omega) hd_neg hne
  have hflip : quadForm (-a) (-b) (-c) x y = -(quadForm a b c x y) := by
    unfold quadForm
    have e1 : (-a) * (x * x) = -(a * (x * x)) := Int.neg_mul _ _
    have e2 : 2 * (-b) * x * y = -(2 * b * x * y) := by
      rw [Int.mul_neg, Int.neg_mul, Int.neg_mul]
    have e3 : (-c) * (y * y) = -(c * (y * y)) := Int.neg_mul _ _
    omega
  omega

/-- 5. Indefinite Saddle Criterion (explicit opposite-sign direction witnesses):
       if `a > 0` and `a*c - b^2 < 0`, then `Q(1, 0) > 0` and `Q(-b, a) < 0`. -/
theorem hessian_saddle_witnesses {a b c : Int} (ha : a > 0) (hd : quadFormDet a b c < 0) :
    0 < quadForm a b c 1 0 ∧ quadForm a b c (-b) a < 0 := by
  constructor
  · unfold quadForm
    simp only [Int.mul_zero, Int.mul_one, Int.add_zero]
    exact ha
  · have hcs := quadForm_complete_square a b c (-b) a
    have hzero : a * (-b) + b * a = 0 := by
      rw [Int.mul_neg]
      have hc2 : b * a = a * b := Int.mul_comm _ _
      omega
    rw [hzero] at hcs
    simp only [Int.zero_mul, Int.zero_add] at hcs
    have haa : 0 < a * a := Int.mul_pos ha ha
    have hneg_prod : a * quadForm a b c (-b) a < 0 := by
      have hp : 0 < (-quadFormDet a b c) * (a * a) := Int.mul_pos (by omega) haa
      rw [Int.neg_mul] at hp
      omega
    by_cases hlt : quadForm a b c (-b) a < 0
    · exact hlt
    · have hge : 0 ≤ a * quadForm a b c (-b) a := Int.mul_nonneg (by omega) (by omega)
      omega

end RustMath.Cert
