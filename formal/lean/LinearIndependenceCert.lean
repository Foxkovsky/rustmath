/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for 2D linear independence, spanning, and basis uniqueness:
    1. Nonzero determinant implies linear independence:
         det2(v1, v2) != 0 -> c1*v1 + c2*v2 = 0 -> c1 = 0 /\ c2 = 0
    2. Zero determinant implies constructive linear dependence (for any non-trivial pair):
         det2(v1, v2) = 0 -> (v1 != 0 \/ v2 != 0) ->
           exists c1 c2, (c1 != 0 \/ c2 != 0) /\ c1*v1 + c2*v2 = 0
    3. Uniqueness of coordinates in any non-collinear basis:
         det2(v1, v2) != 0 -> c1*v1 + c2*v2 = d1*v1 + d2*v2 -> c1 = d1 /\ c2 = d2
    4. Exact Cramer spanning identity (clearing det2 denominator):
         det2(v1, v2) * w = det2(w, v2) * v1 + det2(v1, w) * v2
    5. Orthogonality implies linear independence (Gram-Schmidt / QR basis soundness):
         dot(v1, v2) = 0 -> normSq(v1) > 0 -> normSq(v2) > 0 -> det2(v1, v2) != 0
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import VectorCauchyCert

namespace RustMath.Cert

namespace Vec2Z

/-- Zero 2D vector `(0, 0)`. -/
def zero : Vec2Z := ⟨0, 0⟩

/-- Vector addition `u + v`. -/
def add (u v : Vec2Z) : Vec2Z := ⟨u.x + v.x, u.y + v.y⟩

/-- Linear combination `c1 * v1 + c2 * v2`. -/
def linComb (c1 c2 : Int) (v1 v2 : Vec2Z) : Vec2Z :=
  add (scale c1 v1) (scale c2 v2)

private theorem int_mul_eq_zero_left {a b : Int} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  rcases Int.mul_eq_zero.mp hab with h | h
  · exact False.elim (ha h)
  · exact h

/-- Helper: `det2(v1, v2) * c1 = det2(c1*v1 + c2*v2, v2)`. -/
theorem det_elim_c1 (c1 c2 : Int) (v1 v2 : Vec2Z) :
    det2 v1 v2 * c1 = det2 (linComb c1 c2 v1 v2) v2 := by
  unfold det2 linComb add scale
  dsimp only
  have hL : (v1.x * v2.y - v1.y * v2.x) * c1 =
      c1 * v1.x * v2.y - c1 * v1.y * v2.x := by
    rw [Int.sub_mul]
    congr 1 <;> ac_rfl
  have hR : (c1 * v1.x + c2 * v2.x) * v2.y - (c1 * v1.y + c2 * v2.y) * v2.x =
      c1 * v1.x * v2.y - c1 * v1.y * v2.x := by
    rw [Int.add_mul, Int.add_mul]
    have hcancel : c2 * v2.x * v2.y = c2 * v2.y * v2.x := by ac_rfl
    omega
  rw [hL, hR]

/-- Helper: `det2(v1, v2) * c2 = det2(v1, c1*v1 + c2*v2)`. -/
theorem det_elim_c2 (c1 c2 : Int) (v1 v2 : Vec2Z) :
    det2 v1 v2 * c2 = det2 v1 (linComb c1 c2 v1 v2) := by
  unfold det2 linComb add scale
  dsimp only
  have hL : (v1.x * v2.y - v1.y * v2.x) * c2 =
      v1.x * (c2 * v2.y) - v1.y * (c2 * v2.x) := by
    rw [Int.sub_mul]
    congr 1 <;> ac_rfl
  have hR : v1.x * (c1 * v1.y + c2 * v2.y) - v1.y * (c1 * v1.x + c2 * v2.x) =
      v1.x * (c2 * v2.y) - v1.y * (c2 * v2.x) := by
    rw [Int.mul_add, Int.mul_add]
    have hcancel : v1.x * (c1 * v1.y) = v1.y * (c1 * v1.x) := by ac_rfl
    omega
  rw [hL, hR]

/-- 1. Nonzero determinant implies 2D linear independence. -/
theorem lin_indep_of_det_ne_zero {v1 v2 : Vec2Z} (hdet : det2 v1 v2 ≠ 0)
    {c1 c2 : Int} (hcomb : linComb c1 c2 v1 v2 = zero) :
    c1 = 0 ∧ c2 = 0 := by
  have hc1 : det2 v1 v2 * c1 = 0 := by
    rw [det_elim_c1 c1 c2 v1 v2, hcomb]
    unfold det2 zero
    simp
  have hc2 : det2 v1 v2 * c2 = 0 := by
    rw [det_elim_c2 c1 c2 v1 v2, hcomb]
    unfold det2 zero
    simp
  exact ⟨int_mul_eq_zero_left hdet hc1, int_mul_eq_zero_left hdet hc2⟩

/-- 2. Zero determinant implies constructive linear dependence for any pair with a nonzero vector. -/
theorem lin_dep_of_det_eq_zero {v1 v2 : Vec2Z} (hdet : det2 v1 v2 = 0)
    (hnontriv : v1 ≠ zero ∨ v2 ≠ zero) :
    ∃ c1 c2 : Int, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ linComb c1 c2 v1 v2 = zero := by
  cases v1 with | mk v1x v1y =>
  cases v2 with | mk v2x v2y =>
  unfold det2 at hdet
  dsimp only at hdet
  by_cases hv1x : v1x ≠ 0
  · refine ⟨v2x, -v1x, Or.inr (by omega), ?_⟩
    unfold linComb add scale zero
    dsimp only
    congr 1
    · have h1 : v2x * v1x = v1x * v2x := Int.mul_comm _ _
      rw [Int.neg_mul]; omega
    · have h2 : v2x * v1y = v1y * v2x := Int.mul_comm _ _
      rw [Int.neg_mul]; omega
  · by_cases hv1y : v1y ≠ 0
    · refine ⟨v2y, -v1y, Or.inr (by omega), ?_⟩
      unfold linComb add scale zero
      dsimp only
      congr 1
      · have h1 : v2y * v1x = v1x * v2y := Int.mul_comm _ _
        rw [Int.neg_mul]; omega
      · have h2 : v2y * v1y = v1y * v2y := Int.mul_comm _ _
        rw [Int.neg_mul]; omega
    · have hv1z : (⟨v1x, v1y⟩ : Vec2Z) = zero := by
        unfold zero; congr 1 <;> omega
      refine ⟨1, 0, Or.inl (by omega), ?_⟩
      rw [hv1z]
      unfold linComb add scale zero
      simp

/-- 3. Coordinates in any linearly independent 2D basis are unique. -/
theorem basis_coords_unique {v1 v2 : Vec2Z} (hdet : det2 v1 v2 ≠ 0)
    {c1 c2 d1 d2 : Int} (heq : linComb c1 c2 v1 v2 = linComb d1 d2 v1 v2) :
    c1 = d1 ∧ c2 = d2 := by
  have hsub : linComb (c1 - d1) (c2 - d2) v1 v2 = zero := by
    have hx : (linComb c1 c2 v1 v2).x = (linComb d1 d2 v1 v2).x := congrArg Vec2Z.x heq
    have hy : (linComb c1 c2 v1 v2).y = (linComb d1 d2 v1 v2).y := congrArg Vec2Z.y heq
    unfold linComb add scale zero at *
    dsimp only at *
    congr 1 <;> simp only [Int.sub_mul] <;> omega
  have ⟨h1, h2⟩ := lin_indep_of_det_ne_zero hdet hsub
  exact ⟨by omega, by omega⟩

/-- 4. Exact Cramer spanning identity: every 2D vector `w` lies in the span of any non-collinear pair. -/
theorem cramer_span_2d (v1 v2 w : Vec2Z) :
    scale (det2 v1 v2) w = linComb (det2 w v2) (det2 v1 w) v1 v2 := by
  unfold linComb add scale det2
  dsimp only
  congr 1
  · have hL : (v1.x * v2.y - v1.y * v2.x) * w.x =
        v1.x * v2.y * w.x - v1.y * v2.x * w.x := by rw [Int.sub_mul]
    have hR : (w.x * v2.y - w.y * v2.x) * v1.x + (v1.x * w.y - v1.y * w.x) * v2.x =
        w.x * v2.y * v1.x - w.y * v2.x * v1.x + (v1.x * w.y * v2.x - v1.y * w.x * v2.x) := by
      rw [Int.sub_mul, Int.sub_mul]
    have hc1 : v1.x * v2.y * w.x = w.x * v2.y * v1.x := by ac_rfl
    have hc2 : v1.y * v2.x * w.x = v1.y * w.x * v2.x := by ac_rfl
    have hc3 : w.y * v2.x * v1.x = v1.x * w.y * v2.x := by ac_rfl
    omega
  · have hL : (v1.x * v2.y - v1.y * v2.x) * w.y =
        v1.x * v2.y * w.y - v1.y * v2.x * w.y := by rw [Int.sub_mul]
    have hR : (w.x * v2.y - w.y * v2.x) * v1.y + (v1.x * w.y - v1.y * w.x) * v2.y =
        w.x * v2.y * v1.y - w.y * v2.x * v1.y + (v1.x * w.y * v2.y - v1.y * w.x * v2.y) := by
      rw [Int.sub_mul, Int.sub_mul]
    have hc1 : v1.x * v2.y * w.y = v1.x * w.y * v2.y := by ac_rfl
    have hc2 : v1.y * v2.x * w.y = w.y * v2.x * v1.y := by ac_rfl
    have hc3 : w.x * v2.y * v1.y = v1.y * w.x * v2.y := by ac_rfl
    omega

/-- 5. Nonzero orthogonal 2D vectors have nonzero determinant and hence form a basis. -/
theorem orthogonal_nonzero_det_ne_zero {v1 v2 : Vec2Z}
    (horth : dot v1 v2 = 0) (h1 : normSq v1 > 0) (h2 : normSq v2 > 0) :
    det2 v1 v2 ≠ 0 := by
  intro hdet
  have hlag := lagrange_2d v1 v2
  rw [horth, hdet] at hlag
  have hpos : normSq v1 * normSq v2 > 0 := Int.mul_pos h1 h2
  omega

end Vec2Z

end RustMath.Cert
