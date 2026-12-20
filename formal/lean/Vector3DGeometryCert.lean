/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for 3D Analytic Geometry — Scalar Triple Product,
  3x3 Parallelepiped Volume Determinant, BAC-CAB Vector Triple Product, Jacobi Identity,
  and Coplanarity over Z^3 (lifts to Q^3 by clearing denominators):
    1. Scalar triple product equals 3x3 determinant:
         triple u v w = u . (v x w) = det3 [u; v; w]
    2. Cyclic invariance & swap antisymmetry of signed parallelepiped volume:
         triple u v w = triple v w u = triple w u v
         triple u w v = -(triple u v w)
    3. BAC-CAB vector triple product identity:
         u x (v x w) = (u . w) * v - (u . v) * w
    4. Jacobi identity for 3D cross product:
         u x (v x w) + v x (w x u) + w x (u x v) = 0
    5. Coplanarity criterion (zero volume for linear combinations):
         u = a * v + b * w -> triple u v w = 0
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import VectorCauchyCert
import Matrix3x3DetCert

namespace RustMath.Cert

namespace Vec3Z

/-- Vector addition `u + v`. -/
def add (u v : Vec3Z) : Vec3Z := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Vector subtraction `u - v`. -/
def sub (u v : Vec3Z) : Vec3Z := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Scalar multiplication `c * u`. -/
def scale (c : Int) (u : Vec3Z) : Vec3Z := ⟨c * u.x, c * u.y, c * u.z⟩

/-- Scalar triple product `u . (v x w)` (signed volume of parallelepiped). -/
def triple (u v w : Vec3Z) : Int := dot u (cross v w)

/-- 3x3 matrix formed with `u, v, w` as rows. -/
def rowsMat (u v w : Vec3Z) : Mat3Z :=
  ⟨u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z⟩

/-- 1. Scalar triple product equals the 3x3 determinant of rows `[u; v; w]`. -/
theorem triple_eq_det3 (u v w : Vec3Z) :
    triple u v w = (rowsMat u v w).det := by
  unfold triple dot cross rowsMat Mat3Z.det
  dsimp only
  have e : u.y * (v.z * w.x - v.x * w.z) = -(u.y * (v.x * w.z - v.z * w.x)) := by
    rw [Int.mul_sub, Int.mul_sub]; omega
  omega

/-- 2a. Cyclic invariance of the scalar triple product: `u . (v x w) = v . (w x u)`. -/
theorem triple_cyclic (u v w : Vec3Z) :
    triple u v w = triple v w u := by
  rw [triple_eq_det3, triple_eq_det3, Mat3Z.det_eq_sarrus, Mat3Z.det_eq_sarrus]
  unfold rowsMat Mat3Z.sarrus
  dsimp only
  have e1 : u.x * v.y * w.z = v.y * w.z * u.x := by ac_rfl
  have e2 : u.y * v.z * w.x = v.z * w.x * u.y := by ac_rfl
  have e3 : u.z * v.x * w.y = v.x * w.y * u.z := by ac_rfl
  have e4 : u.z * v.y * w.x = v.y * w.x * u.z := by ac_rfl
  have e5 : u.x * v.z * w.y = v.z * w.y * u.x := by ac_rfl
  have e6 : u.y * v.x * w.z = v.x * w.z * u.y := by ac_rfl
  omega

/-- 2b. Antisymmetry under swapping the last two vectors: `u . (w x v) = -(u . (v x w))`. -/
theorem triple_swap_last (u v w : Vec3Z) :
    triple u w v = -(triple u v w) := by
  rw [triple_eq_det3, triple_eq_det3, Mat3Z.det_eq_sarrus, Mat3Z.det_eq_sarrus]
  unfold rowsMat Mat3Z.sarrus
  dsimp only
  have e1 : u.x * w.y * v.z = u.x * v.z * w.y := by ac_rfl
  have e2 : u.y * w.z * v.x = u.y * v.x * w.z := by ac_rfl
  have e3 : u.z * w.x * v.y = u.z * v.y * w.x := by ac_rfl
  have e4 : u.z * w.y * v.x = u.z * v.x * w.y := by ac_rfl
  have e5 : u.x * w.z * v.y = u.x * v.y * w.z := by ac_rfl
  have e6 : u.y * w.x * v.z = u.y * v.z * w.x := by ac_rfl
  omega

/-- 3. BAC-CAB vector triple product identity:
       `u x (v x w) = (u . w) * v - (u . v) * w`. -/
theorem bac_cab (u v w : Vec3Z) :
    cross u (cross v w) = sub (scale (dot u w) v) (scale (dot u v) w) := by
  unfold cross sub scale dot
  dsimp only
  congr 1
  · simp only [Int.mul_sub, Int.add_mul]
    have e1 : u.y * (v.x * w.y) = u.y * w.y * v.x := by ac_rfl
    have e2 : u.y * (v.y * w.x) = u.y * v.y * w.x := by ac_rfl
    have e3 : u.z * (v.z * w.x) = u.z * v.z * w.x := by ac_rfl
    have e4 : u.z * (v.x * w.z) = u.z * w.z * v.x := by ac_rfl
    have c1 : u.x * w.x * v.x = u.x * v.x * w.x := by ac_rfl
    omega
  · simp only [Int.mul_sub, Int.add_mul]
    have e1 : u.z * (v.y * w.z) = u.z * w.z * v.y := by ac_rfl
    have e2 : u.z * (v.z * w.y) = u.z * v.z * w.y := by ac_rfl
    have e3 : u.x * (v.x * w.y) = u.x * v.x * w.y := by ac_rfl
    have e4 : u.x * (v.y * w.x) = u.x * w.x * v.y := by ac_rfl
    have c1 : u.y * w.y * v.y = u.y * v.y * w.y := by ac_rfl
    omega
  · simp only [Int.mul_sub, Int.add_mul]
    have e1 : u.x * (v.z * w.x) = u.x * w.x * v.z := by ac_rfl
    have e2 : u.x * (v.x * w.z) = u.x * v.x * w.z := by ac_rfl
    have e3 : u.y * (v.y * w.z) = u.y * v.y * w.z := by ac_rfl
    have e4 : u.y * (v.z * w.y) = u.y * w.y * v.z := by ac_rfl
    have c1 : u.z * w.z * v.z = u.z * v.z * w.z := by ac_rfl
    omega

/-- 4. Jacobi identity for the 3D cross product (Lie algebra `so(3)`):
       `u x (v x w) + v x (w x u) + w x (u x v) = (0, 0, 0)`. -/
theorem jacobi_cross (u v w : Vec3Z) :
    add (add (cross u (cross v w)) (cross v (cross w u))) (cross w (cross u v)) = zero := by
  rw [bac_cab u v w, bac_cab v w u, bac_cab w u v]
  have d_uv : dot v u = dot u v := by
    unfold dot; have e1 := Int.mul_comm v.x u.x; have e2 := Int.mul_comm v.y u.y
    have e3 := Int.mul_comm v.z u.z; omega
  have d_uw : dot w u = dot u w := by
    unfold dot; have e1 := Int.mul_comm w.x u.x; have e2 := Int.mul_comm w.y u.y
    have e3 := Int.mul_comm w.z u.z; omega
  have d_vw : dot w v = dot v w := by
    unfold dot; have e1 := Int.mul_comm w.x v.x; have e2 := Int.mul_comm w.y v.y
    have e3 := Int.mul_comm w.z v.z; omega
  rw [d_uv, d_uw, d_vw]
  unfold add sub scale zero
  dsimp only
  congr 1 <;> omega

/-- 5. Coplanarity criterion: any linear combination `u = a*v + b*w` has zero scalar triple product. -/
theorem triple_coplanar (a b : Int) (v w : Vec3Z) :
    triple (add (scale a v) (scale b w)) v w = 0 := by
  unfold triple dot add scale
  dsimp only
  have hv : dot v (cross v w) = 0 := dot_cross_left v w
  have hw : dot w (cross v w) = 0 := dot_cross_right v w
  unfold dot at hv hw
  have hL : (a * v.x + b * w.x) * (cross v w).x +
      (a * v.y + b * w.y) * (cross v w).y +
      (a * v.z + b * w.z) * (cross v w).z =
      a * (v.x * (cross v w).x + v.y * (cross v w).y + v.z * (cross v w).z) +
      b * (w.x * (cross v w).x + w.y * (cross v w).y + w.z * (cross v w).z) := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : a * v.x * (cross v w).x = a * (v.x * (cross v w).x) := by ac_rfl
    have e2 : a * v.y * (cross v w).y = a * (v.y * (cross v w).y) := by ac_rfl
    have e3 : a * v.z * (cross v w).z = a * (v.z * (cross v w).z) := by ac_rfl
    have e4 : b * w.x * (cross v w).x = b * (w.x * (cross v w).x) := by ac_rfl
    have e5 : b * w.y * (cross v w).y = b * (w.y * (cross v w).y) := by ac_rfl
    have e6 : b * w.z * (cross v w).z = b * (w.z * (cross v w).z) := by ac_rfl
    omega
  rw [hL, hv, hw]
  simp

end Vec3Z

end RustMath.Cert
