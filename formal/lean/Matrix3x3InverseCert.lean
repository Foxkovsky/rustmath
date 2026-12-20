/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive 3x3 Adjugate Matrix Identity (`A * adj(A) = det(A) * I_3`,
  `adj(A) * A = det(A) * I_3`) and 3x3 Cramer's Rule over Int:
    1. Exact 3x3 matrix multiplication `Mat3Z.mul`, scalar scaling, and cofactor adjugate `Mat3Z.adj`
    2. Left & right Laplace adjugate identities for EVERY 3x3 integer matrix `A`:
         `A * adj(A) = det(A) * I_3`  and  `adj(A) * A = det(A) * I_3`
    3. Exact 3x3 Cramer's Rule (`cramer3_sound`):
         if `A * x = b`, then `det(A) * x_i = det(A_i)` for `i = 1, 2, 3`
    4. Exact uniqueness of 3x3 linear solutions whenever `det(A) ≠ 0`
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import Matrix3x3DetCert
import VectorCauchyCert

namespace RustMath.Cert

/-- 3x3 matrix multiplication. -/
def Mat3Z.mul (m n : Mat3Z) : Mat3Z :=
  ⟨m.a11 * n.a11 + m.a12 * n.a21 + m.a13 * n.a31,
   m.a11 * n.a12 + m.a12 * n.a22 + m.a13 * n.a32,
   m.a11 * n.a13 + m.a12 * n.a23 + m.a13 * n.a33,
   m.a21 * n.a11 + m.a22 * n.a21 + m.a23 * n.a31,
   m.a21 * n.a12 + m.a22 * n.a22 + m.a23 * n.a32,
   m.a21 * n.a13 + m.a22 * n.a23 + m.a23 * n.a33,
   m.a31 * n.a11 + m.a32 * n.a21 + m.a33 * n.a31,
   m.a31 * n.a12 + m.a32 * n.a22 + m.a33 * n.a32,
   m.a31 * n.a13 + m.a32 * n.a23 + m.a33 * n.a33⟩

/-- Scalar multiple of the 3x3 identity matrix `k * I_3`. -/
def Mat3Z.diag (k : Int) : Mat3Z :=
  ⟨k, 0, 0, 0, k, 0, 0, 0, k⟩

/-- Matrix-vector product `A * v` on `Vec3Z`. -/
def Mat3Z.applyVec (m : Mat3Z) (v : Vec3Z) : Vec3Z :=
  ⟨m.a11 * v.x + m.a12 * v.y + m.a13 * v.z,
   m.a21 * v.x + m.a22 * v.y + m.a23 * v.z,
   m.a31 * v.x + m.a32 * v.y + m.a33 * v.z⟩

/-- Classical 3x3 adjugate (transpose of the cofactor matrix). -/
def Mat3Z.adj (m : Mat3Z) : Mat3Z :=
  ⟨ m.a22 * m.a33 - m.a23 * m.a32, -(m.a12 * m.a33 - m.a13 * m.a32),  m.a12 * m.a23 - m.a13 * m.a22,
   -(m.a21 * m.a33 - m.a23 * m.a31),  m.a11 * m.a33 - m.a13 * m.a31, -(m.a11 * m.a23 - m.a13 * m.a21),
    m.a21 * m.a32 - m.a22 * m.a31, -(m.a11 * m.a32 - m.a12 * m.a31),  m.a11 * m.a22 - m.a12 * m.a21⟩

/-- Replace column 1, 2, or 3 of `m` with `b` (for Cramer's rule). -/
def Mat3Z.repCol1 (m : Mat3Z) (b : Vec3Z) : Mat3Z :=
  ⟨b.x, m.a12, m.a13, b.y, m.a22, m.a23, b.z, m.a32, m.a33⟩

def Mat3Z.repCol2 (m : Mat3Z) (b : Vec3Z) : Mat3Z :=
  ⟨m.a11, b.x, m.a13, m.a21, b.y, m.a23, m.a31, b.z, m.a33⟩

def Mat3Z.repCol3 (m : Mat3Z) (b : Vec3Z) : Mat3Z :=
  ⟨m.a11, m.a12, b.x, m.a21, m.a22, b.y, m.a31, m.a32, b.z⟩

private theorem tri_zero (p q r s t u : Int) :
    p * (q * r - s * t) - q * (p * r - s * u) + s * (p * t - q * u) = 0 := by
  simp only [Int.mul_sub]
  have e1 : p * (q * r) = q * (p * r) := by
    rw [← Int.mul_assoc, Int.mul_comm p q, Int.mul_assoc]
  have e2 : p * (s * t) = s * (p * t) := by
    rw [← Int.mul_assoc, Int.mul_comm p s, Int.mul_assoc]
  have e3 : q * (s * u) = s * (q * u) := by
    rw [← Int.mul_assoc, Int.mul_comm q s, Int.mul_assoc]
  rw [e1, e2, e3]
  omega

private theorem det_eq_col1 (m : Mat3Z) :
    m.a11 * (m.a22 * m.a33 - m.a23 * m.a32) -
      m.a21 * (m.a12 * m.a33 - m.a13 * m.a32) +
      m.a31 * (m.a12 * m.a23 - m.a13 * m.a22) = m.det := by
  have h := Mat3Z.det_transpose m
  simp only [Mat3Z.transpose, Mat3Z.det] at h ⊢
  rw [Int.mul_comm m.a32 m.a23, Int.mul_comm m.a32 m.a13, Int.mul_comm m.a22 m.a13] at h
  omega

private theorem det_eq_row2 (m : Mat3Z) :
    -(m.a21 * (m.a12 * m.a33 - m.a13 * m.a32)) +
      m.a22 * (m.a11 * m.a33 - m.a13 * m.a31) -
      m.a23 * (m.a11 * m.a32 - m.a12 * m.a31) = m.det := by
  have h := Mat3Z.det_rowSwap12 m
  simp only [Mat3Z.rowSwap12, Mat3Z.det] at h ⊢
  omega

private theorem det_eq_row3 (m : Mat3Z) :
    m.a31 * (m.a12 * m.a23 - m.a13 * m.a22) -
      m.a32 * (m.a11 * m.a23 - m.a13 * m.a21) +
      m.a33 * (m.a11 * m.a22 - m.a12 * m.a21) = m.det := by
  have h := Mat3Z.det_eq_sarrus m
  unfold Mat3Z.sarrus at h
  simp only [Int.mul_sub]
  have e1 : m.a31 * (m.a12 * m.a23) = m.a12 * m.a23 * m.a31 := by
    rw [Int.mul_comm, Int.mul_assoc]
  have e2 : m.a31 * (m.a13 * m.a22) = m.a13 * m.a22 * m.a31 := by
    rw [Int.mul_comm, Int.mul_assoc]
  have e3 : m.a32 * (m.a11 * m.a23) = m.a11 * m.a23 * m.a32 := by
    rw [Int.mul_comm, Int.mul_assoc]
  have e4 : m.a32 * (m.a13 * m.a21) = m.a13 * m.a21 * m.a32 := by
    rw [Int.mul_comm, Int.mul_assoc]
  have e5 : m.a33 * (m.a11 * m.a22) = m.a11 * m.a22 * m.a33 := by
    rw [Int.mul_comm, Int.mul_assoc]
  have e6 : m.a33 * (m.a12 * m.a21) = m.a12 * m.a21 * m.a33 := by
    rw [Int.mul_comm, Int.mul_assoc]
  rw [e1, e2, e3, e4, e5, e6, h]
  omega

/-- 1. Right adjugate identity: `A * adj(A) = det(A) * I_3` for EVERY 3x3 integer matrix `A`. -/
theorem Mat3Z.mul_adj (m : Mat3Z) :
    Mat3Z.mul m (Mat3Z.adj m) = Mat3Z.diag m.det := by
  have hd2 := det_eq_row2 m
  have hd3 := det_eq_row3 m
  simp only [Mat3Z.mul, Mat3Z.adj, Mat3Z.diag, Mat3Z.det] at hd2 hd3 ⊢
  have z12 := tri_zero m.a11 m.a12 m.a33 m.a13 m.a32 m.a31
  have z13 := tri_zero m.a11 m.a12 m.a23 m.a13 m.a22 m.a21
  have z21 := tri_zero m.a21 m.a22 m.a33 m.a23 m.a32 m.a31
  have z23 := tri_zero m.a21 m.a22 m.a13 m.a23 m.a12 m.a11
  have z31 := tri_zero m.a31 m.a32 m.a23 m.a33 m.a22 m.a21
  have z32 := tri_zero m.a31 m.a32 m.a13 m.a33 m.a12 m.a11
  simp only [Int.mul_neg, Int.mul_sub] at z12 z13 z21 z23 z31 z32 hd2 hd3 ⊢
  congr 1 <;> first | omega | (
    have s1 : m.a12 * m.a23 = m.a23 * m.a12 := Int.mul_comm _ _
    have s2 : m.a13 * m.a22 = m.a22 * m.a13 := Int.mul_comm _ _
    have s3 : m.a11 * m.a23 = m.a23 * m.a11 := Int.mul_comm _ _
    have s4 : m.a13 * m.a21 = m.a21 * m.a13 := Int.mul_comm _ _
    have s5 : m.a11 * m.a22 = m.a22 * m.a11 := Int.mul_comm _ _
    have s6 : m.a12 * m.a21 = m.a21 * m.a12 := Int.mul_comm _ _
    have s7 : m.a12 * m.a33 = m.a33 * m.a12 := Int.mul_comm _ _
    have s8 : m.a13 * m.a32 = m.a32 * m.a13 := Int.mul_comm _ _
    have s9 : m.a11 * m.a33 = m.a33 * m.a11 := Int.mul_comm _ _
    have s10 : m.a13 * m.a31 = m.a31 * m.a13 := Int.mul_comm _ _
    have s11 : m.a11 * m.a32 = m.a32 * m.a11 := Int.mul_comm _ _
    have s12 : m.a12 * m.a31 = m.a31 * m.a12 := Int.mul_comm _ _
    have s13 : m.a22 * m.a33 = m.a33 * m.a22 := Int.mul_comm _ _
    have s14 : m.a23 * m.a32 = m.a32 * m.a23 := Int.mul_comm _ _
    have s15 : m.a21 * m.a33 = m.a33 * m.a21 := Int.mul_comm _ _
    have s16 : m.a23 * m.a31 = m.a31 * m.a23 := Int.mul_comm _ _
    have s17 : m.a21 * m.a32 = m.a32 * m.a21 := Int.mul_comm _ _
    have s18 : m.a22 * m.a31 = m.a31 * m.a22 := Int.mul_comm _ _
    simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
      s13, s14, s15, s16, s17, s18] at z12 z13 z21 z23 z31 z32 ⊢
    omega)

private theorem Mat3Z.adj_transpose (m : Mat3Z) :
    Mat3Z.adj (Mat3Z.transpose m) = Mat3Z.transpose (Mat3Z.adj m) := by
  unfold Mat3Z.adj Mat3Z.transpose
  dsimp only
  congr 1 <;> (
    simp only [Int.mul_comm]
    try omega)

private theorem Mat3Z.transpose_mul (m n : Mat3Z) :
    Mat3Z.transpose (Mat3Z.mul m n) = Mat3Z.mul (Mat3Z.transpose n) (Mat3Z.transpose m) := by
  have hcomm : ∀ a b c d e f : Int, a * d + b * e + c * f = d * a + e * b + f * c := by
    intro a b c d e f
    rw [Int.mul_comm a d, Int.mul_comm b e, Int.mul_comm c f]
  simp only [Mat3Z.transpose, Mat3Z.mul]
  congr 1 <;> exact hcomm _ _ _ _ _ _

/-- 2. Left adjugate identity: `adj(A) * A = det(A) * I_3` for EVERY 3x3 integer matrix `A`
       (proved cleanly by transposing `mul_adj (transpose A)`). -/
theorem Mat3Z.adj_mul (m : Mat3Z) :
    Mat3Z.mul (Mat3Z.adj m) m = Mat3Z.diag m.det := by
  have h := Mat3Z.mul_adj (Mat3Z.transpose m)
  rw [Mat3Z.det_transpose, Mat3Z.adj_transpose] at h
  have ht := congrArg Mat3Z.transpose h
  rw [Mat3Z.transpose_mul] at ht
  have hinv : ∀ k : Mat3Z, Mat3Z.transpose (Mat3Z.transpose k) = k := by
    intro k; cases k; rfl
  rw [hinv, hinv] at ht
  exact ht

private theorem Mat3Z.applyVec_mul (m n : Mat3Z) (v : Vec3Z) :
    Mat3Z.applyVec m (Mat3Z.applyVec n v) = Mat3Z.applyVec (Mat3Z.mul m n) v := by
  cases m; cases n; cases v
  unfold Mat3Z.applyVec Mat3Z.mul
  dsimp only
  congr 1 <;> (simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)

/-- 3. Exact 3x3 Cramer's Rule: if `A * x = b`, then
       `det(A) * x.x = det(A_1)`, `det(A) * x.y = det(A_2)`, `det(A) * x.z = det(A_3)`. -/
theorem cramer3_sound {A : Mat3Z} {x b : Vec3Z} (h : Mat3Z.applyVec A x = b) :
    A.det * x.x = (Mat3Z.repCol1 A b).det ∧
    A.det * x.y = (Mat3Z.repCol2 A b).det ∧
    A.det * x.z = (Mat3Z.repCol3 A b).det := by
  have happ : Mat3Z.applyVec (Mat3Z.adj A) b = ⟨A.det * x.x, A.det * x.y, A.det * x.z⟩ := by
    rw [← h, Mat3Z.applyVec_mul, Mat3Z.adj_mul]
    unfold Mat3Z.applyVec Mat3Z.diag
    dsimp only
    simp only [Int.zero_mul, Int.add_zero, Int.zero_add]
  have h1 : (Mat3Z.applyVec (Mat3Z.adj A) b).x = (Mat3Z.repCol1 A b).det := by
    have hc := det_eq_col1 (Mat3Z.repCol1 A b)
    simp only [Mat3Z.applyVec, Mat3Z.adj, Mat3Z.repCol1] at hc ⊢
    simp only [Int.neg_mul] at hc ⊢
    rw [Int.mul_comm b.x, Int.mul_comm b.y, Int.mul_comm b.z] at hc
    omega
  have h2 : (Mat3Z.applyVec (Mat3Z.adj A) b).y = (Mat3Z.repCol2 A b).det := by
    have hc := det_eq_row2 (Mat3Z.transpose (Mat3Z.repCol2 A b))
    rw [Mat3Z.det_transpose] at hc
    simp only [Mat3Z.applyVec, Mat3Z.adj, Mat3Z.repCol2, Mat3Z.transpose] at hc ⊢
    simp only [Int.neg_mul] at hc ⊢
    have s1 : A.a21 * A.a33 = A.a33 * A.a21 := Int.mul_comm _ _
    have s2 : A.a23 * A.a31 = A.a31 * A.a23 := Int.mul_comm _ _
    have s3 : A.a11 * A.a33 = A.a33 * A.a11 := Int.mul_comm _ _
    have s4 : A.a13 * A.a31 = A.a31 * A.a13 := Int.mul_comm _ _
    have s5 : A.a11 * A.a23 = A.a23 * A.a11 := Int.mul_comm _ _
    have s6 : A.a13 * A.a21 = A.a21 * A.a13 := Int.mul_comm _ _
    rw [Int.mul_comm b.x, Int.mul_comm b.y, Int.mul_comm b.z] at hc
    simp only [s1, s2, s3, s4, s5, s6] at hc ⊢
    omega
  have h3 : (Mat3Z.applyVec (Mat3Z.adj A) b).z = (Mat3Z.repCol3 A b).det := by
    have hc := det_eq_row3 (Mat3Z.transpose (Mat3Z.repCol3 A b))
    rw [Mat3Z.det_transpose] at hc
    simp only [Mat3Z.applyVec, Mat3Z.adj, Mat3Z.repCol3, Mat3Z.transpose] at hc ⊢
    simp only [Int.neg_mul] at hc ⊢
    have s1 : A.a21 * A.a32 = A.a32 * A.a21 := Int.mul_comm _ _
    have s2 : A.a22 * A.a31 = A.a31 * A.a22 := Int.mul_comm _ _
    have s3 : A.a11 * A.a32 = A.a32 * A.a11 := Int.mul_comm _ _
    have s4 : A.a12 * A.a31 = A.a31 * A.a12 := Int.mul_comm _ _
    have s5 : A.a11 * A.a22 = A.a22 * A.a11 := Int.mul_comm _ _
    have s6 : A.a12 * A.a21 = A.a21 * A.a12 := Int.mul_comm _ _
    rw [Int.mul_comm b.x, Int.mul_comm b.y, Int.mul_comm b.z] at hc
    simp only [s1, s2, s3, s4, s5, s6] at hc ⊢
    omega
  rw [happ] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- 4. Exact uniqueness of 3x3 linear solutions whenever `det(A) ≠ 0`. -/
theorem cramer3_unique {A : Mat3Z} {x1 x2 b : Vec3Z}
    (hdet : A.det ≠ 0) (h1 : Mat3Z.applyVec A x1 = b) (h2 : Mat3Z.applyVec A x2 = b) :
    x1 = x2 := by
  have c1 := cramer3_sound h1
  have c2 := cramer3_sound h2
  cases x1 with | mk x1x x1y x1z =>
  cases x2 with | mk x2x x2y x2z =>
  dsimp only at c1 c2
  have hx : x1x = x2x := Int.eq_of_mul_eq_mul_left hdet (c1.1.trans c2.1.symm)
  have hy : x1y = x2y := Int.eq_of_mul_eq_mul_left hdet (c1.2.1.trans c2.2.1.symm)
  have hz : x1z = x2z := Int.eq_of_mul_eq_mul_left hdet (c1.2.2.trans c2.2.2.symm)
  rw [hx, hy, hz]

end RustMath.Cert
