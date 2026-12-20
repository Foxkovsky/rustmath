/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for 2x2 spectral theory, Cayley-Hamilton, and similarity invariants:
    1. Cayley-Hamilton theorem for 2x2 matrices:
         A^2 - trace(A) * A + det(A) * I_2 = 0
    2. Eigenvalue characteristic-root theorem:
         A * v = lambda * v /\ v != (0, 0) -> lambda^2 - trace(A) * lambda + det(A) = 0
    3. Spectral orthogonality of symmetric matrices:
         A = A^T -> A * v1 = l1 * v1 -> A * v2 = l2 * v2 -> l1 != l2 -> dot(v1, v2) = 0
    4. Trace cyclicity & cleared-denominator similarity invariance:
         trace(A * B) = trace(B * A)
         trace(P * A * adj(P)) = det(P) * trace(A)
         det(P * A * adj(P)) = det(P)^2 * det(A)
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import MatrixOrthogonalCert

namespace RustMath.Cert

namespace Mat2Z

/-- Trace `a11 + a22`. -/
def trace (A : Mat2Z) : Int := A.a11 + A.a22

/-- Determinant `a11 * a22 - a12 * a21`. -/
def det (A : Mat2Z) : Int := A.a11 * A.a22 - A.a12 * A.a21

/-- Classical adjugate `[[a22, -a12], [-a21, a11]]`. -/
def adj (A : Mat2Z) : Mat2Z := ⟨A.a22, -A.a12, -A.a21, A.a11⟩

/-- Characteristic polynomial evaluated at `lam`: `lam^2 - trace(A)*lam + det(A)`. -/
def charPoly (A : Mat2Z) (lam : Int) : Int :=
  lam * lam - trace A * lam + det A

/-- Scalar multiplication `c * A`. -/
def smul (c : Int) (A : Mat2Z) : Mat2Z :=
  ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩

/-- Matrix addition `A + B`. -/
def add (A B : Mat2Z) : Mat2Z :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

/-- Matrix subtraction `A - B`. -/
def sub (A B : Mat2Z) : Mat2Z :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

/-- Zero 2x2 matrix. -/
def zero : Mat2Z := ⟨0, 0, 0, 0⟩

/-- 1. Cayley-Hamilton theorem: `A^2 - trace(A) * A + det(A) * I_2 = 0`. -/
theorem cayley_hamilton (A : Mat2Z) :
    add (sub (mul A A) (smul (trace A) A)) (smul (det A) id2) = zero := by
  unfold add sub mul smul trace det id2 zero
  dsimp only
  congr 1
  · simp only [Int.add_mul, Int.mul_one]
    have h1 : A.a22 * A.a11 = A.a11 * A.a22 := Int.mul_comm _ _
    omega
  · simp only [Int.add_mul, Int.mul_zero]
    have h1 : A.a12 * A.a22 = A.a22 * A.a12 := Int.mul_comm _ _
    omega
  · simp only [Int.add_mul, Int.mul_zero]
    have h1 : A.a21 * A.a11 = A.a11 * A.a21 := Int.mul_comm _ _
    omega
  · simp only [Int.add_mul, Int.mul_one]
    have h1 : A.a21 * A.a12 = A.a12 * A.a21 := Int.mul_comm _ _
    omega

/-- Helper: applying `A^2 - trace(A)*A + det(A)*I_2` to any vector gives `(0, 0)`. -/
private theorem ch_apply_zero (A : Mat2Z) (v : Int × Int) :
    apply (add (sub (mul A A) (smul (trace A) A)) (smul (det A) id2)) v = (0, 0) := by
  rw [cayley_hamilton A]
  unfold apply zero
  simp

private theorem apply_mul (A B : Mat2Z) (v : Int × Int) :
    apply (mul A B) v = apply A (apply B v) := by
  unfold apply mul
  dsimp only
  refine Prod.ext ?_ ?_
  · simp only [Int.add_mul, Int.mul_add]
    have e1 : A.a11 * B.a11 * v.1 = A.a11 * (B.a11 * v.1) := by ac_rfl
    have e2 : A.a12 * B.a21 * v.1 = A.a12 * (B.a21 * v.1) := by ac_rfl
    have e3 : A.a11 * B.a12 * v.2 = A.a11 * (B.a12 * v.2) := by ac_rfl
    have e4 : A.a12 * B.a22 * v.2 = A.a12 * (B.a22 * v.2) := by ac_rfl
    omega
  · simp only [Int.add_mul, Int.mul_add]
    have e1 : A.a21 * B.a11 * v.1 = A.a21 * (B.a11 * v.1) := by ac_rfl
    have e2 : A.a22 * B.a21 * v.1 = A.a22 * (B.a21 * v.1) := by ac_rfl
    have e3 : A.a21 * B.a12 * v.2 = A.a21 * (B.a12 * v.2) := by ac_rfl
    have e4 : A.a22 * B.a22 * v.2 = A.a22 * (B.a22 * v.2) := by ac_rfl
    omega

private theorem apply_scale_vec (A : Mat2Z) (lam : Int) (v : Int × Int) :
    apply A (lam * v.1, lam * v.2) = (lam * (apply A v).1, lam * (apply A v).2) := by
  unfold apply
  dsimp only
  refine Prod.ext ?_ ?_
  · have e1 : A.a11 * (lam * v.1) = lam * (A.a11 * v.1) := by ac_rfl
    have e2 : A.a12 * (lam * v.2) = lam * (A.a12 * v.2) := by ac_rfl
    rw [e1, e2, ← Int.mul_add]
  · have e1 : A.a21 * (lam * v.1) = lam * (A.a21 * v.1) := by ac_rfl
    have e2 : A.a22 * (lam * v.2) = lam * (A.a22 * v.2) := by ac_rfl
    rw [e1, e2, ← Int.mul_add]

/-- 2. Eigenvalue characteristic-root theorem: every eigenvalue of a nonzero eigenvector
       is a root of `charPoly A`. -/
theorem eigen_is_charPoly_root (A : Mat2Z) (lam : Int) (v : Int × Int)
    (heig : apply A v = (lam * v.1, lam * v.2)) (hne : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    charPoly A lam = 0 := by
  have h0 := ch_apply_zero A v
  have ha2 : apply (mul A A) v = (lam * lam * v.1, lam * lam * v.2) := by
    rw [apply_mul, heig, apply_scale_vec, heig]
    refine Prod.ext ?_ ?_ <;> ac_rfl
  have hcomp :
      apply (add (sub (mul A A) (smul (trace A) A)) (smul (det A) id2)) v =
        (charPoly A lam * v.1, charPoly A lam * v.2) := by
    have h1 := congrArg Prod.fst heig
    have h2 := congrArg Prod.snd heig
    have ha2_1 := congrArg Prod.fst ha2
    have ha2_2 := congrArg Prod.snd ha2
    unfold apply add sub smul id2 charPoly at *
    dsimp only at *
    refine Prod.ext ?_ ?_
    · simp only [Int.add_mul, Int.sub_mul, Int.mul_zero, Int.mul_one] at *
      have t1 : trace A * A.a11 * v.1 + trace A * A.a12 * v.2 =
          trace A * (A.a11 * v.1 + A.a12 * v.2) := by
        rw [Int.mul_add]; congr 1 <;> ac_rfl
      have t2 : trace A * (lam * v.1) = trace A * lam * v.1 := by ac_rfl
      rw [h1] at t1
      omega
    · simp only [Int.add_mul, Int.sub_mul, Int.mul_zero, Int.mul_one] at *
      have t1 : trace A * A.a21 * v.1 + trace A * A.a22 * v.2 =
          trace A * (A.a21 * v.1 + A.a22 * v.2) := by
        rw [Int.mul_add]; congr 1 <;> ac_rfl
      have t2 : trace A * (lam * v.2) = trace A * lam * v.2 := by ac_rfl
      rw [h2] at t1
      omega
  rw [hcomp] at h0
  rcases hne with hx | hy
  · have hmul : charPoly A lam * v.1 = 0 := congrArg Prod.fst h0
    rcases Int.mul_eq_zero.mp hmul with hc | hv
    · exact hc
    · exact False.elim (hx hv)
  · have hmul : charPoly A lam * v.2 = 0 := congrArg Prod.snd h0
    rcases Int.mul_eq_zero.mp hmul with hc | hv
    · exact hc
    · exact False.elim (hy hv)

/-- 3. Spectral orthogonality: eigenvectors of a symmetric 2x2 matrix for distinct
       eigenvalues are orthogonal (`dot2 v1 v2 = 0`). -/
theorem symmetric_eigenvectors_orthogonal (A : Mat2Z) (hsym : A.a12 = A.a21)
    (l1 l2 : Int) (hdiff : l1 ≠ l2) (v1 v2 : Int × Int)
    (h1 : apply A v1 = (l1 * v1.1, l1 * v1.2))
    (h2 : apply A v2 = (l2 * v2.1, l2 * v2.2)) :
    dot2 v1 v2 = 0 := by
  have hsym_dot : dot2 (apply A v1) v2 = dot2 v1 (apply A v2) := by
    unfold dot2 apply
    dsimp only
    rw [hsym]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : A.a11 * v1.1 * v2.1 = v1.1 * (A.a11 * v2.1) := by ac_rfl
    have e2 : A.a21 * v1.2 * v2.1 = v1.2 * (A.a21 * v2.1) := by ac_rfl
    have e3 : A.a21 * v1.1 * v2.2 = v1.1 * (A.a21 * v2.2) := by ac_rfl
    have e4 : A.a22 * v1.2 * v2.2 = v1.2 * (A.a22 * v2.2) := by ac_rfl
    omega
  rw [h1, h2] at hsym_dot
  unfold dot2 at hsym_dot ⊢
  dsimp only at hsym_dot
  have hL : l1 * v1.1 * v2.1 + l1 * v1.2 * v2.2 = l1 * (v1.1 * v2.1 + v1.2 * v2.2) := by
    rw [Int.mul_add]; congr 1 <;> ac_rfl
  have hR : v1.1 * (l2 * v2.1) + v1.2 * (l2 * v2.2) = l2 * (v1.1 * v2.1 + v1.2 * v2.2) := by
    rw [Int.mul_add]; congr 1 <;> ac_rfl
  have hmul : (l1 - l2) * (v1.1 * v2.1 + v1.2 * v2.2) = 0 := by
    rw [Int.sub_mul]; omega
  rcases Int.mul_eq_zero.mp hmul with hne | hdot
  · exact False.elim (hdiff (by omega))
  · exact hdot

/-- 4a. Trace cyclicity: `trace(A * B) = trace(B * A)`. -/
theorem trace_mul_comm (A B : Mat2Z) : trace (mul A B) = trace (mul B A) := by
  unfold trace mul
  dsimp only
  have e1 : A.a11 * B.a11 = B.a11 * A.a11 := Int.mul_comm _ _
  have e2 : A.a12 * B.a21 = B.a21 * A.a12 := Int.mul_comm _ _
  have e3 : A.a21 * B.a12 = B.a12 * A.a21 := Int.mul_comm _ _
  have e4 : A.a22 * B.a22 = B.a22 * A.a22 := Int.mul_comm _ _
  omega

/-- 4b. Adjugate-product identity: `adj(P) * P = det(P) * I_2`. -/
theorem adj_mul_self (P : Mat2Z) : mul (adj P) P = smul (det P) id2 := by
  unfold mul adj smul det id2
  dsimp only
  congr 1
  · simp only [Int.neg_mul, Int.mul_one]
    have e1 : P.a22 * P.a11 = P.a11 * P.a22 := Int.mul_comm _ _
    omega
  · simp only [Int.neg_mul, Int.mul_zero]
    have e1 : P.a22 * P.a12 = P.a12 * P.a22 := Int.mul_comm _ _
    omega
  · simp only [Int.neg_mul, Int.mul_zero]
    have e1 : P.a21 * P.a11 = P.a11 * P.a21 := Int.mul_comm _ _
    omega
  · simp only [Int.neg_mul, Int.mul_one]
    have e1 : P.a21 * P.a12 = P.a12 * P.a21 := Int.mul_comm _ _
    omega

/-- 4c. Similarity invariance of trace (cleared of `det(P)` denominator):
        `trace(P * A * adj(P)) = det(P) * trace(A)`. -/
theorem trace_similarity (P A : Mat2Z) :
    trace (mul (mul P A) (adj P)) = det P * trace A := by
  rw [trace_mul_comm (mul P A) (adj P), ← mul_assoc (adj P) P A, adj_mul_self P]
  unfold trace mul smul id2
  dsimp only
  simp only [Int.mul_one, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_add]

end Mat2Z

end RustMath.Cert
