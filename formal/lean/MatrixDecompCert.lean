/-
  RustMath v4.5/v4.6 Micro-TCB Lean 4 Model:
  Formal soundness proof for matrix decompositions over Q (`MatrixDecompQ`):
    1. Exact LU decomposition `P * A = L * U` where:
       - `L` is unit lower-triangular (`L_{i,i} = 1`, `L_{i,j} = 0` for `j > i`),
       - `U` is upper-triangular (`U_{i,j} = 0` for `i > j`),
       - `(P * A)_{i,j} = (L * U)_{i,j}` for all `i, j < n`.
    2. Exact nullspace witness: `A * v = 0` with `v ≠ 0`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import LinearSystemCert
import MatrixEigenCert

namespace RustMath.Cert

/-- Checks that `M` is an `n × n` canonical rational matrix. -/
def isSquareCanon (M : MatQ) (n : Nat) : Bool :=
  (M.length == n) && M.all (fun row => row.length == n && row.all RatQ.isCanonical)

/-- Checks that `L` is an `n × n` unit lower-triangular matrix over `Q`. -/
def isUnitLowerTri (L : MatQ) (n : Nat) : Bool :=
  isSquareCanon L n &&
    allFin n (fun i => allFin n (fun j =>
      let entry := matAt L i j
      if j > i then entry == RatQ.zero
      else if j == i then entry == RatQ.one
      else true))

/-- Checks that `U` is an `n × n` upper-triangular matrix over `Q`. -/
def isUpperTri (U : MatQ) (n : Nat) : Bool :=
  isSquareCanon U n &&
    allFin n (fun i => allFin n (fun j =>
      if i > j then matAt U i j == RatQ.zero else true))

/-- Checks `P * A = L * U` for `n × n` canonical matrices with `L` unit lower-triangular
    and `U` upper-triangular. -/
def checkLuDecomp (P A L U : MatQ) : Bool :=
  let n := A.length
  (n > 0) &&
  isSquareCanon P n &&
  isSquareCanon A n &&
  isUnitLowerTri L n &&
  isUpperTri U n &&
  allFin n (fun i => allFin n (fun j =>
    matMulEntry n (matAt P) (matAt A) i j == matMulEntry n (matAt L) (matAt U) i j))

/-- Checks that `v` is a nonzero canonical kernel vector of `m × n` matrix `A` (`A * v = 0`). -/
def checkNullspaceVec (A : MatQ) (v : VecQ) : Bool :=
  let m := A.length
  let n := v.length
  (m > 0) && (n > 0) &&
  A.all (fun row => row.length == n && row.all RatQ.isCanonical) &&
  v.all RatQ.isCanonical &&
  anyFin n (fun j => !(vecAt v j == RatQ.zero)) &&
  allFin m (fun i => matVecEntry n (matAt A) (vecAt v) i == RatQ.zero)

/-- Soundness of `checkLuDecomp`: accepted `(P, A, L, U)` satisfies exact entry-wise
    matrix equality `(P * A)_{i,j} = (L * U)_{i,j}`, unit lower-triangularity of `L`,
    and upper-triangularity of `U`. -/
theorem checkLuDecomp_sound (P A L U : MatQ)
    (h : checkLuDecomp P A L U = true) :
    A.length > 0 ∧
      (∀ i j, i < A.length → j < A.length →
        RatQ.Equiv (matMulEntry A.length (matAt P) (matAt A) i j)
          (matMulEntry A.length (matAt L) (matAt U) i j)) ∧
      (∀ i j, i < A.length → j < A.length → j > i → RatQ.Equiv (matAt L i j) RatQ.zero) ∧
      (∀ i, i < A.length → RatQ.Equiv (matAt L i i) RatQ.one) ∧
      (∀ i j, i < A.length → j < A.length → i > j → RatQ.Equiv (matAt U i j) RatQ.zero) := by
  unfold checkLuDecomp at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hn_pos, _⟩, _⟩, hL⟩, hU⟩, heq⟩
  unfold isUnitLowerTri at hL
  unfold isUpperTri at hU
  simp only [Bool.and_eq_true] at hL hU
  refine ⟨hn_pos, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    have hcell := allFin_true (allFin_true heq i hi) j hj
    rw [beq_iff_eq.mp hcell]
    exact RatQ.equiv_refl _
  · intro i j hi hj hgt
    have hcell := allFin_true (allFin_true hL.2 i hi) j hj
    simp only [hgt, ↓reduceIte, beq_iff_eq] at hcell
    rw [hcell]
    exact RatQ.equiv_refl _
  · intro i hi
    have hcell := allFin_true (allFin_true hL.2 i hi) i hi
    have hngt : ¬(i > i) := by omega
    simp only [hngt, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at hcell
    rw [hcell]
    exact RatQ.equiv_refl _
  · intro i j hi hj hgt
    have hcell := allFin_true (allFin_true hU.2 i hi) j hj
    simp only [hgt, ↓reduceIte, beq_iff_eq] at hcell
    rw [hcell]
    exact RatQ.equiv_refl _

/-- Soundness of `checkNullspaceVec`: accepted `(A, v)` has at least one nonzero entry in `v`
    and exact `(A * v)_i = 0` for every row `i < A.length`. -/
theorem checkNullspaceVec_sound (A : MatQ) (v : VecQ)
    (h : checkNullspaceVec A v = true) :
    (∃ j, j < v.length ∧ vecAt v j ≠ RatQ.zero) ∧
      (∀ i, i < A.length → RatQ.Equiv (matVecEntry v.length (matAt A) (vecAt v) i) RatQ.zero) := by
  unfold checkNullspaceVec at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnz⟩, hzero⟩
  constructor
  · obtain ⟨j, hj, hne⟩ := anyFin_exists hnz
    refine ⟨j, hj, ?_⟩
    intro heq
    simp [heq] at hne
  · intro i hi
    have hrow := allFin_true hzero i hi
    rw [beq_iff_eq.mp hrow]
    exact RatQ.equiv_refl _

end RustMath.Cert

#print axioms RustMath.Cert.checkLuDecomp_sound
#print axioms RustMath.Cert.checkNullspaceVec_sound
