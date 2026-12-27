/-
  RustMath v4.5 Micro-TCB Lean 4 Extension:
  Formal soundness, kernel-membership, singularity (`A - λI` non-invertible), and
  spectral power-law (`A^k v = λ^k v`) proofs for rational eigenpair certificates
  (`MatrixEigenQ`, Route #10).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import LinearSystemCert

namespace RustMath.Cert

def anyFin : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyFin n p || p n

theorem anyFin_exists {n : Nat} {p : Nat → Bool} (h : anyFin n p = true) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyFin] at h
  | succ k ih =>
      unfold anyFin at h
      cases Bool.or_eq_true_iff.mp h with
      | inl h1 =>
          obtain ⟨i, hi, hp⟩ := ih h1
          exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
      | inr h2 =>
          exact ⟨k, Nat.lt_succ_self k, h2⟩

/-- Shifted matrix `(A - λI)_{i,j}`. -/
def shiftMat (A : Nat → Nat → RatQ) (lam : RatQ) (i j : Nat) : RatQ :=
  RatQ.sub (A i j) (RatQ.mul lam (kronecker i j))

/-- Iterated matrix-vector product `A^k v`. -/
def iterMatVec (n : Nat) (A : Nat → Nat → RatQ) (v : Nat → RatQ) : Nat → Nat → RatQ
  | 0 => v
  | k + 1 => matVecEntry n A (iterMatVec n A v k)

/-- Executable checker mirroring `math_cert_legacy::eigen_q::check_matrix_eigen_q`. -/
def checkMatrixEigen (A : MatQ) (lam : RatQ) (v : VecQ) : Bool :=
  let n := v.length
  (n > 0) &&
  (A.length == n) &&
  A.all (fun row => row.length == n && row.all RatQ.isCanonical) &&
  lam.isCanonical &&
  v.all RatQ.isCanonical &&
  anyFin n (fun i => !(vecAt v i == RatQ.zero)) &&
  allFin n (fun i => matVecEntry n (matAt A) (vecAt v) i == RatQ.mul lam (vecAt v i))

private theorem rat_sub_self (a : RatQ) : RatQ.Equiv (RatQ.sub a a) RatQ.zero := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.add_equiv_raw a (RatQ.neg a))
  unfold RatQ.Equiv RatQ.neg RatQ.zero
  simp [Int.neg_mul, Int.add_right_neg]

private theorem rat_sub_equiv_zero {a b : RatQ} (h : RatQ.Equiv a b) :
    RatQ.Equiv (RatQ.sub a b) RatQ.zero :=
  RatQ.equiv_trans (RatQ.sub_congr h (RatQ.equiv_refl b)) (rat_sub_self b)

private theorem rat_not_equiv_zero_of_canonical {x : RatQ}
    (hc : x.isCanonical = true) (hne : (!(x == RatQ.zero)) = true) :
    ¬ RatQ.Equiv x RatQ.zero := by
  intro heq
  unfold RatQ.Equiv RatQ.zero at heq
  simp only [Int.zero_mul] at heq
  have hnum_zero : x.num = 0 := by omega
  have hzero : x = RatQ.zero := by
    unfold RatQ.isCanonical at hc
    have hden_one : x.den = 1 := by
      simp [hnum_zero] at hc
      exact hc
    cases x with
    | mk num den den_pos =>
        simp only at hnum_zero hden_one
        subst hnum_zero; subst hden_one
        rfl
  rw [hzero] at hne
  simp at hne

private theorem list_all_getD {α : Type} (xs : List α) (p : α → Bool) (d : α)
    (hall : xs.all p = true) (i : Nat) (hi : i < xs.length) :
    p (xs.getD i d) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      cases i with
      | zero => exact hall.1
      | succ j =>
          simp only [List.getD_cons_succ]
          exact ih hall.2 j (Nat.lt_of_succ_lt_succ hi)

/--
  Theorem 1 (Soundness):
  If `checkMatrixEigen A lam v = true`, then `v` is non-zero in `Q^n` and
  `A * v = lam * v` on every coordinate `i < v.length`.
-/
theorem checkMatrixEigen_sound (A : MatQ) (lam : RatQ) (v : VecQ)
    (h_ok : checkMatrixEigen A lam v = true) :
    (∃ i, i < v.length ∧ ¬ RatQ.Equiv (vecAt v i) RatQ.zero) ∧
    (∀ i, i < v.length →
      RatQ.Equiv (matVecEntry v.length (matAt A) (vecAt v) i) (RatQ.mul lam (vecAt v i))) := by
  unfold checkMatrixEigen at h_ok
  have ⟨hrest1, hav_b⟩ := Bool.and_eq_true_iff.mp h_ok
  have ⟨hrest2, hnz_b⟩ := Bool.and_eq_true_iff.mp hrest1
  have ⟨_, hv_canon⟩ := Bool.and_eq_true_iff.mp hrest2
  obtain ⟨i0, hi0, hp0⟩ := anyFin_exists hnz_b
  have hcan_i0 : (vecAt v i0).isCanonical = true :=
    list_all_getD v RatQ.isCanonical RatQ.zero hv_canon i0 hi0
  refine ⟨⟨i0, hi0, rat_not_equiv_zero_of_canonical hcan_i0 hp0⟩, ?_⟩
  intro i hi
  have heq := eq_of_beq (allFin_true hav_b i hi)
  rw [heq]
  exact RatQ.equiv_refl _

/--
  Theorem 2 (Kernel membership):
  `(A - lam * I) * v = 0` on every coordinate `i < v.length`.
-/
theorem checkMatrixEigen_shift_kernel (A : MatQ) (lam : RatQ) (v : VecQ)
    (h_ok : checkMatrixEigen A lam v = true) :
    ∀ i, i < v.length →
      RatQ.Equiv (matVecEntry v.length (shiftMat (matAt A) lam) (vecAt v) i) RatQ.zero := by
  have ⟨_, hav⟩ := checkMatrixEigen_sound A lam v h_ok
  intro i hi
  let n := v.length
  unfold matVecEntry shiftMat
  have h1 : RatQ.Equiv
      (sumFin n (fun j => RatQ.mul (RatQ.sub (matAt A i j) (RatQ.mul lam (kronecker i j))) (vecAt v j)))
      (sumFin n (fun j => RatQ.add
        (RatQ.mul (matAt A i j) (vecAt v j))
        (RatQ.neg (RatQ.mul (RatQ.mul lam (kronecker i j)) (vecAt v j))))) := by
    refine sumFin_congr n _ _ (fun j _ => ?_)
    unfold RatQ.sub
    apply RatQ.equiv_trans (RatQ.right_distrib _ _ _)
    refine RatQ.add_congr (RatQ.equiv_refl _) ?_
    apply RatQ.equiv_trans (RatQ.mul_equiv_raw _ _)
    apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.neg_congr (RatQ.mul_equiv_raw _ _)))
    unfold RatQ.Equiv RatQ.neg
    simp [Int.neg_mul]
  have h2 : RatQ.Equiv
      (sumFin n (fun j => RatQ.add
        (RatQ.mul (matAt A i j) (vecAt v j))
        (RatQ.neg (RatQ.mul (RatQ.mul lam (kronecker i j)) (vecAt v j)))))
      (RatQ.add
        (sumFin n (fun j => RatQ.mul (matAt A i j) (vecAt v j)))
        (sumFin n (fun j => RatQ.neg (RatQ.mul (RatQ.mul lam (kronecker i j)) (vecAt v j))))) :=
    RatQ.equiv_symm (sumFin_add n _ _)
  have hneg_sum : ∀ (m : Nat) (f : Nat → RatQ),
      RatQ.Equiv (sumFin m (fun j => RatQ.neg (f j))) (RatQ.neg (sumFin m f)) := by
    intro m f
    induction m with
    | zero =>
        unfold sumFin RatQ.Equiv RatQ.neg RatQ.zero
        simp
    | succ k ih =>
        change RatQ.Equiv
          (RatQ.add (sumFin k (fun j => RatQ.neg (f j))) (RatQ.neg (f k)))
          (RatQ.neg (RatQ.add (sumFin k f) (f k)))
        apply RatQ.equiv_trans (RatQ.add_congr ih (RatQ.equiv_refl _))
        apply RatQ.equiv_trans (RatQ.add_equiv_raw _ _)
        apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.neg_congr (RatQ.add_equiv_raw _ _)))
        unfold RatQ.Equiv RatQ.neg
        simp [Int.neg_add, Int.neg_mul]
  have h3 : RatQ.Equiv
      (sumFin n (fun j => RatQ.mul (RatQ.mul lam (kronecker i j)) (vecAt v j)))
      (RatQ.mul lam (vecAt v i)) := by
    have ha : RatQ.Equiv
        (sumFin n (fun j => RatQ.mul (RatQ.mul lam (kronecker i j)) (vecAt v j)))
        (sumFin n (fun j => RatQ.mul lam (RatQ.mul (kronecker i j) (vecAt v j)))) :=
      sumFin_congr n _ _ (fun j _ => RatQ.mul_assoc lam (kronecker i j) (vecAt v j))
    have hb : RatQ.Equiv
        (sumFin n (fun j => RatQ.mul lam (RatQ.mul (kronecker i j) (vecAt v j))))
        (RatQ.mul lam (sumFin n (fun j => RatQ.mul (kronecker i j) (vecAt v j)))) :=
      RatQ.equiv_symm (sumFin_mul_left lam n (fun j => RatQ.mul (kronecker i j) (vecAt v j)))
    exact RatQ.equiv_trans ha (RatQ.equiv_trans hb
      (RatQ.mul_congr (RatQ.equiv_refl lam) (sumFin_kronecker i (vecAt v) n hi)))
  have h4 : RatQ.Equiv
      (RatQ.add
        (sumFin n (fun j => RatQ.mul (matAt A i j) (vecAt v j)))
        (sumFin n (fun j => RatQ.neg (RatQ.mul (RatQ.mul lam (kronecker i j)) (vecAt v j)))))
      (RatQ.sub (matVecEntry n (matAt A) (vecAt v) i) (RatQ.mul lam (vecAt v i))) :=
    RatQ.add_congr (RatQ.equiv_refl _) (RatQ.equiv_trans (hneg_sum n _) (RatQ.neg_congr h3))
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 (RatQ.equiv_trans h4 (rat_sub_equiv_zero (hav i hi))))

/--
  Theorem 3 (Singularity of `A - λI`):
  No matrix `B` over `Q` can be a left inverse of `A - λI` (i.e., `det(A - λI) = 0`).
-/
theorem checkMatrixEigen_shift_singular (A : MatQ) (lam : RatQ) (v : VecQ)
    (h_ok : checkMatrixEigen A lam v = true) :
    ∀ B : Nat → Nat → RatQ,
      ¬ (∀ i, i < v.length → ∀ k, k < v.length →
        RatQ.Equiv (matMulEntry v.length B (shiftMat (matAt A) lam) i k) (kronecker i k)) := by
  intro B hinv
  have ⟨⟨i0, hi0, hnz⟩, _⟩ := checkMatrixEigen_sound A lam v h_ok
  have hker := checkMatrixEigen_shift_kernel A lam v h_ok
  let n := v.length
  -- v_i0 == ((B * (A - λI)) * v)_i0 == (B * ((A - λI) * v))_i0 == (B * 0)_i0 == 0
  have h1 : RatQ.Equiv
      (matVecEntry n (matMulEntry n B (shiftMat (matAt A) lam)) (vecAt v) i0) (vecAt v i0) :=
    RatQ.equiv_trans
      (sumFin_congr n _ _ (fun k hk => RatQ.mul_congr (hinv i0 hi0 k hk) (RatQ.equiv_refl _)))
      (sumFin_kronecker i0 (vecAt v) n hi0)
  have h2 := matVec_assoc n B (shiftMat (matAt A) lam) (vecAt v) i0
  have h3 : RatQ.Equiv
      (matVecEntry n B (matVecEntry n (shiftMat (matAt A) lam) (vecAt v)) i0) RatQ.zero :=
    sumFin_zero n _ (fun j hj =>
      RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (hker j hj)) (RatQ.mul_zero _))
  exact hnz (RatQ.equiv_trans (RatQ.equiv_symm h1) (RatQ.equiv_trans h2 h3))

/--
  Theorem 4 (Spectral Power Law):
  For every `k : Nat`, `A^k v = λ^k v` on all coordinates `i < v.length`.
-/
theorem checkMatrixEigen_pow (A : MatQ) (lam : RatQ) (v : VecQ)
    (h_ok : checkMatrixEigen A lam v = true) :
    ∀ k i, i < v.length →
      RatQ.Equiv
        (iterMatVec v.length (matAt A) (vecAt v) k i)
        (RatQ.mul (RatQ.pow lam k) (vecAt v i)) := by
  have ⟨_, hav⟩ := checkMatrixEigen_sound A lam v h_ok
  intro k
  induction k with
  | zero =>
      intro i _
      exact RatQ.equiv_symm (RatQ.one_mul (vecAt v i))
  | succ m ih =>
      intro i hi
      let n := v.length
      unfold iterMatVec matVecEntry
      have h1 : RatQ.Equiv
          (sumFin n (fun j => RatQ.mul (matAt A i j) (iterMatVec n (matAt A) (vecAt v) m j)))
          (sumFin n (fun j => RatQ.mul (RatQ.pow lam m) (RatQ.mul (matAt A i j) (vecAt v j)))) := by
        refine sumFin_congr n _ _ (fun j hj => ?_)
        apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (ih j hj))
        apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.mul_assoc _ _ _))
        apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_comm _ _) (RatQ.equiv_refl _))
        exact RatQ.mul_assoc _ _ _
      have h2 : RatQ.Equiv
          (sumFin n (fun j => RatQ.mul (RatQ.pow lam m) (RatQ.mul (matAt A i j) (vecAt v j))))
          (RatQ.mul (RatQ.pow lam m) (matVecEntry n (matAt A) (vecAt v) i)) :=
        RatQ.equiv_symm (sumFin_mul_left (RatQ.pow lam m) n (fun j => RatQ.mul (matAt A i j) (vecAt v j)))
      have h3 : RatQ.Equiv
          (RatQ.mul (RatQ.pow lam m) (matVecEntry n (matAt A) (vecAt v) i))
          (RatQ.mul (RatQ.pow lam m) (RatQ.mul lam (vecAt v i))) :=
        RatQ.mul_congr (RatQ.equiv_refl _) (hav i hi)
      have h4 : RatQ.Equiv
          (RatQ.mul (RatQ.pow lam m) (RatQ.mul lam (vecAt v i)))
          (RatQ.mul (RatQ.pow lam (m + 1)) (vecAt v i)) :=
        RatQ.equiv_symm (RatQ.mul_assoc (RatQ.pow lam m) lam (vecAt v i))
      exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 (RatQ.equiv_trans h3 h4))

end RustMath.Cert
