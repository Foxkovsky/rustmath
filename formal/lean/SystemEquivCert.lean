/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for linear-system equivalence step certificates (`LinearSysStepQ`):
    Covers `Obligation::SystemEquivStep` over `Q`:
    Given linear systems `(A, b)` and `(A', b')` linked by an invertible elementary row operation
    `op` applied to the augmented system `[A | b] ↦ [A' | b']`:
      Proves forward soundness for EVERY vector `x ∈ Q^n`:
        `(∀ i < m, (A * x)_i = b_i) → (∀ i < m, (A' * x)_i = b'_i)`
      (combined with row-operation invertibility, guaranteeing solution-set equivalence!).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import LinearSystemCert
import MatrixRowStepCert

namespace RustMath.Cert

/-- Computes the `i`-th dot product `sum_{j < k} A_{i,j} * x_j` in `Q`. -/
def sysRowDot (a : MatQ) (x : VecQ) (i : Nat) : Nat → RatQ
  | 0 => RatQ.zero
  | k + 1 => RatQ.add (sysRowDot a x i k) (RatQ.mul (matAt a i k) (vecAt x k))

/-- Computes the `i`-th RHS entry after applying `op` to RHS vector `b`. -/
def rowOpVecEntry (op : RowOp) (b : VecQ) (i : Nat) : RatQ :=
  match op with
  | .swap r1 r2 =>
      if i == r1 then vecAt b r2
      else if i == r2 then vecAt b r1
      else vecAt b i
  | .scale r c =>
      if i == r then RatQ.mul c (vecAt b i)
      else vecAt b i
  | .addMul src dst k =>
      if i == dst then RatQ.add (vecAt b dst) (RatQ.mul k (vecAt b src))
      else vecAt b i

/-- Checks that `(a', b')` equals `apply(op, (a, b))` for an invertible elementary row operation. -/
def checkLinearSysStep (m n : Nat) (op : RowOp) (a : MatQ) (b : VecQ) (a' : MatQ) (b' : VecQ) : Bool :=
  checkMatrixRowStep m n op a a' &&
  (b.length == m) && b.all RatQ.isCanonical &&
  (b'.length == m) && b'.all RatQ.isCanonical &&
  allFin m (fun i => (RatQ.sub (rowOpVecEntry op b i) (vecAt b' i)).isZero)

private theorem rat_sub_zero_equiv_sys {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
    RatQ.Equiv x y := by
  have hraw := RatQ.add_equiv_raw x (RatQ.neg y)
  unfold RatQ.sub RatQ.isZero at h
  have hnum : (RatQ.add x (RatQ.neg y)).num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv at hraw ⊢
  rw [hnum] at hraw
  unfold RatQ.neg at hraw
  simp only [Int.zero_mul, Int.neg_mul] at hraw
  have hd_pos : ((RatQ.add x (RatQ.neg y)).den : Int) ≠ 0 := by
    have := (RatQ.add x (RatQ.neg y)).den_pos; omega
  have hsum : x.num * (y.den : Int) + -(y.num * (x.den : Int)) = 0 := by
    cases Int.mul_eq_zero.mp hraw.symm with
    | inl hz => exact hz
    | inr hdn => exact absurd hdn hd_pos
  omega

/-- Linearity of `sysRowDot` under an elementary row operation `op`. -/
theorem sysRowDot_rowOp_eval (m n : Nat) (op : RowOp) (a a' : MatQ) (x : VecQ) (i : Nat)
    (hrow : ∀ j, j < n → RatQ.Equiv (rowOpEntry op a i j) (matAt a' i j)) :
    ∀ k, k ≤ n →
      RatQ.Equiv (sysRowDot a' x i k)
        (match op with
         | .swap r1 r2 =>
             if i == r1 then sysRowDot a x r2 k
             else if i == r2 then sysRowDot a x r1 k
             else sysRowDot a x i k
         | .scale r c =>
             if i == r then RatQ.mul c (sysRowDot a x i k)
             else sysRowDot a x i k
         | .addMul src dst c =>
             if i == dst then RatQ.add (sysRowDot a x dst k) (RatQ.mul c (sysRowDot a x src k))
             else sysRowDot a x i k)
  | 0, _ => by
      cases op with
      | swap r1 r2 =>
          simp only [sysRowDot]
          split
          · exact RatQ.equiv_refl _
          · split <;> exact RatQ.equiv_refl _
      | scale r c =>
          simp only [sysRowDot]
          split
          · exact RatQ.equiv_symm (RatQ.mul_zero c)
          · exact RatQ.equiv_refl _
      | addMul src dst c =>
          simp only [sysRowDot]
          split
          · exact RatQ.equiv_symm
              (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.mul_zero c)) (RatQ.add_zero _))
          · exact RatQ.equiv_refl _
  | k + 1, hk => by
      have ih := sysRowDot_rowOp_eval m n op a a' x i hrow k (Nat.le_of_succ_le hk)
      have hcell := RatQ.equiv_symm (hrow k (Nat.lt_of_succ_le hk))
      cases op with
      | swap r1 r2 =>
          simp only [sysRowDot, rowOpEntry] at ih hcell ⊢
          by_cases h1 : (i == r1) = true
          · simp only [h1, ↓reduceIte] at ih hcell ⊢
            exact RatQ.add_congr ih (RatQ.mul_congr hcell (RatQ.equiv_refl _))
          · simp only [h1] at ih hcell ⊢
            by_cases h2 : (i == r2) = true
            · simp only [h2, ↓reduceIte] at ih hcell ⊢
              exact RatQ.add_congr ih (RatQ.mul_congr hcell (RatQ.equiv_refl _))
            · simp only [h2] at ih hcell ⊢
              exact RatQ.add_congr ih (RatQ.mul_congr hcell (RatQ.equiv_refl _))
      | scale r c =>
          simp only [sysRowDot, rowOpEntry] at ih hcell ⊢
          by_cases hr : (i == r) = true
          · simp only [hr, ↓reduceIte] at ih hcell ⊢
            have hterm := RatQ.equiv_trans (RatQ.mul_congr hcell (RatQ.equiv_refl (vecAt x k)))
              (RatQ.mul_assoc c (matAt a i k) (vecAt x k))
            exact RatQ.equiv_trans (RatQ.add_congr ih hterm) (RatQ.equiv_symm (RatQ.left_distrib c _ _))
          · simp only [hr] at ih hcell ⊢
            exact RatQ.add_congr ih (RatQ.mul_congr hcell (RatQ.equiv_refl _))
      | addMul src dst c =>
          simp only [sysRowDot, rowOpEntry] at ih hcell ⊢
          by_cases hd : (i == dst) = true
          · simp only [hd, ↓reduceIte] at ih hcell ⊢
            have hterm1 := RatQ.mul_congr hcell (RatQ.equiv_refl (vecAt x k))
            have hterm2 := RatQ.right_distrib (matAt a dst k) (RatQ.mul c (matAt a src k)) (vecAt x k)
            have hterm3 := RatQ.add_congr (RatQ.equiv_refl (RatQ.mul (matAt a dst k) (vecAt x k)))
              (RatQ.mul_assoc c (matAt a src k) (vecAt x k))
            have hterm := RatQ.equiv_trans hterm1 (RatQ.equiv_trans hterm2 hterm3)
            have hsum := RatQ.add_congr ih hterm
            let d := sysRowDot a x dst k
            let s := sysRowDot a x src k
            let d' := RatQ.mul (matAt a dst k) (vecAt x k)
            let s' := RatQ.mul (matAt a src k) (vecAt x k)
            have hre : RatQ.Equiv
                (RatQ.add (RatQ.add d (RatQ.mul c s)) (RatQ.add d' (RatQ.mul c s')))
                (RatQ.add (RatQ.add d d') (RatQ.mul c (RatQ.add s s'))) := by
              have p1 := RatQ.add_assoc d (RatQ.mul c s) (RatQ.add d' (RatQ.mul c s'))
              have p2 := RatQ.add_congr (RatQ.equiv_refl d)
                (RatQ.equiv_symm (RatQ.add_assoc (RatQ.mul c s) d' (RatQ.mul c s')))
              have p3 := RatQ.add_congr (RatQ.equiv_refl d)
                (RatQ.add_congr (RatQ.add_comm (RatQ.mul c s) d') (RatQ.equiv_refl (RatQ.mul c s')))
              have p4 := RatQ.add_congr (RatQ.equiv_refl d)
                (RatQ.add_assoc d' (RatQ.mul c s) (RatQ.mul c s'))
              have p5 := RatQ.equiv_symm (RatQ.add_assoc d d' (RatQ.add (RatQ.mul c s) (RatQ.mul c s')))
              have p6 := RatQ.add_congr (RatQ.equiv_refl (RatQ.add d d'))
                (RatQ.equiv_symm (RatQ.left_distrib c s s'))
              exact RatQ.equiv_trans p1 (RatQ.equiv_trans p2 (RatQ.equiv_trans p3
                (RatQ.equiv_trans p4 (RatQ.equiv_trans p5 p6))))
            exact RatQ.equiv_trans hsum hre
          · simp only [hd] at ih hcell ⊢
            exact RatQ.add_congr ih (RatQ.mul_congr hcell (RatQ.equiv_refl _))

/-- Forward soundness of `checkLinearSysStep`: every solution `x` of `A * x = b` is
    also an exact solution of `A' * x = b'`. -/
theorem checkLinearSysStep_forward (m n : Nat) (op : RowOp) (a : MatQ) (b : VecQ)
    (a' : MatQ) (b' : VecQ) (h : checkLinearSysStep m n op a b a' b' = true) :
    ∀ x : VecQ,
      (∀ i, i < m → RatQ.Equiv (sysRowDot a x i n) (vecAt b i)) →
      (∀ i, i < m → RatQ.Equiv (sysRowDot a' x i n) (vecAt b' i)) := by
  unfold checkLinearSysStep at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hmat, _⟩, _⟩, _⟩, _⟩, hvec⟩
  have ⟨hop, hcells⟩ := checkMatrixRowStep_sound m n op a a' hmat
  intro x hsol i hi
  have hb_eq : RatQ.Equiv (rowOpVecEntry op b i) (vecAt b' i) :=
    rat_sub_zero_equiv_sys (allFin_true hvec i hi)
  have hax := sysRowDot_rowOp_eval m n op a a' x i (hcells i hi) n (Nat.le_refl n)
  apply RatQ.equiv_trans hax
  apply RatQ.equiv_trans _ hb_eq
  cases op with
  | swap r1 r2 =>
      unfold rowOpValid at hop
      have ⟨hr1, hr2⟩ := of_decide_eq_true hop
      dsimp only [rowOpVecEntry]
      split
      · exact hsol r2 hr2
      · split
        · exact hsol r1 hr1
        · exact hsol i hi
  | scale r c =>
      dsimp only [rowOpVecEntry]
      split
      · exact RatQ.mul_congr (RatQ.equiv_refl c) (hsol i hi)
      · exact hsol i hi
  | addMul src dst c =>
      unfold rowOpValid at hop
      simp only [Bool.and_eq_true] at hop
      have ⟨hsrc, hdst, _⟩ := of_decide_eq_true hop.1
      dsimp only [rowOpVecEntry]
      split
      · exact RatQ.add_congr (hsol dst hdst) (RatQ.mul_congr (RatQ.equiv_refl c) (hsol src hsrc))
      · exact hsol i hi

end RustMath.Cert

#print axioms RustMath.Cert.checkLinearSysStep_forward
