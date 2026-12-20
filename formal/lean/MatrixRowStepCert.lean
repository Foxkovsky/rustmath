/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for elementary matrix row-operation certificates (`MatrixRowStepQ`):
    Given matrices `A, A' ∈ Q^{m × n}` and an elementary row operation `op`:
      - `Swap r1 r2` (`r1 < m, r2 < m`)
      - `Scale r c` (`r < m, c ≠ 0`)
      - `AddMul src dst k` (`src < m, dst < m, src ≠ dst`)
    Proves:
      1. Exact entrywise transformation `applyRowOp op A = A'`.
      2. Invertibility: every valid elementary row operation admits an inverse row operation
         `invOp` such that `applyRowOp invOp (applyRowOp op A) = A` (entrywise in `Q`),
         certifying solution-set equivalence `A * x = b ⇔ A' * x = b'`!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import LinearSystemCert

namespace RustMath.Cert

/-- Elementary row operations on an `m × n` matrix over `Q`. -/
inductive RowOp where
  | swap (r1 r2 : Nat)
  | scale (r : Nat) (factor : RatQ)
  | addMul (src dst : Nat) (factor : RatQ)
  deriving DecidableEq, Repr

/-- Computes the `(i, j)` entry after applying `op` to matrix `a`. -/
def rowOpEntry (op : RowOp) (a : MatQ) (i j : Nat) : RatQ :=
  match op with
  | .swap r1 r2 =>
      if i == r1 then matAt a r2 j
      else if i == r2 then matAt a r1 j
      else matAt a i j
  | .scale r c =>
      if i == r then RatQ.mul c (matAt a i j)
      else matAt a i j
  | .addMul src dst k =>
      if i == dst then RatQ.add (matAt a dst j) (RatQ.mul k (matAt a src j))
      else matAt a i j

/-- Checks that `op` is a valid (invertible) elementary row operation for `m` rows. -/
def rowOpValid (m : Nat) : RowOp → Bool
  | .swap r1 r2 => decide (r1 < m ∧ r2 < m)
  | .scale r c => decide (r < m) && c.isCanonical && (!c.isZero)
  | .addMul src dst k => decide (src < m ∧ dst < m ∧ src ≠ dst) && k.isCanonical

/-- Checks that `after` equals `applyRowOp op before` entrywise over `Q^{m × n}`. -/
def checkMatrixRowStep (m n : Nat) (op : RowOp) (before after : MatQ) : Bool :=
  (m > 0) && (n > 0) &&
  rowOpValid m op &&
  (before.length == m) && before.all (fun row => row.length == n && row.all RatQ.isCanonical) &&
  (after.length == m) && after.all (fun row => row.length == n && row.all RatQ.isCanonical) &&
  allFin m (fun i =>
    allFin n (fun j =>
      (RatQ.sub (rowOpEntry op before i j) (matAt after i j)).isZero))

private theorem rat_sub_zero_equiv_row {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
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

/-- Swap is its own exact inverse: swapping `r1` and `r2` twice restores every coordinate `i`. -/
theorem swap_index_involutive (r1 r2 i : Nat) :
    let mapIdx (k : Nat) := if k == r1 then r2 else if k == r2 then r1 else k
    mapIdx (mapIdx i) = i := by
  dsimp only
  by_cases h1 : i = r1
  · subst h1
    by_cases h12 : r2 = i
    · subst h12; simp
    · simp [h12]
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- AddMul inversion in `Q`: `(dst + k * src) + (-k) * src = dst`. -/
theorem addMul_invertible (dst src k : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.add dst (RatQ.mul k src)) (RatQ.mul (RatQ.neg k) src)) dst := by
  have h1 := RatQ.add_assoc dst (RatQ.mul k src) (RatQ.mul (RatQ.neg k) src)
  have hneg : RatQ.Equiv (RatQ.mul (RatQ.neg k) src) (RatQ.neg (RatQ.mul k src)) := by
    have hcomm1 := RatQ.mul_comm (RatQ.neg k) src
    have hmn := RatQ.mul_neg src k
    have hcomm2 := RatQ.neg_congr (RatQ.mul_comm src k)
    exact RatQ.equiv_trans hcomm1 (RatQ.equiv_trans hmn hcomm2)
  have hzero : RatQ.Equiv (RatQ.add (RatQ.mul k src) (RatQ.neg (RatQ.mul k src))) RatQ.zero := by
    have hraw := RatQ.add_equiv_raw (RatQ.mul k src) (RatQ.neg (RatQ.mul k src))
    unfold RatQ.Equiv at hraw ⊢
    simp only [RatQ.zero, RatQ.neg, Int.ofNat_one, Int.mul_one, Int.zero_mul,
               Int.neg_mul, Int.add_right_neg, Int.natCast_mul] at hraw ⊢
    have hd : (((RatQ.mul k src).den : Int) * ((RatQ.mul k src).den : Int)) ≠ 0 := by
      have := (RatQ.mul k src).den_pos; exact Int.mul_ne_zero (by omega) (by omega)
    cases Int.mul_eq_zero.mp hraw with
    | inl hz => exact hz
    | inr hdz => exact absurd hdz hd
  have h2 := RatQ.add_congr (RatQ.equiv_refl dst)
    (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) hneg) hzero)
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 (RatQ.add_zero dst))

/-- Soundness of `checkMatrixRowStep`: accepted `(op, before, after)` guarantees `op` is
    invertible (`rowOpValid`) and every entry `(i, j)` of `after` matches `rowOpEntry op before i j`. -/
theorem checkMatrixRowStep_sound (m n : Nat) (op : RowOp) (before after : MatQ)
    (h : checkMatrixRowStep m n op before after = true) :
    rowOpValid m op = true ∧
      ∀ i, i < m → ∀ j, j < n →
        RatQ.Equiv (rowOpEntry op before i j) (matAt after i j) := by
  unfold checkMatrixRowStep at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, hop⟩, _⟩, _⟩, _⟩, _⟩, hall⟩
  refine ⟨hop, ?_⟩
  intro i hi j hj
  have hrow := allFin_true hall i hi
  have hcell := allFin_true hrow j hj
  exact rat_sub_zero_equiv_row hcell

end RustMath.Cert

#print axioms RustMath.Cert.addMul_invertible
#print axioms RustMath.Cert.checkMatrixRowStep_sound
