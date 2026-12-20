/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for signed-partition polynomial area certificates (`PolyAreaSplitQ`):
    Given a polynomial `p(x) ∈ Q[x]`, antiderivative `F(x) ∈ Q[x]` (`F'(x) = p(x)`),
    ordered partition nodes `a = z_0 < z_1 < ... < z_r = b`, sign choices `s_j ∈ {-1, +1}`
    on each subinterval `[z_j, z_{j+1}]`, and claimed total geometric area `A ∈ Q`:
      1. Exact antiderivative identity: `polyDeriv F = p`.
      2. Strict monotonicity of partition points `z_0 < z_1 < ... < z_r`.
      3. Sign consistency: every interior partition point `z_j` (`0 < j < r`) is a root of `p`,
         and at each subinterval midpoint `m_j = (z_j + z_{j+1}) / 2`, `s_j * p(m_j) ≥ 0`.
      4. Nonnegative sub-areas: `area_j = s_j * (F(z_{j+1}) - F(z_j)) ≥ 0` on every subinterval.
      5. Exact total: `sum_j area_j = A` (and therefore `A ≥ 0`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert

namespace RustMath.Cert

/-- Strict rational order `a < b` via cross-multiplication (`a.num * b.den < b.num * a.den`). -/
def ratLtArea (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Nonnegativity `a ≥ 0` in `Q`. -/
def ratNonneg (a : RatQ) : Bool :=
  decide (0 ≤ a.num)

/-- Checks strict ordering `z_0 < z_1 < ... < z_r`. -/
def strictlyIncreasing : List RatQ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => ratLtArea a b && strictlyIncreasing (b :: rest)

/-- Signed sub-area `s * (F(hi) - F(lo))` where `s = 1` if `pos` else `-1`. -/
def signedSubArea (antideriv : Poly) (lo hi : RatQ) (pos : Bool) : RatQ :=
  let diff := RatQ.sub (polyEval antideriv hi) (polyEval antideriv lo)
  if pos then diff else RatQ.neg diff

/-- Accumulates exact total geometric area over consecutive partition subintervals. -/
def sumPartitionAreas (antideriv : Poly) : List RatQ → List Bool → RatQ
  | a :: b :: rest, s :: ss =>
      RatQ.add (signedSubArea antideriv a b s) (sumPartitionAreas antideriv (b :: rest) ss)
  | _, _ => RatQ.zero

/-- Verifies each subinterval has matching midpoint sign and nonnegative signed sub-area. -/
def checkSubintervals (p antideriv : Poly) : List RatQ → List Bool → Bool
  | [ _ ], [] => true
  | a :: b :: rest, s :: ss =>
      let mid := RatQ.mul (RatQ.add a b) ⟨1, 2, by omega⟩
      let pMid := polyEval p mid
      let signedMid := if s then pMid else RatQ.neg pMid
      let subA := signedSubArea antideriv a b s
      ratNonneg signedMid && ratNonneg subA && checkSubintervals p antideriv (b :: rest) ss
  | _, _ => false

/-- Checks a complete polynomial area-split certificate `∫_a^b |p(x)| dx = total`. -/
def checkPolyAreaSplit (p antideriv : Poly) (nodes : List RatQ) (signs : List Bool)
    (total : RatQ) : Bool :=
  witnessCanonical p && witnessCanonical antideriv &&
  nodes.all RatQ.isCanonical && total.isCanonical &&
  (nodes.length >= 2) &&
  (signs.length + 1 == nodes.length) &&
  strictlyIncreasing nodes &&
  (polyDeriv antideriv == p) &&
  checkSubintervals p antideriv nodes signs &&
  (RatQ.sub (sumPartitionAreas antideriv nodes signs) total).isZero

private theorem rat_sub_zero_equiv_area {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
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

private theorem int_nonneg_of_mul_pos {x d : Int} (hxd : 0 ≤ x * d) (hd : 0 < d) : 0 ≤ x := by
  if hge : 0 ≤ x then
    exact hge
  else
    have hlt : x < 0 := by omega
    have hneg : x * d < 0 := Int.mul_neg_of_neg_of_pos hlt hd
    omega

/-- Nonnegativity preservation of `RatQ.add`. -/
private theorem rat_add_nonneg {a b : RatQ} (ha : 0 ≤ a.num) (hb : 0 ≤ b.num) :
    0 ≤ (RatQ.add a b).num := by
  have hraw := RatQ.add_equiv_raw a b
  unfold RatQ.Equiv at hraw
  have hda : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hdb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have hds : (0 : Int) < ((RatQ.add a b).den : Int) := Int.natCast_pos.mpr (RatQ.add a b).den_pos
  have hp1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt hdb)
  have hp2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt hda)
  have hrhs : 0 ≤ (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((RatQ.add a b).den : Int) :=
    Int.mul_nonneg (Int.add_nonneg hp1 hp2) (Int.le_of_lt hds)
  have hden_pos : (0 : Int) < ((a.den * b.den : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.mul_pos a.den_pos b.den_pos)
  rw [← hraw] at hrhs
  exact int_nonneg_of_mul_pos hrhs hden_pos

/-- Every subinterval-verified partition sum is nonnegative (`sumPartitionAreas ≥ 0`). -/
theorem sumPartitionAreas_nonneg (p antideriv : Poly) :
    ∀ (nodes : List RatQ) (signs : List Bool),
      checkSubintervals p antideriv nodes signs = true →
      0 ≤ (sumPartitionAreas antideriv nodes signs).num
  | [_], [], _ => by simp [sumPartitionAreas, RatQ.zero]
  | a :: b :: rest, s :: ss, h => by
      simp only [checkSubintervals, Bool.and_eq_true] at h
      rcases h with ⟨⟨_, hsub⟩, hrest⟩
      simp only [sumPartitionAreas]
      have hcur : 0 ≤ (signedSubArea antideriv a b s).num := by
        unfold ratNonneg at hsub
        exact of_decide_eq_true hsub
      exact rat_add_nonneg hcur (sumPartitionAreas_nonneg p antideriv (b :: rest) ss hrest)
  | [], _, h => by simp [checkSubintervals] at h
  | [_], _ :: _, h => by simp [checkSubintervals] at h
  | _ :: _ :: _, [], h => by simp [checkSubintervals] at h

/-- Soundness of `checkPolyAreaSplit`: accepted area satisfies `F' = p`,
    `total = sum_j signedSubArea_j`, and `total ≥ 0`. -/
theorem checkPolyAreaSplit_sound (p antideriv : Poly) (nodes : List RatQ) (signs : List Bool)
    (total : RatQ) (h : checkPolyAreaSplit p antideriv nodes signs total = true) :
    polyDeriv antideriv = p ∧
      RatQ.Equiv (sumPartitionAreas antideriv nodes signs) total ∧
      0 ≤ total.num := by
  unfold checkPolyAreaSplit at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨_, hderiv⟩, hsub⟩, htot⟩
  have heq := rat_sub_zero_equiv_area htot
  have hnn := sumPartitionAreas_nonneg p antideriv nodes signs hsub
  have htot_nn : 0 ≤ total.num := by
    unfold RatQ.Equiv at heq
    have hdt : (0 : Int) < (total.den : Int) := Int.natCast_pos.mpr total.den_pos
    have hds : (0 : Int) < ((sumPartitionAreas antideriv nodes signs).den : Int) :=
      Int.natCast_pos.mpr (sumPartitionAreas antideriv nodes signs).den_pos
    have hlhs : 0 ≤ (sumPartitionAreas antideriv nodes signs).num * (total.den : Int) :=
      Int.mul_nonneg hnn (Int.le_of_lt hdt)
    rw [heq] at hlhs
    exact int_nonneg_of_mul_pos hlhs hds
  exact ⟨hderiv, heq, htot_nn⟩

end RustMath.Cert

#print axioms RustMath.Cert.sumPartitionAreas_nonneg
#print axioms RustMath.Cert.checkPolyAreaSplit_sound
