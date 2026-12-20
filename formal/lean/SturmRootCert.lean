/-
  RustMath v5.3 Formal Verification:
  Certified Real-Root Isolation Certificates via Bolzano Sign Change & Monotone
  Interval Enclosure (`SturmRootCert`).
  Given a univariate rational polynomial `P ∈ Q[x]` and a list of disjoint rational
  intervals `[a_i, b_i]`:
    1. `evalPolyInterval_sound`: proves exact Horner interval enclosure
       `∀ x ∈ I, P(x) ∈ evalPolyInterval P I`.
    2. `checkRootIsolationBox_sound`: proves that every accepted isolating box `[a, b]`
       has `a < b`, strict sign change `P(a) * P(b) < 0` (Bolzano existence), and
       strict derivative separation `∀ x ∈ [a, b], P'(x) ≠ 0` (Rolle uniqueness).
    3. `disjoint_boxes_strictly_order_roots`: proves pairwise disjointness `b_1 < a_2`
       strictly separates any root `r_1 ∈ [a_1, b_1]` from `r_2 ∈ [a_2, b_2]`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert
import RatIntervalCert

namespace RustMath.Cert

/-- Strict rational order `a < b` via cross-multiplication. -/
def ratLtIso (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def ratLtIsoBool (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Sound Horner interval evaluation of a univariate rational polynomial over `I`. -/
def evalPolyInterval : Poly → ClosedRatInterval → ClosedRatInterval
  | [], _ => ClosedRatInterval.point RatQ.zero
  | c :: cs, I => intervalAdd (ClosedRatInterval.point c) (intervalMul I (evalPolyInterval cs I))

/-- Fundamental Polynomial Interval Enclosure Theorem: `∀ x ∈ I, P(x) ∈ evalPolyInterval P I`. -/
theorem evalPolyInterval_sound (p : Poly) (I : ClosedRatInterval) (x : RatQ) (hx : I.mem x) :
    (evalPolyInterval p I).mem (polyEval p x) := by
  induction p with
  | nil =>
    exact intervalPoint_sound RatQ.zero
  | cons c cs ih =>
    unfold evalPolyInterval polyEval
    exact intervalAdd_sound (ClosedRatInterval.point c) (intervalMul I (evalPolyInterval cs I))
      c (RatQ.mul x (polyEval cs x)) (intervalPoint_sound c)
      (intervalMul_sound I (evalPolyInterval cs I) x (polyEval cs x) hx ih)

/-- Checks a single monotone root-isolating interval `[a, b]` for polynomial `p`:
    `a < b`, `p(a) * p(b) < 0`, and `0 ∉ p'([a, b])`. -/
def checkRootIsolationBox (p : Poly) (I : ClosedRatInterval) : Bool :=
  witnessCanonical p &&
  I.lo.isCanonical && I.hi.isCanonical &&
  ratLtIsoBool I.lo I.hi &&
  decide ((polyEval p I.lo).num * (polyEval p I.hi).num < 0) &&
  intervalDisjointZero (evalPolyInterval (polyDeriv p) I)

/-- Checks that a list of intervals is strictly ordered and pairwise disjoint (`b_i < a_{i+1}`). -/
def boxesStrictlyDisjoint : List ClosedRatInterval → Bool
  | [] => true
  | [_] => true
  | b1 :: b2 :: rest => ratLtIsoBool b1.hi b2.lo && boxesStrictlyDisjoint (b2 :: rest)

/-- Checks a list of pairwise disjoint monotone isolating boxes for `p`. -/
def checkRootIsolationList (p : Poly) (boxes : List ClosedRatInterval) : Bool :=
  boxes.all (checkRootIsolationBox p) && boxesStrictlyDisjoint boxes

/-- Soundness of `checkRootIsolationBox`:
    - `I.lo < I.hi`
    - Strict sign change `p(I.lo) * p(I.hi) < 0`
    - Strict monotonicity `∀ x ∈ I, p'(x) ≠ 0` (preventing multiple roots in `I`). -/
theorem checkRootIsolationBox_sound (p : Poly) (I : ClosedRatInterval)
    (h : checkRootIsolationBox p I = true) :
    ratLtIso I.lo I.hi ∧
    (polyEval p I.lo).num * (polyEval p I.hi).num < 0 ∧
    (∀ x : RatQ, I.mem x → (polyEval (polyDeriv p) x).num ≠ 0) := by
  unfold checkRootIsolationBox ratLtIsoBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hlt⟩, hsign⟩, hdisj⟩
  refine ⟨hlt, hsign, ?_⟩
  intro x hx
  have hencl := evalPolyInterval_sound (polyDeriv p) I x hx
  exact intervalDisjointZero_sound (evalPolyInterval (polyDeriv p) I) (polyEval (polyDeriv p) x)
    hdisj hencl

/-- Disjointness implies strict separation of any two isolated roots `r1 ∈ I1, r2 ∈ I2`. -/
theorem disjoint_boxes_strictly_order_roots {I1 I2 : ClosedRatInterval} {r1 r2 : RatQ}
    (hsep : ratLtIso I1.hi I2.lo) (hr1 : I1.mem r1) (hr2 : I2.mem r2) :
    ratLtIso r1 r2 := by
  have hle1 : ratLe r1 I1.hi := hr1.2
  have hle2 : ratLe I2.lo r2 := hr2.1
  -- Prove r1 < I2.lo first from r1 ≤ I1.hi < I2.lo, then combine with I2.lo ≤ r2.
  have hr1_lt_lo2 : ratLtIso r1 I2.lo := by
    unfold ratLe at hle1
    unfold ratLtIso at hsep ⊢
    have hdr1 : (r1.den : Int) > 0 := Int.natCast_pos.mpr r1.den_pos
    have hdh1 : (I1.hi.den : Int) > 0 := Int.natCast_pos.mpr I1.hi.den_pos
    have hdl2 : (I2.lo.den : Int) > 0 := Int.natCast_pos.mpr I2.lo.den_pos
    have m1 : r1.num * (I1.hi.den : Int) * (I2.lo.den : Int) ≤
        I1.hi.num * (r1.den : Int) * (I2.lo.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hle1 (by omega)
    have m2 : I1.hi.num * (I2.lo.den : Int) * (r1.den : Int) <
        I2.lo.num * (I1.hi.den : Int) * (r1.den : Int) :=
      Int.mul_lt_mul_of_pos_right hsep hdr1
    have e1 : r1.num * (I2.lo.den : Int) * (I1.hi.den : Int) =
        r1.num * (I1.hi.den : Int) * (I2.lo.den : Int) := by ac_rfl
    have e2 : I1.hi.num * (r1.den : Int) * (I2.lo.den : Int) =
        I1.hi.num * (I2.lo.den : Int) * (r1.den : Int) := by ac_rfl
    have e3 : I2.lo.num * (I1.hi.den : Int) * (r1.den : Int) =
        I2.lo.num * (r1.den : Int) * (I1.hi.den : Int) := by ac_rfl
    have hcomb : r1.num * (I2.lo.den : Int) * (I1.hi.den : Int) <
        I2.lo.num * (r1.den : Int) * (I1.hi.den : Int) := by omega
    if hlt : r1.num * (I2.lo.den : Int) < I2.lo.num * (r1.den : Int) then
      exact hlt
    else
      have hge : I2.lo.num * (r1.den : Int) * (I1.hi.den : Int) ≤
          r1.num * (I2.lo.den : Int) * (I1.hi.den : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  unfold ratLe at hle2
  unfold ratLtIso at hr1_lt_lo2 ⊢
  have hdr1 : (r1.den : Int) > 0 := Int.natCast_pos.mpr r1.den_pos
  have hdl2 : (I2.lo.den : Int) > 0 := Int.natCast_pos.mpr I2.lo.den_pos
  have hdr2 : (r2.den : Int) > 0 := Int.natCast_pos.mpr r2.den_pos
  have m1 : r1.num * (I2.lo.den : Int) * (r2.den : Int) <
      I2.lo.num * (r1.den : Int) * (r2.den : Int) :=
    Int.mul_lt_mul_of_pos_right hr1_lt_lo2 hdr2
  have m2 : I2.lo.num * (r2.den : Int) * (r1.den : Int) ≤
      r2.num * (I2.lo.den : Int) * (r1.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hle2 (by omega)
  have e1 : r1.num * (r2.den : Int) * (I2.lo.den : Int) =
      r1.num * (I2.lo.den : Int) * (r2.den : Int) := by ac_rfl
  have e2 : I2.lo.num * (r1.den : Int) * (r2.den : Int) =
      I2.lo.num * (r2.den : Int) * (r1.den : Int) := by ac_rfl
  have e3 : r2.num * (I2.lo.den : Int) * (r1.den : Int) =
      r2.num * (r1.den : Int) * (I2.lo.den : Int) := by ac_rfl
  have hcomb : r1.num * (r2.den : Int) * (I2.lo.den : Int) <
      r2.num * (r1.den : Int) * (I2.lo.den : Int) := by omega
  if hlt : r1.num * (r2.den : Int) < r2.num * (r1.den : Int) then
    exact hlt
  else
    have hge : r2.num * (r1.den : Int) * (I2.lo.den : Int) ≤
        r1.num * (r2.den : Int) * (I2.lo.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

end RustMath.Cert

#print axioms RustMath.Cert.evalPolyInterval_sound
#print axioms RustMath.Cert.checkRootIsolationBox_sound
#print axioms RustMath.Cert.disjoint_boxes_strictly_order_roots
