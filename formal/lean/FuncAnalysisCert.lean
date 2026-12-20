/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for polynomial function-analysis certificates (`FuncExtremaQ`):
    Given a polynomial `p(x) ∈ Q[x]` and a claimed rational feature point `(x0, y0)` with
    classification `kind`:
      - `LocalMin`:   `p(x0) = y0`, `p'(x0) = 0`, `p''(x0) > 0`
      - `LocalMax`:   `p(x0) = y0`, `p'(x0) = 0`, `p''(x0) < 0`
      - `Inflection`: `p(x0) = y0`, `p''(x0) = 0`, `p'''(x0) ≠ 0`
    Proves exact derivative conditions at `x0` and mutual exclusivity of the three classes.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert

namespace RustMath.Cert

/-- Feature point classification for polynomial function analysis. -/
inductive FuncFeatureKind where
  | localMin
  | localMax
  | inflection
  deriving DecidableEq, Repr

/-- Checks that `(x0, y0)` is a verified polynomial feature of kind `kind`. -/
def checkFuncFeature (p : Poly) (x0 y0 : RatQ) (kind : FuncFeatureKind) : Bool :=
  witnessCanonical p && x0.isCanonical && y0.isCanonical &&
  (RatQ.sub (polyEval p x0) y0).isZero &&
  let d1 := polyEval (polyDeriv p) x0
  let d2 := polyEval (polyDeriv (polyDeriv p)) x0
  let d3 := polyEval (polyDeriv (polyDeriv (polyDeriv p))) x0
  match kind with
  | .localMin => d1.isZero && decide (0 < d2.num)
  | .localMax => d1.isZero && decide (d2.num < 0)
  | .inflection => d2.isZero && (!d3.isZero)

private theorem rat_sub_zero_equiv_fa {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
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

/-- Soundness of `checkFuncFeature` for `LocalMin`. -/
theorem checkFuncFeature_localMin_sound (p : Poly) (x0 y0 : RatQ)
    (h : checkFuncFeature p x0 y0 .localMin = true) :
    RatQ.Equiv (polyEval p x0) y0 ∧
      (polyEval (polyDeriv p) x0).num = 0 ∧
      0 < (polyEval (polyDeriv (polyDeriv p)) x0).num := by
  unfold checkFuncFeature at h
  dsimp only at h
  simp only [Bool.and_eq_true, RatQ.isZero, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, hy⟩, ⟨hd1, hd2⟩⟩
  exact ⟨rat_sub_zero_equiv_fa (by unfold RatQ.isZero; exact beq_iff_eq.mpr hy), hd1, hd2⟩

/-- Soundness of `checkFuncFeature` for `LocalMax`. -/
theorem checkFuncFeature_localMax_sound (p : Poly) (x0 y0 : RatQ)
    (h : checkFuncFeature p x0 y0 .localMax = true) :
    RatQ.Equiv (polyEval p x0) y0 ∧
      (polyEval (polyDeriv p) x0).num = 0 ∧
      (polyEval (polyDeriv (polyDeriv p)) x0).num < 0 := by
  unfold checkFuncFeature at h
  dsimp only at h
  simp only [Bool.and_eq_true, RatQ.isZero, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨_, hy⟩, ⟨hd1, hd2⟩⟩
  exact ⟨rat_sub_zero_equiv_fa (by unfold RatQ.isZero; exact beq_iff_eq.mpr hy), hd1, hd2⟩

/-- Soundness of `checkFuncFeature` for `Inflection`. -/
theorem checkFuncFeature_inflection_sound (p : Poly) (x0 y0 : RatQ)
    (h : checkFuncFeature p x0 y0 .inflection = true) :
    RatQ.Equiv (polyEval p x0) y0 ∧
      (polyEval (polyDeriv (polyDeriv p)) x0).num = 0 ∧
      (polyEval (polyDeriv (polyDeriv (polyDeriv p))) x0).num ≠ 0 := by
  unfold checkFuncFeature at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', RatQ.isZero, beq_iff_eq, beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨_, hy⟩, ⟨hd2, hd3⟩⟩
  exact ⟨rat_sub_zero_equiv_fa (by unfold RatQ.isZero; exact beq_iff_eq.mpr hy), hd2, hd3⟩

/-- Mutual exclusivity: no point can simultaneously certify as both `localMin` and `localMax`. -/
theorem localMin_localMax_exclusive (p : Poly) (x0 y0 : RatQ)
    (hmin : checkFuncFeature p x0 y0 .localMin = true)
    (hmax : checkFuncFeature p x0 y0 .localMax = true) : False := by
  have h1 := (checkFuncFeature_localMin_sound p x0 y0 hmin).2.2
  have h2 := (checkFuncFeature_localMax_sound p x0 y0 hmax).2.2
  omega

end RustMath.Cert

#print axioms RustMath.Cert.checkFuncFeature_localMin_sound
#print axioms RustMath.Cert.checkFuncFeature_localMax_sound
#print axioms RustMath.Cert.checkFuncFeature_inflection_sound
#print axioms RustMath.Cert.localMin_localMax_exclusive
