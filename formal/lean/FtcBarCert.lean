/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for Fundamental Theorem of Calculus evaluation-bar certificates
  (`FtcBarQ`, covering `Obligation::FtcEvalBar`):
    Given polynomial integrand `p(x) ∈ Q[x]`, antiderivative `F(x) ∈ Q[x]`, bounds `a, b ∈ Q`,
    intermediate boundary evaluations `fa, fb ∈ Q`, and final value `total ∈ Q`:
      1. `polyDeriv F = p`
      2. `F(a) = fa` and `F(b) = fb`
      3. `fb - fa = total`
    Proves `F'(x) = p(x)` AND `F(b) - F(a) = total` with verified intermediate bar endpoints!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert

namespace RustMath.Cert

/-- Checks a complete FTC evaluation-bar transition `∫_a^b p dx = [F]_a^b = fb - fa = total`. -/
def checkFtcBar (p antideriv : Poly) (a b fa fb total : RatQ) : Bool :=
  witnessCanonical p && witnessCanonical antideriv &&
  a.isCanonical && b.isCanonical && fa.isCanonical && fb.isCanonical && total.isCanonical &&
  (polyDeriv antideriv == p) &&
  (RatQ.sub (polyEval antideriv a) fa).isZero &&
  (RatQ.sub (polyEval antideriv b) fb).isZero &&
  (RatQ.sub (RatQ.sub fb fa) total).isZero

private theorem rat_sub_zero_equiv_bar {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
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

/-- Soundness of `checkFtcBar`: accepted evaluation bar guarantees `F' = p`, exact endpoint
    values `F(a) = fa` and `F(b) = fb`, and `F(b) - F(a) = total`. -/
theorem checkFtcBar_sound (p antideriv : Poly) (a b fa fb total : RatQ)
    (h : checkFtcBar p antideriv a b fa fb total = true) :
    polyDeriv antideriv = p ∧
      RatQ.Equiv (polyEval antideriv a) fa ∧
      RatQ.Equiv (polyEval antideriv b) fb ∧
      RatQ.Equiv (RatQ.sub (polyEval antideriv b) (polyEval antideriv a)) total := by
  unfold checkFtcBar at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨_, hderiv⟩, hfa⟩, hfb⟩, htot⟩
  have hfa' := rat_sub_zero_equiv_bar hfa
  have hfb' := rat_sub_zero_equiv_bar hfb
  have htot' := rat_sub_zero_equiv_bar htot
  exact ⟨hderiv, hfa', hfb', RatQ.equiv_trans (RatQ.sub_congr hfb' hfa') htot'⟩

end RustMath.Cert

#print axioms RustMath.Cert.checkFtcBar_sound
