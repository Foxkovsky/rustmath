/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness and uniqueness proof for implicit-differentiation certificates
  over Q[x, y] (`ImplicitDerivQ`):
    Given a bivariate polynomial `F(x, y) ∈ Q[x, y]`, rational point `(x0, y0)`,
    and claimed slope `slope = dy/dx |_{(x0, y0)}`:
      1. Curve membership: `F(x0, y0) = 0`.
      2. Non-degeneracy: `F_y(x0, y0) ≠ 0`.
      3. Tangent relation: `F_x(x0, y0) + F_y(x0, y0) * slope = 0`.
      4. Uniqueness: any two accepted slopes at `(x0, y0)` are rationally equivalent.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import MultivarDerivCert

namespace RustMath.Cert

/-- Checks that `slope` is the exact implicit derivative `dy/dx` of `F(x, y) = 0` at `(x0, y0)`. -/
def checkImplicitDeriv (f : MvPoly) (x0 y0 slope : RatQ) : Bool :=
  mvPolyValid 2 f &&
  x0.isCanonical && y0.isCanonical && slope.isCanonical &&
  let pt := [x0, y0]
  let fVal := mvEval f pt
  let fxVal := mvEval (mvPartial 0 f) pt
  let fyVal := mvEval (mvPartial 1 f) pt
  fVal.isZero &&
  (!fyVal.isZero) &&
  (RatQ.add fxVal (RatQ.mul fyVal slope)).isZero

private theorem rat_zero_iff_equiv_zero {a : RatQ} (h : a.isZero = true) :
    RatQ.Equiv a RatQ.zero := by
  unfold RatQ.isZero at h
  have hnum : a.num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv RatQ.zero
  simp [hnum]

private theorem rat_nonzero_of_not_isZero {a : RatQ} (h : (!a.isZero) = true) :
    a.num ≠ 0 := by
  simp only [Bool.not_eq_true', RatQ.isZero, beq_eq_false_iff_ne] at h
  exact h

/-- Soundness of `checkImplicitDeriv`: accepted `(x0, y0, slope)` lies on `F = 0`,
    has nonzero `F_y(x0, y0)`, and satisfies `F_x(x0, y0) + F_y(x0, y0) * slope = 0`. -/
theorem checkImplicitDeriv_sound (f : MvPoly) (x0 y0 slope : RatQ)
    (h : checkImplicitDeriv f x0 y0 slope = true) :
    RatQ.Equiv (mvEval f [x0, y0]) RatQ.zero ∧
      (mvEval (mvPartial 1 f) [x0, y0]).num ≠ 0 ∧
      RatQ.Equiv
        (RatQ.add (mvEval (mvPartial 0 f) [x0, y0])
          (RatQ.mul (mvEval (mvPartial 1 f) [x0, y0]) slope))
        RatQ.zero := by
  unfold checkImplicitDeriv at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨_, ⟨hf, hfy⟩, htan⟩
  exact ⟨rat_zero_iff_equiv_zero hf, rat_nonzero_of_not_isZero hfy, rat_zero_iff_equiv_zero htan⟩

/-- Uniqueness of implicit slope: if `fy ≠ 0`, `fx + fy * s1 = 0`, and `fx + fy * s2 = 0`,
    then `s1` and `s2` are rationally equivalent (`s1 = s2` in `Q`). -/
theorem implicit_slope_unique (fx fy s1 s2 : RatQ)
    (hfy : fy.num ≠ 0)
    (h1 : RatQ.Equiv (RatQ.add fx (RatQ.mul fy s1)) RatQ.zero)
    (h2 : RatQ.Equiv (RatQ.add fx (RatQ.mul fy s2)) RatQ.zero) :
    RatQ.Equiv s1 s2 := by
  have heq1 := RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_equiv_raw fx (RatQ.mul fy s1))) h1
  have heq2 := RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_equiv_raw fx (RatQ.mul fy s2))) h2
  have hm1 := RatQ.mul_equiv_raw fy s1
  have hm2 := RatQ.mul_equiv_raw fy s2
  unfold RatQ.Equiv RatQ.zero at heq1 heq2
  unfold RatQ.Equiv at hm1 hm2 ⊢
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at heq1 heq2
  have hdn1 : (RatQ.mul fy s1).den ≠ 0 := Nat.ne_of_gt (RatQ.mul fy s1).den_pos
  have hdn2 : (RatQ.mul fy s2).den ≠ 0 := Nat.ne_of_gt (RatQ.mul fy s2).den_pos
  have hfx_d : (fx.den : Int) ≠ 0 := by have := fx.den_pos; omega
  have hfy_d : (fy.den : Int) ≠ 0 := by have := fy.den_pos; omega
  have hs1_d : (s1.den : Int) ≠ 0 := by have := s1.den_pos; omega
  have hs2_d : (s2.den : Int) ≠ 0 := by have := s2.den_pos; omega
  have h1' : fx.num * ((RatQ.mul fy s1).den : Int) + (RatQ.mul fy s1).num * (fx.den : Int) = 0 := heq1
  have h2' : fx.num * ((RatQ.mul fy s2).den : Int) + (RatQ.mul fy s2).num * (fx.den : Int) = 0 := heq2
  -- Eliminate `fx` by cross-multiplying by `fy.den * s1.den * s2.den`:
  have hp1 : fx.num * (fy.den : Int) * (s1.den : Int) + fy.num * s1.num * (fx.den : Int) = 0 := by
    have hmul : (fx.num * ((RatQ.mul fy s1).den : Int) + (RatQ.mul fy s1).num * (fx.den : Int)) *
        ((fy.den : Int) * (s1.den : Int)) = 0 := by rw [h1', Int.zero_mul]
    have hsub : (RatQ.mul fy s1).num * ((fy.den : Int) * (s1.den : Int)) =
        fy.num * s1.num * ((RatQ.mul fy s1).den : Int) := by
      simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hm1
    have hfact : (fx.num * (fy.den : Int) * (s1.den : Int) + fy.num * s1.num * (fx.den : Int)) *
        ((RatQ.mul fy s1).den : Int) = 0 := by
      have hre : (fx.num * ((RatQ.mul fy s1).den : Int) + (RatQ.mul fy s1).num * (fx.den : Int)) *
          ((fy.den : Int) * (s1.den : Int)) =
          (fx.num * (fy.den : Int) * (s1.den : Int)) * ((RatQ.mul fy s1).den : Int) +
          ((RatQ.mul fy s1).num * ((fy.den : Int) * (s1.den : Int))) * (fx.den : Int) := by
        rw [Int.add_mul]
        congr 1 <;> ac_rfl
      rw [hre, hsub] at hmul
      have hre2 : (fx.num * (fy.den : Int) * (s1.den : Int)) * ((RatQ.mul fy s1).den : Int) +
          (fy.num * s1.num * ((RatQ.mul fy s1).den : Int)) * (fx.den : Int) =
          (fx.num * (fy.den : Int) * (s1.den : Int) + fy.num * s1.num * (fx.den : Int)) *
          ((RatQ.mul fy s1).den : Int) := by
        rw [Int.add_mul]
        congr 1
        ac_rfl
      rw [← hre2]
      exact hmul
    cases Int.mul_eq_zero.mp hfact with
    | inl hz => exact hz
    | inr hdz => exact absurd (Int.ofNat_eq_zero.mp hdz) hdn1
  have hp2 : fx.num * (fy.den : Int) * (s2.den : Int) + fy.num * s2.num * (fx.den : Int) = 0 := by
    have hmul : (fx.num * ((RatQ.mul fy s2).den : Int) + (RatQ.mul fy s2).num * (fx.den : Int)) *
        ((fy.den : Int) * (s2.den : Int)) = 0 := by rw [h2', Int.zero_mul]
    have hsub : (RatQ.mul fy s2).num * ((fy.den : Int) * (s2.den : Int)) =
        fy.num * s2.num * ((RatQ.mul fy s2).den : Int) := by
      simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hm2
    have hfact : (fx.num * (fy.den : Int) * (s2.den : Int) + fy.num * s2.num * (fx.den : Int)) *
        ((RatQ.mul fy s2).den : Int) = 0 := by
      have hre : (fx.num * ((RatQ.mul fy s2).den : Int) + (RatQ.mul fy s2).num * (fx.den : Int)) *
          ((fy.den : Int) * (s2.den : Int)) =
          (fx.num * (fy.den : Int) * (s2.den : Int)) * ((RatQ.mul fy s2).den : Int) +
          ((RatQ.mul fy s2).num * ((fy.den : Int) * (s2.den : Int))) * (fx.den : Int) := by
        rw [Int.add_mul]
        congr 1 <;> ac_rfl
      rw [hre, hsub] at hmul
      have hre2 : (fx.num * (fy.den : Int) * (s2.den : Int)) * ((RatQ.mul fy s2).den : Int) +
          (fy.num * s2.num * ((RatQ.mul fy s2).den : Int)) * (fx.den : Int) =
          (fx.num * (fy.den : Int) * (s2.den : Int) + fy.num * s2.num * (fx.den : Int)) *
          ((RatQ.mul fy s2).den : Int) := by
        rw [Int.add_mul]
        congr 1
        ac_rfl
      rw [← hre2]
      exact hmul
    cases Int.mul_eq_zero.mp hfact with
    | inl hz => exact hz
    | inr hdz => exact absurd (Int.ofNat_eq_zero.mp hdz) hdn2
  have hcomb : (fy.num * (fx.den : Int)) * (s1.num * (s2.den : Int) - s2.num * (s1.den : Int)) = 0 := by
    have hA : (fx.num * (fy.den : Int) * (s1.den : Int) + fy.num * s1.num * (fx.den : Int)) * (s2.den : Int) = 0 := by
      rw [hp1, Int.zero_mul]
    have hB : (fx.num * (fy.den : Int) * (s2.den : Int) + fy.num * s2.num * (fx.den : Int)) * (s1.den : Int) = 0 := by
      rw [hp2, Int.zero_mul]
    have hdiff : (fx.num * (fy.den : Int) * (s1.den : Int) + fy.num * s1.num * (fx.den : Int)) * (s2.den : Int) -
        (fx.num * (fy.den : Int) * (s2.den : Int) + fy.num * s2.num * (fx.den : Int)) * (s1.den : Int) = 0 := by
      rw [hA, hB]; rfl
    have heq : (fx.num * (fy.den : Int) * (s1.den : Int) + fy.num * s1.num * (fx.den : Int)) * (s2.den : Int) -
        (fx.num * (fy.den : Int) * (s2.den : Int) + fy.num * s2.num * (fx.den : Int)) * (s1.den : Int) =
        (fy.num * (fx.den : Int)) * (s1.num * (s2.den : Int) - s2.num * (s1.den : Int)) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_sub]
      have ht1 : fx.num * (fy.den : Int) * (s1.den : Int) * (s2.den : Int) =
          fx.num * (fy.den : Int) * (s2.den : Int) * (s1.den : Int) := by ac_rfl
      have ht2 : fy.num * s1.num * (fx.den : Int) * (s2.den : Int) =
          fy.num * (fx.den : Int) * (s1.num * (s2.den : Int)) := by ac_rfl
      have ht3 : fy.num * s2.num * (fx.den : Int) * (s1.den : Int) =
          fy.num * (fx.den : Int) * (s2.num * (s1.den : Int)) := by ac_rfl
      omega
    rw [← heq]
    exact hdiff
  have hnz : fy.num * (fx.den : Int) ≠ 0 := Int.mul_ne_zero hfy hfx_d
  cases Int.mul_eq_zero.mp hcomb with
  | inl hz => exact absurd hz hnz
  | inr hd => omega

end RustMath.Cert

#print axioms RustMath.Cert.checkImplicitDeriv_sound
#print axioms RustMath.Cert.implicit_slope_unique
