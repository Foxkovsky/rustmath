/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for exact rational-function limit certificates (`RatLimitQ`):
    1. Finite point limit `lim_{x -> x0} N(x) / D(x) = L` via exact `(x - x0)^m` cancellation:
         - `N(x) = (x - x0)^m * N1(x)` and `D(x) = (x - x0)^m * D1(x)` identically in `Q[x]`
         - `D1(x0) ≠ 0` and `N1(x0) = L * D1(x0)`
         - Proves that for EVERY `x ∈ Q` with `x ≠ x0`,
           `N(x) * D1(x) = D(x) * N1(x)` (algebraic ratio equality off `x0`),
           and at `x = x0`, the reduced ratio equals `L`!
    2. Limit at infinity `lim_{x -> ±inf} N(x) / D(x) = L`:
         - Nonzero denominator `D ≠ 0`
         - If `deg(N) < deg(D)`: `L = 0`
         - If `deg(N) = deg(D)`: `lead(N) = L * lead(D)`
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Computes `(x - x0)^m` as a canonical polynomial in `Q[x]`. -/
def linearFactorPow (x0 : RatQ) (m : Nat) : Poly :=
  polyPow [RatQ.neg x0, RatQ.one] m

/-- Checks finite rational-function limit `lim_{x -> x0} N(x) / D(x) = limit`
    with exact cancellation multiplicity `m` and reduced factors `n1, d1`. -/
def checkRatLimitFinite (num den n1 d1 : Poly) (x0 limit : RatQ) (m : Nat) : Bool :=
  witnessCanonical num && witnessCanonical den &&
  witnessCanonical n1 && witnessCanonical d1 &&
  x0.isCanonical && limit.isCanonical &&
  let fac := linearFactorPow x0 m
  (polyTrim (polyMul fac n1) == num) &&
  (polyTrim (polyMul fac d1) == den) &&
  (!(polyEval d1 x0).isZero) &&
  (RatQ.sub (polyEval n1 x0) (RatQ.mul limit (polyEval d1 x0))).isZero

/-- Leading coefficient of a canonical polynomial (`RatQ.zero` for `[]`). -/
def polyLead (p : Poly) : RatQ :=
  match p.getLast? with
  | some c => c
  | none => RatQ.zero

/-- Checks limit at infinity `lim_{x -> ±inf} N(x) / D(x) = limit` for polynomials `N, D ∈ Q[x]`. -/
def checkRatLimitInf (num den : Poly) (limit : RatQ) : Bool :=
  witnessCanonical num && witnessCanonical den && limit.isCanonical &&
  (!den.isEmpty) &&
  if num.length < den.length then
    limit.isZero
  else if num.length == den.length then
    (RatQ.sub (polyLead num) (RatQ.mul limit (polyLead den))).isZero
  else
    false

private theorem rat_sub_zero_equiv_lim {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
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

/-- Soundness of `checkRatLimitFinite`:
    1. For every `x ∈ Q`, `N(x) * D1(x) = D(x) * N1(x)` (exact rational equivalence off `x0`).
    2. `D1(x0) ≠ 0` and `N1(x0) = limit * D1(x0)`. -/
theorem checkRatLimitFinite_sound (num den n1 d1 : Poly) (x0 limit : RatQ) (m : Nat)
    (h : checkRatLimitFinite num den n1 d1 x0 limit m = true) :
    (∀ x : RatQ,
      RatQ.Equiv (RatQ.mul (polyEval num x) (polyEval d1 x))
        (RatQ.mul (polyEval den x) (polyEval n1 x))) ∧
      (polyEval d1 x0).num ≠ 0 ∧
      RatQ.Equiv (polyEval n1 x0) (RatQ.mul limit (polyEval d1 x0)) := by
  unfold checkRatLimitFinite at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', RatQ.isZero, beq_eq_false_iff_ne] at h
  rcases h with ⟨_, ⟨⟨⟨hn, hd⟩, hnz⟩, hlim⟩⟩
  refine ⟨?_, hnz, rat_sub_zero_equiv_lim (by unfold RatQ.isZero; exact beq_iff_eq.mpr hlim)⟩
  intro x
  rw [← hn, ← hd]
  let f := polyEval (linearFactorPow x0 m) x
  let a := polyEval n1 x
  let b := polyEval d1 x
  have hL : RatQ.Equiv (polyEval (polyTrim (polyMul (linearFactorPow x0 m) n1)) x) (RatQ.mul f a) :=
    RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul _ _ x)
  have hR : RatQ.Equiv (polyEval (polyTrim (polyMul (linearFactorPow x0 m) d1)) x) (RatQ.mul f b) :=
    RatQ.equiv_trans (polyEval_trim _ x) (polyEval_mul _ _ x)
  have h1 := RatQ.mul_congr hL (RatQ.equiv_refl b)
  have h2 := RatQ.mul_congr hR (RatQ.equiv_refl a)
  have hmid : RatQ.Equiv (RatQ.mul (RatQ.mul f a) b) (RatQ.mul (RatQ.mul f b) a) := by
    have ha1 := RatQ.mul_assoc f a b
    have ha2 := RatQ.mul_congr (RatQ.equiv_refl f) (RatQ.mul_comm a b)
    have ha3 := RatQ.equiv_symm (RatQ.mul_assoc f b a)
    exact RatQ.equiv_trans ha1 (RatQ.equiv_trans ha2 ha3)
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans hmid (RatQ.equiv_symm h2))

/-- Soundness of `checkRatLimitInf`: nonzero denominator, degree `deg(N) ≤ deg(D)`,
    and exact leading-term limit law. -/
theorem checkRatLimitInf_sound (num den : Poly) (limit : RatQ)
    (h : checkRatLimitInf num den limit = true) :
    den ≠ [] ∧
      ((num.length < den.length ∧ limit.num = 0) ∨
       (num.length = den.length ∧ RatQ.Equiv (polyLead num) (RatQ.mul limit (polyLead den)))) := by
  unfold checkRatLimitInf at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  rcases h with ⟨⟨_, hne⟩, hcond⟩
  refine ⟨hne, ?_⟩
  split at hcond
  · rename_i hlt
    left
    unfold RatQ.isZero at hcond
    exact ⟨hlt, beq_iff_eq.mp hcond⟩
  · split at hcond
    · rename_i _ heq
      right
      exact ⟨beq_iff_eq.mp heq, rat_sub_zero_equiv_lim hcond⟩
    · cases hcond

end RustMath.Cert

#print axioms RustMath.Cert.checkRatLimitFinite_sound
#print axioms RustMath.Cert.checkRatLimitInf_sound
