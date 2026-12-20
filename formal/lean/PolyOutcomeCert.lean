/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for polynomial identity and contradiction certificates (`PolyOutcomeQ`):
    Covers `Obligation::IdentityProof` and `Obligation::NoSolutionProof` over `Q[x]`:
      1. `IdentityProof`: `L(x) - R(x) = 0` identically in `Q[x]` ⇒ `∀ x ∈ Q, L(x) = R(x)`.
      2. `NoSolutionProof`: `L(x) - R(x) = c` for a nonzero constant `c ∈ Q` ⇒ `∀ x ∈ Q, L(x) ≠ R(x)`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Outcome kind for a degenerate polynomial equation `lhs(x) = rhs(x)`. -/
inductive PolyOutcomeKind where
  | identity
  | noSolution
  deriving DecidableEq, Repr

/-- Checks `lhs(x) = rhs(x)` as either an unconditional identity or contradiction over `Q`. -/
def checkPolyOutcome (lhs rhs : Poly) (kind : PolyOutcomeKind) : Bool :=
  witnessCanonical lhs && witnessCanonical rhs &&
  let diff := polyTrim (polySub lhs rhs)
  match kind with
  | .identity => diff.isEmpty
  | .noSolution =>
      match diff with
      | [c] => !c.isZero
      | _ => false

private theorem rat_sub_zero_iff_equiv {a b : RatQ} :
    RatQ.Equiv (RatQ.sub a b) RatQ.zero ↔ RatQ.Equiv a b := by
  have hraw := RatQ.add_equiv_raw a (RatQ.neg b)
  unfold RatQ.sub RatQ.Equiv at hraw ⊢
  unfold RatQ.zero
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.natCast_mul] at hraw ⊢
  have hda : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hdb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hds : ((RatQ.add a (RatQ.neg b)).den : Int) ≠ 0 := by
    have := (RatQ.add a (RatQ.neg b)).den_pos; omega
  have hneg_num : (RatQ.neg b).num = -b.num := rfl
  have hneg_den : (RatQ.neg b).den = b.den := rfl
  rw [hneg_num, hneg_den, Int.neg_mul] at hraw
  constructor
  · intro hz
    rw [hz, Int.zero_mul] at hraw
    cases Int.mul_eq_zero.mp hraw.symm with
    | inl h => omega
    | inr h => exact absurd h hds
  · intro heq
    have hsum : a.num * (b.den : Int) + -(b.num * (a.den : Int)) = 0 := by omega
    rw [hsum, Int.zero_mul] at hraw
    cases Int.mul_eq_zero.mp hraw with
    | inl hz => exact hz
    | inr hd => exact absurd hd (Int.mul_ne_zero hda hdb)

/-- Soundness of `checkPolyOutcome`:
    - `identity`: `∀ x ∈ Q, lhs(x) = rhs(x)`
    - `noSolution`: `∀ x ∈ Q, ¬(lhs(x) = rhs(x))` -/
theorem checkPolyOutcome_sound (lhs rhs : Poly) (kind : PolyOutcomeKind)
    (h : checkPolyOutcome lhs rhs kind = true) :
    match kind with
    | .identity => ∀ x : RatQ, RatQ.Equiv (polyEval lhs x) (polyEval rhs x)
    | .noSolution => ∀ x : RatQ, ¬ RatQ.Equiv (polyEval lhs x) (polyEval rhs x) := by
  unfold checkPolyOutcome at h
  dsimp only at h
  cases kind
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨_, hdiff⟩
    intro x
    have h0 : RatQ.Equiv (RatQ.sub (polyEval lhs x) (polyEval rhs x)) RatQ.zero := by
      have h1 := RatQ.equiv_symm (polyEval_sub lhs rhs x)
      have h2 := RatQ.equiv_symm (polyEval_trim (polySub lhs rhs) x)
      have h3 := RatQ.equiv_trans h1 h2
      rw [hdiff] at h3
      exact h3
    exact rat_sub_zero_iff_equiv.mp h0
  · simp only [Bool.and_eq_true] at h
    rcases h with ⟨_, hcase⟩
    intro x heq
    have h0 : RatQ.Equiv (RatQ.sub (polyEval lhs x) (polyEval rhs x)) RatQ.zero :=
      rat_sub_zero_iff_equiv.mpr heq
    have h1 : RatQ.Equiv (polyEval (polyTrim (polySub lhs rhs)) x) RatQ.zero :=
      RatQ.equiv_trans (polyEval_trim _ x) (RatQ.equiv_trans (polyEval_sub lhs rhs x) h0)
    cases htr : polyTrim (polySub lhs rhs) with
    | nil => rw [htr] at hcase; cases hcase
    | cons c rest =>
        cases rest with
        | nil =>
            rw [htr] at hcase h1
            simp only [Bool.not_eq_true', RatQ.isZero, beq_eq_false_iff_ne] at hcase
            simp only [polyEval] at h1
            have hc : RatQ.Equiv c RatQ.zero :=
              RatQ.equiv_trans
                (RatQ.equiv_symm (RatQ.add_zero c))
                (RatQ.equiv_trans
                  (RatQ.add_congr (RatQ.equiv_refl c) (RatQ.equiv_symm (RatQ.mul_zero x)))
                  h1)
            unfold RatQ.Equiv RatQ.zero at hc
            simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at hc
            exact hcase hc
        | cons _ _ => rw [htr] at hcase; cases hcase

end RustMath.Cert

#print axioms RustMath.Cert.checkPolyOutcome_sound
