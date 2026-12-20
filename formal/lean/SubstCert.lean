/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for rational candidate-root substitution certificates (`SubstCheckQ`):
    Covers `Obligation::Substitution` (sound-only verification of listed roots):
      Given polynomial equation `lhs(x) = rhs(x)` over `Q[x]` and candidate roots `roots ⊂ Q`:
      verifies `lhs(r) = rhs(r)` for EVERY `r ∈ roots`.
    Note: explicitly a sound-only certificate (`Completeness::SoundOnly`); it certifies no
    extraneous roots in `roots` without claiming completeness of the root set.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Checks that every candidate `r ∈ roots` satisfies `lhs(r) = rhs(r)` in `Q`. -/
def checkSubstRoots (lhs rhs : Poly) (roots : List RatQ) : Bool :=
  witnessCanonical lhs && witnessCanonical rhs &&
  roots.all RatQ.isCanonical &&
  roots.all (fun r => (RatQ.sub (polyEval lhs r) (polyEval rhs r)).isZero)

private theorem rat_sub_zero_equiv_sub {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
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

/-- Soundness of `checkSubstRoots`: every listed root `r ∈ roots` satisfies `lhs(r) = rhs(r)`. -/
theorem checkSubstRoots_sound (lhs rhs : Poly) (roots : List RatQ)
    (h : checkSubstRoots lhs rhs roots = true) :
    ∀ r, r ∈ roots → RatQ.Equiv (polyEval lhs r) (polyEval rhs r) := by
  unfold checkSubstRoots at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨_, hsat⟩
  intro r hr
  exact rat_sub_zero_equiv_sub (hsat r hr)

end RustMath.Cert

#print axioms RustMath.Cert.checkSubstRoots_sound
