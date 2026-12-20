/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for polynomial nonlinear-system solution certificates
  over Q[x_1, ..., x_m] (`NonlinearSystemQ`):
    Given polynomial equations `F_0(x) = 0, ..., F_{k-1}(x) = 0` in `m` variables
    and a list of distinct rational solution tuples `S = [p_0, ..., p_{r-1}] ⊂ Q^m`:
      1. Every polynomial has valid arity `m` and canonical coefficients.
      2. Every tuple `p ∈ S` has arity `m` and canonical entries.
      3. Every tuple `p ∈ S` satisfies EVERY equation `F_j(p) = 0` in `Q`.
      4. All listed solution tuples are pairwise distinct.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import MultivarDerivCert

namespace RustMath.Cert

/-- Checks that all tuples in `pts` are pairwise distinct. -/
def tuplesDistinct : List (List RatQ) → Bool
  | [] => true
  | p :: ps => (!ps.any (fun q => q == p)) && tuplesDistinct ps

/-- Checks that a list of solution tuples `sols` satisfies every polynomial equation in `eqs`. -/
def checkNonlinearSystem (m : Nat) (eqs : List MvPoly) (sols : List (List RatQ)) : Bool :=
  (m > 0) &&
  (!eqs.isEmpty) &&
  eqs.all (mvPolyValid m) &&
  sols.all (fun pt => pt.length == m && pt.all RatQ.isCanonical) &&
  tuplesDistinct sols &&
  sols.all (fun pt => eqs.all (fun f => (mvEval f pt).isZero))

private theorem rat_isZero_equiv_nl {a : RatQ} (h : a.isZero = true) : RatQ.Equiv a RatQ.zero := by
  unfold RatQ.isZero at h
  have hnum : a.num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv RatQ.zero
  simp [hnum]

/-- Soundness of `checkNonlinearSystem`: every accepted tuple `pt ∈ sols` satisfies
    `mvEval f pt = 0` for every polynomial equation `f ∈ eqs`. -/
theorem checkNonlinearSystem_sound (m : Nat) (eqs : List MvPoly) (sols : List (List RatQ))
    (h : checkNonlinearSystem m eqs sols = true) :
    tuplesDistinct sols = true ∧
      ∀ pt, pt ∈ sols → ∀ f, f ∈ eqs → RatQ.Equiv (mvEval f pt) RatQ.zero := by
  unfold checkNonlinearSystem at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨_, hdist⟩, hsat⟩
  refine ⟨hdist, ?_⟩
  intro pt hpt f hf
  exact rat_isZero_equiv_nl (hsat pt hpt f hf)

end RustMath.Cert

#print axioms RustMath.Cert.checkNonlinearSystem_sound
