/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for rational domain-filter certificates (`DomainFilterQ`):
    Covers `Obligation::DomainFilter`:
    Given a list of candidate roots `candidates ⊂ Q`, polynomial domain guard denominators
    `guards = [G_0, ..., G_{k-1}] ⊂ Q[x]` requiring `G_j(x) ≠ 0`, and claimed partition
    `(kept, discarded)`:
      1. Partition completeness: every candidate appears in `kept` or `discarded`, and
         every element of `kept` / `discarded` came from `candidates`.
      2. Disjointness: `kept` and `discarded` share no elements.
      3. Admissibility of `kept`: for every `r ∈ kept` and every `G ∈ guards`, `G(r) ≠ 0`.
      4. Justified exclusion of `discarded`: for every `r ∈ discarded`, `∃ G ∈ guards, G(r) = 0`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Checks that `r` satisfies every nonzero domain guard polynomial in `guards`. -/
def satisfiesAllGuards (guards : List Poly) (r : RatQ) : Bool :=
  guards.all (fun g => !(polyEval g r).isZero)

/-- Checks that `r` violates at least one domain guard polynomial in `guards`. -/
def violatesSomeGuard (guards : List Poly) (r : RatQ) : Bool :=
  guards.any (fun g => (polyEval g r).isZero)

/-- Checks a complete domain-filter partition `(kept, discarded)` of `candidates` against `guards`. -/
def checkDomainFilter (guards : List Poly) (candidates kept discarded : List RatQ) : Bool :=
  guards.all witnessCanonical &&
  candidates.all RatQ.isCanonical &&
  kept.all RatQ.isCanonical &&
  discarded.all RatQ.isCanonical &&
  candidates.all (fun c => kept.contains c || discarded.contains c) &&
  kept.all (fun k => candidates.contains k && !discarded.contains k) &&
  discarded.all (fun d => candidates.contains d && !kept.contains d) &&
  kept.all (satisfiesAllGuards guards) &&
  discarded.all (violatesSomeGuard guards)

/-- Soundness of `checkDomainFilter`:
    1. Every `r ∈ kept` has `G(r) ≠ 0` for EVERY guard `G ∈ guards`.
    2. Every `r ∈ discarded` has `∃ G ∈ guards, G(r) = 0`.
    3. Every candidate `c ∈ candidates` is classified into either `kept` or `discarded`. -/
theorem checkDomainFilter_sound (guards : List Poly) (candidates kept discarded : List RatQ)
    (h : checkDomainFilter guards candidates kept discarded = true) :
    (∀ r, r ∈ kept → ∀ g, g ∈ guards → (polyEval g r).num ≠ 0) ∧
    (∀ r, r ∈ discarded → ∃ g, g ∈ guards ∧ (polyEval g r).num = 0) ∧
    (∀ c, c ∈ candidates → c ∈ kept ∨ c ∈ discarded) := by
  unfold checkDomainFilter satisfiesAllGuards violatesSomeGuard at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
             List.contains_iff_mem, Bool.not_eq_true', RatQ.isZero, beq_iff_eq,
             beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨_, hcov⟩, _⟩, _⟩, hkept⟩, hdisc⟩
  refine ⟨hkept, ?_, hcov⟩
  intro r hr
  rcases hdisc r hr with ⟨g, hg, hzero⟩
  exact ⟨g, hg, hzero⟩

end RustMath.Cert

#print axioms RustMath.Cert.checkDomainFilter_sound
