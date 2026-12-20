/-
  RustMath v5.3 Formal Verification:
  Domain & Constraint Lattice Soundness Model (`DomainLatticeCert`).
  Formalizes polynomial domain guards (`p(x) ≠ 0`, `p(x) ≥ 0`, `p(x) > 0`),
  proves conjunction monotonicity, pole-exclusion preservation under equivalent
  rewrites, real-domain `log`/`sqrt` guard entailment, and a decidable domain
  subsumption checker preventing lost-exclusion soundness bugs (such as
  dropping `x ≠ 0` when cancelling `x/x = 1`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Atomic real-domain restriction on a rational polynomial `p(x)`. -/
inductive DomAtom where
  | neqZero (p : Poly)
  | geZero (p : Poly)
  | gtZero (p : Poly)
deriving DecidableEq, Repr

/-- Semantic satisfaction of a single domain restriction at `x ∈ Q`. -/
def DomAtom.holds (a : DomAtom) (x : RatQ) : Prop :=
  match a with
  | .neqZero p => (polyEval p x).num ≠ 0
  | .geZero p => 0 ≤ (polyEval p x).num
  | .gtZero p => 0 < (polyEval p x).num

/-- Semantic satisfaction of a finite conjunction of domain restrictions. -/
def domSatisfies (D : List DomAtom) (x : RatQ) : Prop :=
  ∀ a, a ∈ D → a.holds x

/-- Conjunction monotonicity: concatenating restriction lists intersects admissible domains. -/
theorem domConjoin_iff (d1 d2 : List DomAtom) (x : RatQ) :
    domSatisfies (d1 ++ d2) x ↔ domSatisfies d1 x ∧ domSatisfies d2 x := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left d2 ha),
           fun a ha => h a (List.mem_append_right d1 ha)⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact h1 a ha1
    · exact h2 a ha2

/-- Antitonicity: adding restrictions can only shrink the admissible domain. -/
theorem domSubset_antitone {d1 d2 : List DomAtom} (hsub : ∀ a, a ∈ d1 → a ∈ d2) (x : RatQ) :
    domSatisfies d2 x → domSatisfies d1 x :=
  fun h2 a ha => h2 a (hsub a ha)

/-- Log/strict-positivity guard entails both sqrt nonnegativity and denominator non-vanishing. -/
theorem domGuard_gt_implies_ge (p : Poly) (x : RatQ) :
    (DomAtom.gtZero p).holds x → (DomAtom.geZero p).holds x := by
  unfold DomAtom.holds
  omega

theorem domGuard_gt_implies_neq (p : Poly) (x : RatQ) :
    (DomAtom.gtZero p).holds x → (DomAtom.neqZero p).holds x := by
  unfold DomAtom.holds
  omega

/-- Equivalent rational values have identical sign (zero / positive / negative). -/
private theorem rat_equiv_num_zero_iff {a b : RatQ} (h : RatQ.Equiv a b) :
    a.num = 0 ↔ b.num = 0 := by
  unfold RatQ.Equiv at h
  have ha_pos : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hb_pos : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  constructor
  · intro ha
    rw [ha, Int.zero_mul] at h
    rcases Int.mul_eq_zero.mp h.symm with hb | hda
    · exact hb
    · omega
  · intro hb
    rw [hb, Int.zero_mul] at h
    rcases Int.mul_eq_zero.mp h with ha | hdb
    · exact ha
    · omega

/-- Equivalent polynomial rewrites preserve every pole-exclusion guard `p(x) ≠ 0`. -/
theorem pole_exclusion_preserved {p q : Poly}
    (heq : ∀ x : RatQ, RatQ.Equiv (polyEval p x) (polyEval q x)) (x : RatQ) :
    (DomAtom.neqZero p).holds x ↔ (DomAtom.neqZero q).holds x := by
  unfold DomAtom.holds
  have hz := rat_equiv_num_zero_iff (heq x)
  exact ⟨fun hp hq => hp (hz.mpr hq), fun hq hp => hq (hz.mp hp)⟩

/-- Decidable entailment of a single required atom by a claimed atom. -/
def atomEntails (claimed required : DomAtom) : Bool :=
  match claimed, required with
  | .neqZero p, .neqZero q => polyTrim p == polyTrim q
  | .geZero p, .geZero q => polyTrim p == polyTrim q
  | .gtZero p, .gtZero q => polyTrim p == polyTrim q
  | .gtZero p, .geZero q => polyTrim p == polyTrim q
  | .gtZero p, .neqZero q => polyTrim p == polyTrim q
  | _, _ => false

/-- Decidable domain subsumption checker: verifies `claimed` enforces every guard in `required`. -/
def checkDomSubsumes (required claimed : List DomAtom) : Bool :=
  required.all (fun req => claimed.any (fun cl => atomEntails cl req))

private theorem polyEval_eq_of_trim_eq {p q : Poly} (h : polyTrim p = polyTrim q) (x : RatQ) :
    RatQ.Equiv (polyEval p x) (polyEval q x) := by
  have hp := polyEval_trim p x
  have hq := polyEval_trim q x
  rw [h] at hp
  exact RatQ.equiv_trans (RatQ.equiv_symm hp) hq

private theorem rat_equiv_sign_ge {a b : RatQ} (h : RatQ.Equiv a b) :
    0 ≤ a.num → 0 ≤ b.num := by
  unfold RatQ.Equiv at h
  have ha_pos : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hb_pos : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  intro ha
  have hprod : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (by omega)
  rw [h] at hprod
  if hbn : 0 ≤ b.num then
    exact hbn
  else
    have hneg : b.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) ha_pos
    omega

private theorem rat_equiv_sign_gt {a b : RatQ} (h : RatQ.Equiv a b) :
    0 < a.num → 0 < b.num := by
  unfold RatQ.Equiv at h
  have ha_pos : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hb_pos : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  intro ha
  have hprod : 0 < a.num * (b.den : Int) := Int.mul_pos ha hb_pos
  rw [h] at hprod
  if hbn : 0 < b.num then
    exact hbn
  else
    have hle : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega

theorem atomEntails_sound (claimed required : DomAtom)
    (h : atomEntails claimed required = true) (x : RatQ) :
    claimed.holds x → required.holds x := by
  cases claimed with
  | neqZero p =>
    cases required with
    | neqZero q =>
      simp only [atomEntails, beq_iff_eq] at h
      exact (pole_exclusion_preserved (polyEval_eq_of_trim_eq h) x).mp
    | geZero _ => simp [atomEntails] at h
    | gtZero _ => simp [atomEntails] at h
  | geZero p =>
    cases required with
    | geZero q =>
      simp only [atomEntails, beq_iff_eq] at h
      exact rat_equiv_sign_ge (polyEval_eq_of_trim_eq h x)
    | neqZero _ => simp [atomEntails] at h
    | gtZero _ => simp [atomEntails] at h
  | gtZero p =>
    cases required with
    | gtZero q =>
      simp only [atomEntails, beq_iff_eq] at h
      exact rat_equiv_sign_gt (polyEval_eq_of_trim_eq h x)
    | geZero q =>
      simp only [atomEntails, beq_iff_eq] at h
      intro hgt
      exact domGuard_gt_implies_ge q x (rat_equiv_sign_gt (polyEval_eq_of_trim_eq h x) hgt)
    | neqZero q =>
      simp only [atomEntails, beq_iff_eq] at h
      intro hgt
      exact domGuard_gt_implies_neq q x (rat_equiv_sign_gt (polyEval_eq_of_trim_eq h x) hgt)

/-- Soundness of `checkDomSubsumes`: whenever accepted, every point satisfying the claimed
    domain restrictions also satisfies every required domain restriction. -/
theorem checkDomSubsumes_sound (required claimed : List DomAtom)
    (h : checkDomSubsumes required claimed = true) (x : RatQ) :
    domSatisfies claimed x → domSatisfies required x := by
  unfold checkDomSubsumes at h
  simp only [List.all_eq_true, List.any_eq_true] at h
  intro hcl req hreq
  rcases h req hreq with ⟨cl, hcl_mem, hent⟩
  exact atomEntails_sound cl req hent x (hcl cl hcl_mem)

end RustMath.Cert

#print axioms RustMath.Cert.checkDomSubsumes_sound
#print axioms RustMath.Cert.pole_exclusion_preserved
