/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for bidirectional equation-step equivalence certificates (`EqStepQ`):
    Covers `Obligation::EqAddSub` and `Obligation::EqScale` over `Q[x]`:
      1. Additive step: `L(x) = R(x)  ⇔  L(x) + C(x) = R(x) + C(x)` for any `C(x) ∈ Q[x]`.
      2. Nonzero scaling step: `L(x) = R(x)  ⇔  c * L(x) = c * R(x)` for any nonzero `c ∈ Q`.
    Proves both forward AND backward soundness (no lost roots, no extraneous roots)!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Elementary equation transformation over `Q[x]`. -/
inductive EqStepOp where
  | addPoly (delta : Poly)
  | scaleConst (factor : RatQ)
  deriving DecidableEq, Repr

/-- Checks that `(lhs', rhs')` is an equivalent polynomial equation step from `(lhs, rhs)`. -/
def checkEqStep (op : EqStepOp) (lhs rhs lhs' rhs' : Poly) : Bool :=
  witnessCanonical lhs && witnessCanonical rhs &&
  witnessCanonical lhs' && witnessCanonical rhs' &&
  match op with
  | .addPoly delta =>
      witnessCanonical delta &&
      (polyTrim (polyAdd lhs delta) == lhs') &&
      (polyTrim (polyAdd rhs delta) == rhs')
  | .scaleConst c =>
      c.isCanonical && (!c.isZero) &&
      (polyTrim (polyScale c lhs) == lhs') &&
      (polyTrim (polyScale c rhs) == rhs')

private theorem rat_add_cancel_right {a b c : RatQ}
    (h : RatQ.Equiv (RatQ.add a c) (RatQ.add b c)) : RatQ.Equiv a b := by
  have hraw1 := RatQ.add_equiv_raw a c
  have hraw2 := RatQ.add_equiv_raw b c
  unfold RatQ.Equiv at h hraw1 hraw2 ⊢
  let s1 := RatQ.add a c
  let s2 := RatQ.add b c
  have hda : (a.den : Int) ≠ 0 := by have := a.den_pos; omega
  have hdb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hdc : (c.den : Int) ≠ 0 := by have := c.den_pos; omega
  have hds1 : (s1.den : Int) ≠ 0 := by have := s1.den_pos; omega
  have hds2 : (s2.den : Int) ≠ 0 := by have := s2.den_pos; omega
  simp only [Int.natCast_mul] at hraw1 hraw2
  have hcomb : (a.num * (b.den : Int) - b.num * (a.den : Int)) *
      ((c.den : Int) * (c.den : Int) * (s1.den : Int) * (s2.den : Int)) = 0 := by
    have hL : s1.num * ((a.den : Int) * (c.den : Int)) * ((b.den : Int) * (c.den : Int) * (s2.den : Int)) =
        (a.num * (c.den : Int) + c.num * (a.den : Int)) * (s1.den : Int) *
        ((b.den : Int) * (c.den : Int) * (s2.den : Int)) :=
      congrArg (· * ((b.den : Int) * (c.den : Int) * (s2.den : Int))) hraw1
    have hR : s2.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (c.den : Int) * (s1.den : Int)) =
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (s2.den : Int) *
        ((a.den : Int) * (c.den : Int) * (s1.den : Int)) :=
      congrArg (· * ((a.den : Int) * (c.den : Int) * (s1.den : Int))) hraw2
    have hEq : s1.num * ((a.den : Int) * (c.den : Int)) * ((b.den : Int) * (c.den : Int) * (s2.den : Int)) =
        s2.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (c.den : Int) * (s1.den : Int)) := by
      have hm := congrArg (· * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int))) h
      have t1 : s1.num * (s2.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int)) =
          s1.num * ((a.den : Int) * (c.den : Int)) * ((b.den : Int) * (c.den : Int) * (s2.den : Int)) := by ac_rfl
      have t2 : s2.num * (s1.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int) * (c.den : Int)) =
          s2.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (c.den : Int) * (s1.den : Int)) := by ac_rfl
      rw [← t1, ← t2]
      exact hm
    rw [hL, hR] at hEq
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul] at hEq
    have hc_eq : c.num * (a.den : Int) * (s1.den : Int) * ((b.den : Int) * (c.den : Int) * (s2.den : Int)) =
        c.num * (b.den : Int) * (s2.den : Int) * ((a.den : Int) * (c.den : Int) * (s1.den : Int)) := by ac_rfl
    have ha_eq : a.num * (c.den : Int) * (s1.den : Int) * ((b.den : Int) * (c.den : Int) * (s2.den : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int) * (s1.den : Int) * (s2.den : Int)) := by ac_rfl
    have hb_eq : b.num * (c.den : Int) * (s2.den : Int) * ((a.den : Int) * (c.den : Int) * (s1.den : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int) * (s1.den : Int) * (s2.den : Int)) := by ac_rfl
    rw [Int.sub_mul]
    omega
  have hnz : (c.den : Int) * (c.den : Int) * (s1.den : Int) * (s2.den : Int) ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero hdc hdc) hds1) hds2
  cases Int.mul_eq_zero.mp hcomb with
  | inl hz => omega
  | inr hd => exact absurd hd hnz

private theorem rat_mul_cancel_left {c a b : RatQ} (hc : c.num ≠ 0)
    (h : RatQ.Equiv (RatQ.mul c a) (RatQ.mul c b)) : RatQ.Equiv a b := by
  have hraw1 := RatQ.mul_equiv_raw c a
  have hraw2 := RatQ.mul_equiv_raw c b
  unfold RatQ.Equiv at h hraw1 hraw2 ⊢
  simp only [Int.natCast_mul] at hraw1 hraw2
  let p1 := RatQ.mul c a
  let p2 := RatQ.mul c b
  have hdc : (c.den : Int) ≠ 0 := by have := c.den_pos; omega
  have hdp1 : (p1.den : Int) ≠ 0 := by have := p1.den_pos; omega
  have hdp2 : (p2.den : Int) ≠ 0 := by have := p2.den_pos; omega
  have hcomb : (a.num * (b.den : Int) - b.num * (a.den : Int)) *
      (c.num * (p1.den : Int) * (p2.den : Int)) = 0 := by
    have hL : p1.num * ((c.den : Int) * (a.den : Int)) * ((b.den : Int) * (p2.den : Int)) =
        c.num * a.num * (p1.den : Int) * ((b.den : Int) * (p2.den : Int)) :=
      congrArg (· * ((b.den : Int) * (p2.den : Int))) hraw1
    have hR : p2.num * ((c.den : Int) * (b.den : Int)) * ((a.den : Int) * (p1.den : Int)) =
        c.num * b.num * (p2.den : Int) * ((a.den : Int) * (p1.den : Int)) :=
      congrArg (· * ((a.den : Int) * (p1.den : Int))) hraw2
    have hEq : p1.num * ((c.den : Int) * (a.den : Int)) * ((b.den : Int) * (p2.den : Int)) =
        p2.num * ((c.den : Int) * (b.den : Int)) * ((a.den : Int) * (p1.den : Int)) := by
      have hm := congrArg (· * ((c.den : Int) * (a.den : Int) * (b.den : Int))) h
      have t1 : p1.num * (p2.den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
          p1.num * ((c.den : Int) * (a.den : Int)) * ((b.den : Int) * (p2.den : Int)) := by ac_rfl
      have t2 : p2.num * (p1.den : Int) * ((c.den : Int) * (a.den : Int) * (b.den : Int)) =
          p2.num * ((c.den : Int) * (b.den : Int)) * ((a.den : Int) * (p1.den : Int)) := by ac_rfl
      rw [← t1, ← t2]
      exact hm
    rw [hL, hR] at hEq
    rw [Int.sub_mul]
    have ha_eq : c.num * a.num * (p1.den : Int) * ((b.den : Int) * (p2.den : Int)) =
        a.num * (b.den : Int) * (c.num * (p1.den : Int) * (p2.den : Int)) := by ac_rfl
    have hb_eq : c.num * b.num * (p2.den : Int) * ((a.den : Int) * (p1.den : Int)) =
        b.num * (a.den : Int) * (c.num * (p1.den : Int) * (p2.den : Int)) := by ac_rfl
    omega
  have hnz : c.num * (p1.den : Int) * (p2.den : Int) ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero hc hdp1) hdp2
  cases Int.mul_eq_zero.mp hcomb with
  | inl hz => omega
  | inr hd => exact absurd hd hnz

/-- Bidirectional soundness of `checkEqStep`: for EVERY `x ∈ Q`,
    `lhs(x) = rhs(x)  ↔  lhs'(x) = rhs'(x)` (zero lost roots, zero extraneous roots). -/
theorem checkEqStep_equiv (op : EqStepOp) (lhs rhs lhs' rhs' : Poly)
    (h : checkEqStep op lhs rhs lhs' rhs' = true) :
    ∀ x : RatQ,
      RatQ.Equiv (polyEval lhs x) (polyEval rhs x) ↔
        RatQ.Equiv (polyEval lhs' x) (polyEval rhs' x) := by
  unfold checkEqStep at h
  cases op with
  | addPoly delta =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨_, ⟨⟨_, hl⟩, hr⟩⟩
      intro x
      rw [← hl, ← hr]
      have hL := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_add lhs delta x)
      have hR := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_add rhs delta x)
      constructor
      · intro heq
        exact RatQ.equiv_trans hL (RatQ.equiv_trans (RatQ.add_congr heq (RatQ.equiv_refl _)) (RatQ.equiv_symm hR))
      · intro heq'
        exact rat_add_cancel_right (RatQ.equiv_trans (RatQ.equiv_symm hL) (RatQ.equiv_trans heq' hR))
  | scaleConst c =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', RatQ.isZero, beq_eq_false_iff_ne] at h
      rcases h with ⟨_, ⟨⟨⟨_, hc⟩, hl⟩, hr⟩⟩
      intro x
      rw [← hl, ← hr]
      have hL := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_scale c lhs x)
      have hR := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_scale c rhs x)
      constructor
      · intro heq
        exact RatQ.equiv_trans hL (RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl c) heq) (RatQ.equiv_symm hR))
      · intro heq'
        exact rat_mul_cancel_left hc (RatQ.equiv_trans (RatQ.equiv_symm hL) (RatQ.equiv_trans heq' hR))

end RustMath.Cert

#print axioms RustMath.Cert.checkEqStep_equiv
