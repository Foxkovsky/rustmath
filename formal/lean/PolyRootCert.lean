/-
  RustMath v4.3 Micro-TCB Lean 4 Extension:
  Formal soundness AND completeness proof for split rational polynomial root-set certificates.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

namespace RatQ

theorem equiv_zero_iff (a : RatQ) : Equiv a zero ↔ a.num = 0 := by
  unfold Equiv zero
  simp

theorem not_isZero_not_equiv_zero {a : RatQ} (h : a.isZero = false) : ¬ Equiv a zero := by
  rw [equiv_zero_iff]
  unfold isZero at h
  intro hn
  simp [hn] at h

theorem sub_equiv_zero_iff (a b : RatQ) : Equiv (sub a b) zero ↔ Equiv a b := by
  have hraw := add_equiv_raw a (neg b)
  constructor
  · intro hz
    have h1 := equiv_trans (equiv_symm hraw) hz
    unfold Equiv neg zero at h1
    unfold Equiv
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul] at h1
    omega
  · intro hab
    apply equiv_trans hraw
    unfold Equiv at hab
    unfold Equiv neg zero
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
    omega

theorem mul_equiv_zero_iff (a b : RatQ) : Equiv (mul a b) zero ↔ Equiv a zero ∨ Equiv b zero := by
  have hraw := mul_equiv_raw a b
  constructor
  · intro hz
    have h1 := equiv_trans (equiv_symm hraw) hz
    rw [equiv_zero_iff, equiv_zero_iff]
    unfold Equiv zero at h1
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul] at h1
    exact Int.mul_eq_zero.mp h1
  · intro hor
    apply equiv_trans hraw
    rw [equiv_zero_iff, equiv_zero_iff] at hor
    unfold Equiv zero
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]
    exact Int.mul_eq_zero.mpr hor

theorem pow_equiv_zero_iff (a : RatQ) : ∀ m, m > 0 → (Equiv (pow a m) zero ↔ Equiv a zero)
  | 0, hm => by omega
  | 1, _ => by
      simp only [pow]
      constructor
      · intro h
        exact equiv_trans (equiv_symm (one_mul a)) h
      · intro h
        exact equiv_trans (one_mul a) h
  | m + 2, _ => by
      change Equiv (mul (pow a (m + 1)) a) zero ↔ Equiv a zero
      have ih := pow_equiv_zero_iff a (m + 1) (by omega)
      rw [mul_equiv_zero_iff, ih]
      exact ⟨fun h => h.elim id id, Or.inr⟩

end RatQ

/-- Linear factor `(x - root)^mult` mirroring `math_cert_legacy::schema::RootFactor`. -/
structure RootFactor where
  root : RatQ
  mult : Nat
deriving DecidableEq, Repr

/-- Monic linear polynomial `x - r` in ascending degree order `[-r, 1]`. -/
def linearPoly (r : RatQ) : Poly :=
  [RatQ.neg r, RatQ.one]

theorem polyEval_linearPoly (r x : RatQ) :
    RatQ.Equiv (polyEval (linearPoly r) x) (RatQ.sub x r) := by
  unfold linearPoly RatQ.sub
  simp only [polyEval]
  have h0 := RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) (RatQ.mul_zero x)) (RatQ.add_zero RatQ.one)
  have h1 := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) h0) (RatQ.mul_one x)
  exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl (RatQ.neg r)) h1) (RatQ.add_comm (RatQ.neg r) x)

/-- Expands `lead * prod_i (x - f_i.root)^f_i.mult` into a trimmed canonical polynomial. -/
def polyFromFactors (lead : RatQ) : List RootFactor → Poly
  | [] => polyTrim [lead]
  | f :: fs => polyTrim (polyMul (polyPow (linearPoly f.root) f.mult) (polyFromFactors lead fs))

theorem polyEval_fromFactors_zero_iff (lead : RatQ) (hlead : ¬ RatQ.Equiv lead RatQ.zero) :
    ∀ fs : List RootFactor, (∀ f ∈ fs, f.mult > 0) →
      ∀ x : RatQ, RatQ.Equiv (polyEval (polyFromFactors lead fs) x) RatQ.zero ↔
        ∃ f ∈ fs, RatQ.Equiv x f.root
  | [], _, x => by
      simp only [polyFromFactors, List.not_mem_nil, false_and, exists_false, iff_false]
      intro hz
      have h1 := polyEval_trim [lead] x
      have h2 : RatQ.Equiv (polyEval [lead] x) lead := by
        simp only [polyEval]
        exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl lead) (RatQ.mul_zero x)) (RatQ.add_zero lead)
      exact hlead (RatQ.equiv_trans (RatQ.equiv_symm h2) (RatQ.equiv_trans (RatQ.equiv_symm h1) hz))
  | f :: fs, hpos, x => by
      have hfpos : f.mult > 0 := hpos f (by simp)
      have hfspos : ∀ g ∈ fs, g.mult > 0 := fun g hg => hpos g (by simp [hg])
      have ih := polyEval_fromFactors_zero_iff lead hlead fs hfspos x
      have hstep : RatQ.Equiv (polyEval (polyFromFactors lead (f :: fs)) x)
          (RatQ.mul (RatQ.pow (RatQ.sub x f.root) f.mult) (polyEval (polyFromFactors lead fs) x)) := by
        show RatQ.Equiv (polyEval (polyTrim (polyMul (polyPow (linearPoly f.root) f.mult) (polyFromFactors lead fs))) x) _
        apply RatQ.equiv_trans (polyEval_trim _ x)
        apply RatQ.equiv_trans (polyEval_mul _ _ x)
        exact RatQ.mul_congr
          (RatQ.equiv_trans (polyEval_pow _ f.mult x) (RatQ.pow_congr (polyEval_linearPoly f.root x) f.mult))
          (RatQ.equiv_refl _)
      have hiff : RatQ.Equiv (polyEval (polyFromFactors lead (f :: fs)) x) RatQ.zero ↔
          RatQ.Equiv (RatQ.mul (RatQ.pow (RatQ.sub x f.root) f.mult) (polyEval (polyFromFactors lead fs) x)) RatQ.zero :=
        ⟨fun h => RatQ.equiv_trans (RatQ.equiv_symm hstep) h, fun h => RatQ.equiv_trans hstep h⟩
      rw [hiff, RatQ.mul_equiv_zero_iff, RatQ.pow_equiv_zero_iff _ f.mult hfpos, RatQ.sub_equiv_zero_iff, ih]
      constructor
      · intro h
        cases h with
        | inl heq => exact ⟨f, by simp, heq⟩
        | inr hex =>
            rcases hex with ⟨g, hg, hgx⟩
            exact ⟨g, by simp [hg], hgx⟩
      · intro h
        rcases h with ⟨g, hg, hgx⟩
        simp only [List.mem_cons] at hg
        cases hg with
        | inl hgf => subst hgf; exact Or.inl hgx
        | inr hgs => exact Or.inr ⟨g, hgs, hgx⟩

/-- Micro-TCB root-set checker mirroring `math_cert_legacy::poly_q::check_poly_root_set_q`. -/
def checkPolyRootSet (lhs rhs : PolyExpr) (lead : RatQ) (fs : List RootFactor) (claimed : List RatQ) : Bool :=
  exprCanonical lhs &&
  exprCanonical rhs &&
  lead.isCanonical &&
  (!lead.isZero) &&
  fs.all (fun f => f.root.isCanonical && decide (f.mult > 0)) &&
  claimed.all RatQ.isCanonical &&
  fs.all (fun f => claimed.any (fun c => c == f.root)) &&
  claimed.all (fun c => fs.any (fun f => f.root == c)) &&
  (polyTrim (polySub (normalize lhs) (normalize rhs)) == polyFromFactors lead fs)

/-- Main theorem: any accepted root-set certificate is both SOUND and COMPLETE over `Q`. -/
theorem checkPolyRootSet_sound_and_complete
    (lhs rhs : PolyExpr) (lead : RatQ) (fs : List RootFactor) (claimed : List RatQ)
    (h : checkPolyRootSet lhs rhs lead fs claimed = true) :
    ∀ x : RatQ, RatQ.Equiv (eval x lhs) (eval x rhs) ↔ ∃ r ∈ claimed, RatQ.Equiv x r := by
  unfold checkPolyRootSet at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlead_nz⟩, hfs_ok⟩, _⟩, hfs_in_cl⟩, hcl_in_fs⟩, hpoly_eq⟩ := h
  have hlead_ne : ¬ RatQ.Equiv lead RatQ.zero := RatQ.not_isZero_not_equiv_zero hlead_nz
  have hpos : ∀ f ∈ fs, f.mult > 0 := fun f hf => (hfs_ok f hf).2
  intro x
  have hdiff : RatQ.Equiv (polyEval (polyFromFactors lead fs) x) (RatQ.sub (eval x lhs) (eval x rhs)) := by
    rw [← hpoly_eq]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    apply RatQ.equiv_trans (polyEval_sub _ _ x)
    exact RatQ.sub_congr (normalize_sound lhs x) (normalize_sound rhs x)
  have heval_iff : RatQ.Equiv (eval x lhs) (eval x rhs) ↔
      RatQ.Equiv (polyEval (polyFromFactors lead fs) x) RatQ.zero := by
    rw [← RatQ.sub_equiv_zero_iff]
    exact ⟨fun hsub => RatQ.equiv_trans hdiff hsub, fun hz => RatQ.equiv_trans (RatQ.equiv_symm hdiff) hz⟩
  rw [heval_iff, polyEval_fromFactors_zero_iff lead hlead_ne fs hpos x]
  constructor
  · rintro ⟨f, hf, hxr⟩
    obtain ⟨c, hc, hcf⟩ := hfs_in_cl f hf
    exact ⟨c, hc, hcf ▸ hxr⟩
  · rintro ⟨c, hc, hxc⟩
    obtain ⟨f, hf, hfc⟩ := hcl_in_fs c hc
    exact ⟨f, hf, hfc.symm ▸ hxc⟩

end RustMath.Cert
