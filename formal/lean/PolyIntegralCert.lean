/-
  RustMath v4.4 Micro-TCB Lean 4 Extension:
  Formal soundness and antiderivative-independence (FTC uniqueness up to `+ C`)
  proofs for univariate polynomial antiderivative and definite integral
  certificates (`PolyIntegralQ`) over `Q`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyDerivCert
import PolyDivCert

namespace RustMath.Cert

private theorem rat_ofInt_mul_ne_zero {k : Nat} (hk : k > 0) {c : RatQ} (hc : c.num ≠ 0) :
    (RatQ.mul (RatQ.ofInt k) c).num ≠ 0 := by
  intro h0
  have heq := RatQ.mul_equiv_raw (RatQ.ofInt k) c
  unfold RatQ.Equiv at heq
  dsimp only at heq
  rw [h0, Int.zero_mul] at heq
  unfold RatQ.ofInt at heq
  dsimp only at heq
  have hden : ((RatQ.mul (RatQ.ofInt k) c).den : Int) ≠ 0 := by
    have := (RatQ.mul (RatQ.ofInt k) c).den_pos; omega
  rcases Int.mul_eq_zero.mp heq.symm with hprod | hd0
  · rcases Int.mul_eq_zero.mp hprod with hk0 | hc0
    · omega
    · exact hc hc0
  · exact hden hd0

private theorem polyDerivAux_all_zero_imp_all_zero (k : Nat) (hk : k > 0) (p : Poly)
    (hz : polyTrim (polyDerivAux k p) = []) :
    ∀ c ∈ p, c.isZero = true := by
  have hdrop : ∀ l : Poly, l.dropWhile RatQ.isZero = [] → ∀ c ∈ l, c.isZero = true := by
    intro l
    induction l with
    | nil => intro _ c hc; cases hc
    | cons a as ih =>
      intro h c hc
      unfold List.dropWhile at h
      cases ha : a.isZero with
      | false =>
        rw [ha] at h
        cases h
      | true =>
        rw [ha] at h
        cases hc with
        | head => exact ha
        | tail _ hmem => exact ih h c hmem
  have hrev_nil : (polyDerivAux k p).reverse.dropWhile RatQ.isZero = [] := by
    unfold polyTrim at hz
    exact List.reverse_eq_nil_iff.mp hz
  have hall_deriv : ∀ d ∈ polyDerivAux k p, d.isZero = true := by
    intro d hd
    exact hdrop (polyDerivAux k p).reverse hrev_nil d (List.mem_reverse.mpr hd)
  have hstep : ∀ k : Nat, k > 0 → ∀ p : Poly, (∀ d ∈ polyDerivAux k p, d.isZero = true) →
      ∀ c ∈ p, c.isZero = true := by
    intro k hk p hall
    induction p generalizing k with
    | nil => intro c hc; cases hc
    | cons a as ih =>
      intro c hc
      have ha_zero : (RatQ.mul (RatQ.ofInt k) a).isZero = true :=
        hall _ (List.Mem.head _)
      have has_zero : ∀ d ∈ polyDerivAux (k + 1) as, d.isZero = true :=
        fun d hd => hall d (List.Mem.tail _ hd)
      cases hc with
      | head =>
        unfold RatQ.isZero at ha_zero ⊢
        have hmul0 : (RatQ.mul (RatQ.ofInt k) a).num = 0 := beq_iff_eq.mp ha_zero
        by_cases ha0 : a.num = 0
        · exact beq_iff_eq.mpr ha0
        · exact absurd hmul0 (rat_ofInt_mul_ne_zero hk ha0)
      | tail _ hmem =>
        exact ih (k + 1) (by omega) has_zero c hmem
  exact hstep k hk p hall_deriv

private theorem polyEval_all_zero_tail (p : Poly) (hz : ∀ c ∈ p, c.isZero = true) (x : RatQ) :
    RatQ.Equiv (polyEval p x) RatQ.zero := by
  induction p with
  | nil => exact RatQ.equiv_refl RatQ.zero
  | cons a as ih =>
    simp only [polyEval]
    have ha := RatQ.isZero_equiv_zero (hz a (List.Mem.head _))
    have htail := ih (fun c hc => hz c (List.Mem.tail _ hc))
    have hmul := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) htail) (RatQ.mul_zero x)
    exact RatQ.equiv_trans (RatQ.add_congr ha hmul) (RatQ.zero_add RatQ.zero)

/-- A polynomial with zero formal derivative is constant (`p(a) = p(b)` for all `a, b ∈ Q`). -/
theorem polyEval_const_of_polyDeriv_nil (p : Poly) (h : polyDeriv p = []) (a b : RatQ) :
    RatQ.Equiv (polyEval p a) (polyEval p b) := by
  cases p with
  | nil => exact RatQ.equiv_refl RatQ.zero
  | cons c cs =>
    simp only [polyDeriv] at h
    have hcs := polyDerivAux_all_zero_imp_all_zero 1 (by omega) cs h
    have ha := polyEval_all_zero_tail cs hcs a
    have hb := polyEval_all_zero_tail cs hcs b
    have eva : RatQ.Equiv (polyEval (c :: cs) a) c := by
      simp only [polyEval]
      have hm := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl a) ha) (RatQ.mul_zero a)
      exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl c) hm) (RatQ.add_zero c)
    have evb : RatQ.Equiv (polyEval (c :: cs) b) c := by
      simp only [polyEval]
      have hm := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl b) hb) (RatQ.mul_zero b)
      exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl c) hm) (RatQ.add_zero c)
    exact RatQ.equiv_trans eva (RatQ.equiv_symm evb)

private theorem rat_sub_const_diff (fb fa gb ga : RatQ)
    (hconst : RatQ.Equiv (RatQ.sub fb gb) (RatQ.sub fa ga)) :
    RatQ.Equiv (RatQ.sub fb fa) (RatQ.sub gb ga) := by
  have h1 := RatQ.add_equiv_raw fb (RatQ.neg gb)
  have h2 := RatQ.add_equiv_raw fa (RatQ.neg ga)
  have hraw := RatQ.equiv_trans (RatQ.equiv_symm h1) (RatQ.equiv_trans hconst h2)
  have h3 := RatQ.add_equiv_raw fb (RatQ.neg fa)
  have h4 := RatQ.add_equiv_raw gb (RatQ.neg ga)
  apply RatQ.equiv_trans h3
  apply RatQ.equiv_symm
  apply RatQ.equiv_trans h4
  apply RatQ.equiv_symm
  unfold RatQ.Equiv RatQ.neg at hraw ⊢
  dsimp only at hraw ⊢
  simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul] at hraw ⊢
  have t1 : fb.num * (fa.den : Int) * ((gb.den : Int) * (ga.den : Int))
      = fb.num * (gb.den : Int) * ((fa.den : Int) * (ga.den : Int)) := by ac_rfl
  have t2 : fa.num * (fb.den : Int) * ((gb.den : Int) * (ga.den : Int))
      = fa.num * (ga.den : Int) * ((fb.den : Int) * (gb.den : Int)) := by ac_rfl
  have t3 : gb.num * (ga.den : Int) * ((fb.den : Int) * (fa.den : Int))
      = gb.num * (fb.den : Int) * ((fa.den : Int) * (ga.den : Int)) := by ac_rfl
  have t4 : ga.num * (gb.den : Int) * ((fb.den : Int) * (fa.den : Int))
      = ga.num * (fa.den : Int) * ((fb.den : Int) * (gb.den : Int)) := by ac_rfl
  omega

/-- Executable checker for polynomial antiderivatives `∫ integrand dx = antideriv + C`. -/
def checkPolyAntideriv (integrand antideriv : PolyExpr) (pW fW : Poly) : Bool :=
  exprCanonical integrand &&
  exprCanonical antideriv &&
  witnessCanonical pW &&
  witnessCanonical fW &&
  (normalize integrand == pW) &&
  (normalize antideriv == fW) &&
  (polyDeriv fW == pW)

/-- Executable checker for definite polynomial integrals `∫_a^b integrand dx = value` via FTC. -/
def checkPolyDefinite (integrand : PolyExpr) (a b value : RatQ) (pW fW : Poly) : Bool :=
  exprCanonical integrand &&
  a.isCanonical &&
  b.isCanonical &&
  value.isCanonical &&
  witnessCanonical pW &&
  witnessCanonical fW &&
  (normalize integrand == pW) &&
  (polyDeriv fW == pW) &&
  (RatQ.sub (polyEval fW b) (polyEval fW a) == value)

/-- Soundness of `checkPolyAntideriv`: `antideriv'(x) = integrand(x)` for every `x ∈ Q`. -/
theorem checkPolyAntideriv_sound
    (integrand antideriv : PolyExpr) (pW fW : Poly)
    (h_ok : checkPolyAntideriv integrand antideriv pW fW = true) :
    ∀ x : RatQ, RatQ.Equiv (eval x (exprDeriv antideriv)) (eval x integrand) := by
  unfold checkPolyAntideriv at h_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h_ok
  rcases h_ok with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hp⟩, hf⟩, hd⟩
  intro x
  have h1 := polyDeriv_normalize_sound antideriv x
  rw [hf, hd, ← hp] at h1
  exact RatQ.equiv_trans (RatQ.equiv_symm h1) (normalize_sound integrand x)

/--
  FTC Soundness & Antiderivative Independence Theorem for `PolyIntegralQ`:
  1. The witness `fW` satisfies `fW'(x) = integrand(x)` for all `x ∈ Q`.
  2. The claimed definite value equals `fW(b) - fW(a)`.
  3. Any other antiderivative `gW` with `polyDeriv gW = pW` yields the exact same
     FTC difference `gW(b) - gW(a) = value` (independence of the `+ C` constant).
-/
theorem checkPolyDefinite_sound_and_unique
    (integrand : PolyExpr) (a b value : RatQ) (pW fW : Poly)
    (h_ok : checkPolyDefinite integrand a b value pW fW = true) :
    (∀ x : RatQ, RatQ.Equiv (polyEval (polyDeriv fW) x) (eval x integrand)) ∧
    RatQ.Equiv value (RatQ.sub (polyEval fW b) (polyEval fW a)) ∧
    ∀ gW : Poly, polyDeriv gW = pW →
      RatQ.Equiv value (RatQ.sub (polyEval gW b) (polyEval gW a)) := by
  unfold checkPolyDefinite at h_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h_ok
  rcases h_ok with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hp⟩, hd⟩, hval⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hd, ← hp]
    exact normalize_sound integrand x
  · rw [← hval]
    exact RatQ.equiv_refl _
  · intro gW hgd
    have hsame : ∀ x : RatQ, RatQ.Equiv (polyEval (polyDeriv (polySub fW gW)) x) RatQ.zero := by
      intro x
      apply RatQ.equiv_trans (polyEval_polyDeriv_sub fW gW x)
      rw [hd, hgd]
      have hraw := RatQ.add_equiv_raw (polyEval pW x) (RatQ.neg (polyEval pW x))
      apply RatQ.equiv_trans hraw
      unfold RatQ.Equiv RatQ.zero RatQ.neg
      dsimp only
      simp only [Int.neg_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul]
      omega
    have htrim_nil := polyTrim_eq_nil_of_eval_zero (polyDeriv (polySub fW gW)) hsame
    have hdiff_zero : polyDeriv (polySub fW gW) = [] := by
      cases hp : polySub fW gW with
      | nil => rfl
      | cons _ cs =>
        simp only [hp, polyDeriv] at htrim_nil ⊢
        have hdrop_idem : ∀ l : Poly, (l.dropWhile RatQ.isZero).dropWhile RatQ.isZero = l.dropWhile RatQ.isZero := by
          intro l
          induction l with
          | nil => rfl
          | cons u us ih =>
            cases hu : u.isZero with
            | true =>
              simp only [List.dropWhile_cons, hu, ↓reduceIte]
              exact ih
            | false =>
              simp only [List.dropWhile_cons, hu, Bool.false_eq_true, ↓reduceIte]
        unfold polyTrim at htrim_nil ⊢
        rw [List.reverse_reverse, hdrop_idem] at htrim_nil
        exact htrim_nil
    have hconst := polyEval_const_of_polyDeriv_nil (polySub fW gW) hdiff_zero b a
    have hsb := polyEval_sub fW gW b
    have hsa := polyEval_sub fW gW a
    have hfg : RatQ.Equiv (RatQ.sub (polyEval fW b) (polyEval gW b))
        (RatQ.sub (polyEval fW a) (polyEval gW a)) :=
      RatQ.equiv_trans (RatQ.equiv_symm hsb) (RatQ.equiv_trans hconst hsa)
    rw [← hval]
    exact rat_sub_const_diff (polyEval fW b) (polyEval fW a) (polyEval gW b) (polyEval gW a) hfg

end RustMath.Cert
