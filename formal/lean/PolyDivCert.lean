/-
  RustMath v4.3 Micro-TCB Lean 4 Extension:
  Formal soundness and Euclidean uniqueness proof for univariate polynomial division
  certificates (`PolyDivQ`):
    dividend(x) = divisor(x) * quotient(x) + remainder(x)
  with `divisor != 0` and `remainder = 0 ∨ deg(remainder) < deg(divisor)` over `Q`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- A polynomial has a nonzero leading (last) coefficient. -/
def lastNonzero (p : Poly) : Prop :=
  match p.getLast? with
  | none => False
  | some c => c.num ≠ 0

private theorem getLast?_eq_some_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) :
    ∃ x, l.getLast? = some x := by
  cases l with
  | nil => contradiction
  | cons a as =>
    induction as generalizing a with
    | nil => exact ⟨a, rfl⟩
    | cons b bs ih =>
      have hne : (b :: bs) ≠ [] := by simp
      exact ih b hne

private theorem getLast?_cons_ne_nil {α : Type} (a : α) {as : List α} (h : as ≠ []) :
    (a :: as).getLast? = as.getLast? := by
  cases as with
  | nil => contradiction
  | cons b bs => rfl

private theorem lastNonzero_ne_nil {p : Poly} (h : lastNonzero p) : p ≠ [] := by
  intro hnil
  simp [lastNonzero, hnil] at h

private theorem lastNonzero_of_witnessCanonical {p : Poly}
    (hc : witnessCanonical p = true) (hne : p ≠ []) : lastNonzero p := by
  unfold witnessCanonical at hc
  have hlast := (Bool.and_eq_true_iff.mp hc).2
  rcases getLast?_eq_some_of_ne_nil hne with ⟨c, hget⟩
  unfold lastNonzero
  rw [hget] at hlast ⊢
  simp only [RatQ.isZero, Bool.not_eq_true', beq_eq_false_iff_ne] at hlast
  exact hlast

private theorem polyTrim_eq_self_of_lastNonzero {p : Poly} (h : lastNonzero p) :
    polyTrim p = p := by
  have hne : p ≠ [] := lastNonzero_ne_nil h
  have hrev_ne : p.reverse ≠ [] := by
    intro hr
    exact hne (List.reverse_eq_nil_iff.mp hr)
  cases hrev : p.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons c cs =>
    have hlast : p.getLast? = some c := by
      have := List.getLast?_eq_head?_reverse (xs := p)
      rw [hrev] at this
      exact this
    unfold lastNonzero at h
    rw [hlast] at h
    have hz : c.isZero = false := by
      unfold RatQ.isZero
      exact beq_false_of_ne h
    unfold polyTrim
    rw [hrev]
    simp only [List.dropWhile, hz]
    have hback : (c :: cs).reverse = p := by
      rw [← hrev, List.reverse_reverse]
    exact hback

private theorem lastNonzero_polyTrim {p : Poly} (hne : polyTrim p ≠ []) :
    lastNonzero (polyTrim p) := by
  unfold polyTrim at hne ⊢
  cases hr : p.reverse.dropWhile RatQ.isZero with
  | nil =>
    rw [hr] at hne
    contradiction
  | cons c cs =>
    have hnotz : c.isZero = false := by
      have hpred : ∀ l : Poly, ∀ a as, l.dropWhile RatQ.isZero = a :: as → a.isZero = false := by
        intro l
        induction l with
        | nil => intro _ _ h; simp [List.dropWhile] at h
        | cons x xs ih =>
          intro a as h
          unfold List.dropWhile at h
          cases hx : x.isZero with
          | true =>
            rw [hx] at h
            exact ih a as h
          | false =>
            rw [hx] at h
            have hxa : x = a := (List.cons.inj h).1
            rw [← hxa]
            exact hx
      exact hpred p.reverse c cs hr
    have hlast : (c :: cs).reverse.getLast? = some c := by
      rw [List.getLast?_eq_head?_reverse, List.reverse_reverse]
      rfl
    unfold lastNonzero
    rw [hlast]
    unfold RatQ.isZero at hnotz
    exact ne_of_beq_false hnotz

private theorem polyAdd_length_le (p q : Poly) :
    (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b bs =>
      simp only [polyAdd, List.length_cons]
      have h := ih bs
      omega

private theorem polyNeg_length (p : Poly) : (polyNeg p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ as ih => simp [polyNeg, ih]

private theorem polySub_length_le (p q : Poly) :
    (polySub p q).length ≤ max p.length q.length := by
  unfold polySub
  rw [← polyNeg_length q]
  exact polyAdd_length_le p (polyNeg q)

private theorem dropWhile_length_le {α : Type} (pred : α → Bool) (l : List α) :
    (l.dropWhile pred).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    unfold List.dropWhile
    cases pred a <;> simp <;> omega

private theorem polyTrim_length_le (p : Poly) : (polyTrim p).length ≤ p.length := by
  unfold polyTrim
  rw [List.length_reverse]
  have h := dropWhile_length_le RatQ.isZero p.reverse
  rw [List.length_reverse] at h
  exact h

private theorem polyScale_length (c : RatQ) (q : Poly) : (polyScale c q).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ qs ih => simp [polyScale, ih]

private theorem polyScale_getLast? (c : RatQ) (q : Poly) :
    (polyScale c q).getLast? = q.getLast?.map (RatQ.mul c) := by
  induction q with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      exact ih

private theorem polyAdd_length_and_last_of_lt (p q : Poly) (hlt : p.length < q.length) :
    (polyAdd p q).length = q.length ∧ (polyAdd p q).getLast? = q.getLast? := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp at hlt
    | cons b bs =>
      simp only [List.length_cons] at hlt
      have hlt' : as.length < bs.length := by omega
      have ⟨hlen, hlast⟩ := ih bs hlt'
      have hbs_ne : bs ≠ [] := by
        intro hnil; rw [hnil] at hlt'; simp at hlt'
      have hadd_ne : polyAdd as bs ≠ [] := by
        intro hnil; rw [hnil] at hlen; simp at hlen; omega
      refine ⟨by simp [polyAdd, hlen], ?_⟩
      simp only [polyAdd]
      rw [getLast?_cons_ne_nil _ hadd_ne, getLast?_cons_ne_nil _ hbs_ne]
      exact hlast

private theorem polyAdd_length_and_last_of_gt (p q : Poly) (hgt : q.length < p.length) :
    (polyAdd p q).length = p.length ∧ (polyAdd p q).getLast? = p.getLast? := by
  induction p generalizing q with
  | nil => simp at hgt
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b bs =>
      simp only [List.length_cons] at hgt
      have hgt' : bs.length < as.length := by omega
      have ⟨hlen, hlast⟩ := ih bs hgt'
      have has_ne : as ≠ [] := by
        intro hnil; rw [hnil] at hgt'; simp at hgt'
      have hadd_ne : polyAdd as bs ≠ [] := by
        intro hnil; rw [hnil] at hlen; simp at hlen; omega
      refine ⟨by simp [polyAdd, hlen], ?_⟩
      simp only [polyAdd]
      rw [getLast?_cons_ne_nil _ hadd_ne, getLast?_cons_ne_nil _ has_ne]
      exact hlast

private theorem int_eq_zero_of_mul_right {x y : Int} (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hy0
  · exact hx
  · exact absurd hy0 hy

private theorem rat_mul_num_ne_zero {a b : RatQ} (ha : a.num ≠ 0) (hb : b.num ≠ 0) :
    (RatQ.mul a b).num ≠ 0 := by
  intro h0
  have heq : RatQ.Equiv (RatQ.mul a b) ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
    RatQ.mul_equiv_raw a b
  unfold RatQ.Equiv at heq
  rw [h0] at heq
  simp only [Int.zero_mul] at heq
  have hden : ((RatQ.mul a b).den : Int) ≠ 0 := by
    have := (RatQ.mul a b).den_pos; omega
  have hprod : a.num * b.num = 0 := int_eq_zero_of_mul_right hden heq.symm
  rcases Int.mul_eq_zero.mp hprod with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem rat_add_zero_num_ne_zero {a : RatQ} (ha : a.num ≠ 0) :
    (RatQ.add a RatQ.zero).num ≠ 0 := by
  intro h0
  have heq := RatQ.add_zero a
  unfold RatQ.Equiv at heq
  rw [h0] at heq
  simp only [Int.zero_mul] at heq
  have hden : ((RatQ.add a RatQ.zero).den : Int) ≠ 0 := by
    have := (RatQ.add a RatQ.zero).den_pos; omega
  exact ha (int_eq_zero_of_mul_right hden heq.symm)

private theorem polyMul_length_and_last (p q : Poly)
    (hp : lastNonzero p) (hq : lastNonzero q) :
    (polyMul p q).length = p.length + q.length - 1 ∧ lastNonzero (polyMul p q) := by
  induction p with
  | nil => simp [lastNonzero] at hp
  | cons a as ih =>
    cases as with
    | nil =>
      have ha : a.num ≠ 0 := by simpa [lastNonzero] using hp
      have hq_ne : q ≠ [] := lastNonzero_ne_nil hq
      rcases getLast?_eq_some_of_ne_nil hq_ne with ⟨b, hb_get⟩
      have hb : b.num ≠ 0 := by unfold lastNonzero at hq; rw [hb_get] at hq; exact hq
      cases q with
      | nil => contradiction
      | cons q0 qs =>
        cases qs with
        | nil =>
          have hq0 : q0 = b := by simpa using hb_get
          subst hq0
          refine ⟨by simp [polyMul, polyScale, polyAdd], ?_⟩
          simp only [polyMul, polyScale, polyAdd, lastNonzero, List.getLast?]
          exact rat_add_zero_num_ne_zero (rat_mul_num_ne_zero ha hb)
        | cons q1 qs' =>
          have hgt : [RatQ.zero].length < (polyScale a (q0 :: q1 :: qs')).length := by
            rw [polyScale_length]; simp
          have ⟨hlen, hlast⟩ := polyAdd_length_and_last_of_gt
            (polyScale a (q0 :: q1 :: qs')) [RatQ.zero] hgt
          simp only [polyMul]
          refine ⟨by rw [hlen, polyScale_length]; simp, ?_⟩
          unfold lastNonzero
          rw [hlast, polyScale_getLast?, hb_get]
          exact rat_mul_num_ne_zero ha hb
    | cons a1 as' =>
      have hne_tail : (a1 :: as') ≠ [] := by simp
      have hp_tail : lastNonzero (a1 :: as') := by
        unfold lastNonzero at hp ⊢
        rw [getLast?_cons_ne_nil a hne_tail] at hp
        exact hp
      have ⟨hlen_tail, hlast_tail⟩ := ih hp_tail
      have hq_len : q.length ≥ 1 := by
        cases q with
        | nil => exact absurd rfl (lastNonzero_ne_nil hq)
        | cons _ _ => simp
      have hlt : (polyScale a q).length < (RatQ.zero :: polyMul (a1 :: as') q).length := by
        rw [polyScale_length, List.length_cons, hlen_tail]
        simp only [List.length_cons]
        omega
      have ⟨hlen, hlast⟩ := polyAdd_length_and_last_of_lt
        (polyScale a q) (RatQ.zero :: polyMul (a1 :: as') q) hlt
      have hmul_ne : polyMul (a1 :: as') q ≠ [] := lastNonzero_ne_nil hlast_tail
      have hmul_eq : polyMul (a :: a1 :: as') q =
          polyAdd (polyScale a q) (RatQ.zero :: polyMul (a1 :: as') q) := rfl
      rw [hmul_eq]
      refine ⟨?_, ?_⟩
      · rw [hlen, List.length_cons, hlen_tail]
        simp only [List.length_cons]
        omega
      · unfold lastNonzero
        rw [hlast, getLast?_cons_ne_nil _ hmul_ne]
        exact hlast_tail

/-- Cross-multiplied absolute-value lower bound `|r| >= |eps|` purely in `Nat`. -/
private def absGe (r eps : RatQ) : Prop :=
  r.num.natAbs * eps.den ≥ r.den * eps.num.natAbs

private theorem absGe_of_equiv {r1 r2 eps : RatQ}
    (heq : RatQ.Equiv r1 r2) (h : absGe r1 eps) : absGe r2 eps := by
  unfold RatQ.Equiv at heq
  have hnat : r1.num.natAbs * r2.den = r2.num.natAbs * r1.den := by
    have h1 : (r1.num * (r2.den : Int)).natAbs = (r2.num * (r1.den : Int)).natAbs := by
      rw [heq]
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
  unfold absGe at h ⊢
  have hmul : r2.num.natAbs * eps.den * r1.den ≥ r2.den * eps.num.natAbs * r1.den := by
    calc r2.num.natAbs * eps.den * r1.den
        = (r2.num.natAbs * r1.den) * eps.den := by ac_rfl
      _ = (r1.num.natAbs * r2.den) * eps.den := by rw [hnat]
      _ = (r1.num.natAbs * eps.den) * r2.den := by ac_rfl
      _ ≥ (r1.den * eps.num.natAbs) * r2.den := Nat.mul_le_mul_right r2.den h
      _ = r2.den * eps.num.natAbs * r1.den := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul r1.den_pos

private theorem absGe_step (a y eps : RatQ) (k : Nat)
    (heps : eps.num > 0)
    (hy : absGe y eps)
    (hk : k ≥ a.num.natAbs * eps.den + 1) :
    absGe (RatQ.add a (RatQ.mul (RatQ.ofInt k) y)) eps := by
  have hmul_raw := RatQ.mul_equiv_raw (RatQ.ofInt k) y
  have hadd_raw := RatQ.equiv_trans
    (RatQ.add_congr (RatQ.equiv_refl a) hmul_raw)
    (RatQ.add_equiv_raw a ⟨(k : Int) * y.num, 1 * y.den, Nat.mul_pos (by omega) y.den_pos⟩)
  apply absGe_of_equiv (RatQ.equiv_symm hadd_raw)
  unfold absGe
  dsimp only
  simp only [Nat.one_mul]
  have htri : (a.num * (y.den : Int) + (k : Int) * y.num * (a.den : Int)).natAbs +
      (a.num * (y.den : Int)).natAbs ≥ ((k : Int) * y.num * (a.den : Int)).natAbs := by
    have hsub := Int.natAbs_add_le
      (a.num * (y.den : Int) + (k : Int) * y.num * (a.den : Int))
      (-(a.num * (y.den : Int)))
    have hsimp : a.num * (y.den : Int) + (k : Int) * y.num * (a.den : Int) + -(a.num * (y.den : Int))
        = (k : Int) * y.num * (a.den : Int) := by omega
    rw [hsimp, Int.natAbs_neg] at hsub
    exact hsub
  have h1 : (a.num * (y.den : Int)).natAbs = a.num.natAbs * y.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h2 : ((k : Int) * y.num * (a.den : Int)).natAbs = k * y.num.natAbs * a.den := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [h1, h2] at htri
  have hscaled := Nat.mul_le_mul_right eps.den htri
  rw [Nat.add_mul] at hscaled
  unfold absGe at hy
  have hky : k * y.num.natAbs * a.den * eps.den ≥ k * a.den * y.den * eps.num.natAbs := by
    calc k * y.num.natAbs * a.den * eps.den
        = k * a.den * (y.num.natAbs * eps.den) := by ac_rfl
      _ ≥ k * a.den * (y.den * eps.num.natAbs) := Nat.mul_le_mul_left (k * a.den) hy
      _ = k * a.den * y.den * eps.num.natAbs := by ac_rfl
  have heps_ge1 : eps.num.natAbs ≥ 1 := by omega
  have haden_ge1 : a.den ≥ 1 := a.den_pos
  have hk_bound : a.num.natAbs * eps.den + a.den * eps.num.natAbs ≤ k * a.den * eps.num.natAbs := by
    have hsplit : (a.num.natAbs * eps.den + 1) * (a.den * eps.num.natAbs) ≤
        k * (a.den * eps.num.natAbs) :=
      Nat.mul_le_mul_right (a.den * eps.num.natAbs) hk
    have h1' : a.den * eps.num.natAbs ≥ 1 := Nat.mul_pos haden_ge1 heps_ge1
    have h2' : a.num.natAbs * eps.den ≤ a.num.natAbs * eps.den * (a.den * eps.num.natAbs) :=
      Nat.le_mul_of_pos_right _ h1'
    rw [Nat.add_mul, Nat.one_mul] at hsplit
    calc a.num.natAbs * eps.den + a.den * eps.num.natAbs
        ≤ a.num.natAbs * eps.den * (a.den * eps.num.natAbs) + a.den * eps.num.natAbs :=
            Nat.add_le_add_right h2' _
      _ ≤ k * (a.den * eps.num.natAbs) := hsplit
      _ = k * a.den * eps.num.natAbs := by ac_rfl
  have hfinal : k * a.den * y.den * eps.num.natAbs ≥
      a.num.natAbs * y.den * eps.den + a.den * y.den * eps.num.natAbs := by
    calc k * a.den * y.den * eps.num.natAbs
        = y.den * (k * a.den * eps.num.natAbs) := by ac_rfl
      _ ≥ y.den * (a.num.natAbs * eps.den + a.den * eps.num.natAbs) := Nat.mul_le_mul_left y.den hk_bound
      _ = a.num.natAbs * y.den * eps.den + a.den * y.den * eps.num.natAbs := by
            rw [Nat.mul_add]
            have t1 : y.den * (a.num.natAbs * eps.den) = a.num.natAbs * y.den * eps.den := by ac_rfl
            have t2 : y.den * (a.den * eps.num.natAbs) = a.den * y.den * eps.num.natAbs := by ac_rfl
            rw [t1, t2]
  omega

/-- Every polynomial with a nonzero leading coefficient is bounded away from zero on large naturals. -/
private theorem polyEval_eventually_absGe (p : Poly) (hp : lastNonzero p) :
    ∃ (eps : RatQ) (B : Nat), eps.num > 0 ∧
      ∀ k : Nat, k ≥ B → absGe (polyEval p (RatQ.ofInt k)) eps := by
  induction p with
  | nil => simp [lastNonzero] at hp
  | cons a as ih =>
    cases as with
    | nil =>
      have ha : a.num ≠ 0 := by simpa [lastNonzero] using hp
      let eps : RatQ := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩
      have heps_pos : eps.num > 0 := by
        dsimp only [eps]
        have hpos : a.num.natAbs > 0 := Int.natAbs_pos.mpr ha
        omega
      refine ⟨eps, 0, heps_pos, ?_⟩
      intro k _
      have heval : RatQ.Equiv (polyEval [a] (RatQ.ofInt k)) a := by
        simp only [polyEval]
        exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl a) (RatQ.mul_zero _)) (RatQ.add_zero a)
      apply absGe_of_equiv (RatQ.equiv_symm heval)
      unfold absGe
      dsimp only [eps]
      rw [Int.natAbs_natCast, Nat.mul_comm]
      exact Nat.le_refl _
    | cons a1 as' =>
      have htail_ne : (a1 :: as') ≠ [] := by simp
      have htail : lastNonzero (a1 :: as') := by
        unfold lastNonzero at hp ⊢
        rw [getLast?_cons_ne_nil a htail_ne] at hp
        exact hp
      rcases ih htail with ⟨eps, B0, heps_pos, hB0⟩
      refine ⟨eps, max B0 (a.num.natAbs * eps.den + 1), heps_pos, ?_⟩
      intro k hk
      have hk1 : k ≥ B0 := Nat.le_trans (Nat.le_max_left _ _) hk
      have hk2 : k ≥ a.num.natAbs * eps.den + 1 := Nat.le_trans (Nat.le_max_right _ _) hk
      simp only [polyEval]
      exact absGe_step a (polyEval (a1 :: as') (RatQ.ofInt k)) eps k heps_pos (hB0 k hk1) hk2

/-- A polynomial over `Q` that evaluates to `0` at every rational has empty trimmed form `[]`. -/
theorem polyTrim_eq_nil_of_eval_zero (p : Poly)
    (hz : ∀ x : RatQ, RatQ.Equiv (polyEval p x) RatQ.zero) :
    polyTrim p = [] := by
  by_cases hnil : polyTrim p = []
  · exact hnil
  · exfalso
    have hlnz : lastNonzero (polyTrim p) := lastNonzero_polyTrim hnil
    rcases polyEval_eventually_absGe (polyTrim p) hlnz with ⟨eps, B, heps_pos, hge⟩
    have hB := hge B (Nat.le_refl B)
    have hzero : RatQ.Equiv (polyEval (polyTrim p) (RatQ.ofInt B)) RatQ.zero :=
      RatQ.equiv_trans (polyEval_trim p (RatQ.ofInt B)) (hz (RatQ.ofInt B))
    have hge0 : absGe RatQ.zero eps := absGe_of_equiv hzero hB
    unfold absGe RatQ.zero at hge0
    dsimp only at hge0
    have h0 : (0 : Int).natAbs = 0 := rfl
    rw [h0, Nat.zero_mul, Nat.one_mul] at hge0
    have hpos : eps.num.natAbs > 0 := Int.natAbs_pos.mpr (by omega)
    omega

/-- Executable checker mirroring `math_cert_legacy::poly_q::check_poly_div_q`. -/
def checkPolyDiv (dividend divisor quotient remainder : PolyExpr) (bW qW rW : Poly) : Bool :=
  (!bW.isEmpty) &&
  (rW.length < bW.length) &&
  witnessCanonical bW &&
  witnessCanonical qW &&
  witnessCanonical rW &&
  exprCanonical dividend &&
  exprCanonical divisor &&
  exprCanonical quotient &&
  exprCanonical remainder &&
  (normalize divisor == bW) &&
  (normalize quotient == qW) &&
  (normalize remainder == rW) &&
  (normalize dividend == polyTrim (polyAdd (polyMul bW qW) rW))

/--
  Soundness Theorem for `PolyDivQ`:
  If `checkPolyDiv dividend divisor quotient remainder bW qW rW = true`, then:
  1. `bW ≠ []` (nonzero divisor),
  2. `rW.length < bW.length` (Euclidean degree bound: `R = 0 ∨ deg(R) < deg(B)`), and
  3. for every `x ∈ Q`, `dividend(x) = divisor(x) * quotient(x) + remainder(x)`.
-/
theorem checkPolyDiv_sound
    (dividend divisor quotient remainder : PolyExpr) (bW qW rW : Poly)
    (h_ok : checkPolyDiv dividend divisor quotient remainder bW qW rW = true) :
    bW ≠ [] ∧
    rW.length < bW.length ∧
    ∀ x : RatQ,
      RatQ.Equiv (eval x dividend)
        (RatQ.add (RatQ.mul (eval x divisor) (eval x quotient)) (eval x remainder)) := by
  unfold checkPolyDiv at h_ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, beq_iff_eq] at h_ok
  rcases h_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb_ne, hr_lt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h_b⟩, h_q⟩, h_r⟩, h_a⟩
  refine ⟨hb_ne, hr_lt, ?_⟩
  intro x
  have ea := normalize_sound dividend x
  have eb := normalize_sound divisor x
  have eq_ := normalize_sound quotient x
  have er := normalize_sound remainder x
  rw [h_a] at ea
  rw [h_b] at eb
  rw [h_q] at eq_
  rw [h_r] at er
  have h1 : RatQ.Equiv (eval x dividend) (polyEval (polyAdd (polyMul bW qW) rW) x) :=
    RatQ.equiv_trans (RatQ.equiv_symm ea) (polyEval_trim _ x)
  have h2 : RatQ.Equiv (polyEval (polyAdd (polyMul bW qW) rW) x)
      (RatQ.add (RatQ.mul (polyEval bW x) (polyEval qW x)) (polyEval rW x)) :=
    RatQ.equiv_trans (polyEval_add _ _ x)
      (RatQ.add_congr (polyEval_mul bW qW x) (RatQ.equiv_refl _))
  have h3 : RatQ.Equiv
      (RatQ.add (RatQ.mul (polyEval bW x) (polyEval qW x)) (polyEval rW x))
      (RatQ.add (RatQ.mul (eval x divisor) (eval x quotient)) (eval x remainder)) :=
    RatQ.add_congr (RatQ.mul_congr eb eq_) er
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 h3)

private theorem rat_sub_eq_zero_iff {a b : RatQ} :
    RatQ.Equiv (RatQ.sub a b) RatQ.zero ↔ RatQ.Equiv a b := by
  constructor
  · intro h
    have hraw := RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_equiv_raw a (RatQ.neg b))) h
    unfold RatQ.Equiv RatQ.zero RatQ.neg at hraw
    unfold RatQ.Equiv
    dsimp only at hraw
    simp only [Int.neg_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul] at hraw
    omega
  · intro h
    have hraw := RatQ.add_equiv_raw a (RatQ.neg b)
    apply RatQ.equiv_trans hraw
    unfold RatQ.Equiv RatQ.zero RatQ.neg
    unfold RatQ.Equiv at h
    dsimp only
    simp only [Int.neg_mul, Int.ofNat_one, Int.mul_one, Int.zero_mul]
    omega

private theorem rat_div_rearrange (b q1 r1 q2 r2 : RatQ)
    (heq : RatQ.Equiv (RatQ.add (RatQ.mul b q1) r1) (RatQ.add (RatQ.mul b q2) r2)) :
    RatQ.Equiv (RatQ.sub (RatQ.mul b (RatQ.sub q1 q2)) (RatQ.sub r2 r1)) RatQ.zero := by
  have hm1 := RatQ.mul_equiv_raw b q1
  have hm2 := RatQ.mul_equiv_raw b q2
  have hl := RatQ.equiv_trans (RatQ.add_congr hm1 (RatQ.equiv_refl r1)) (RatQ.add_equiv_raw _ r1)
  have hr := RatQ.equiv_trans (RatQ.add_congr hm2 (RatQ.equiv_refl r2)) (RatQ.add_equiv_raw _ r2)
  have heq_raw := RatQ.equiv_trans (RatQ.equiv_symm hl) (RatQ.equiv_trans heq hr)
  have hdq := RatQ.add_equiv_raw q1 (RatQ.neg q2)
  have hbdq := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl b) hdq) (RatQ.mul_equiv_raw b _)
  have hdr := RatQ.add_equiv_raw r2 (RatQ.neg r1)
  have hfull := RatQ.equiv_trans
    (RatQ.add_congr hbdq (RatQ.neg_congr hdr))
    (RatQ.add_equiv_raw _ _)
  apply RatQ.equiv_trans hfull
  unfold RatQ.Equiv at heq_raw
  unfold RatQ.Equiv RatQ.zero RatQ.neg
  dsimp only at heq_raw ⊢
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] at heq_raw ⊢
  have hbpos : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have heq_b :
      (b.num * (q1.num * (q2.den : Int) + -(q2.num * (q1.den : Int))) * ((r2.den : Int) * (r1.den : Int)) +
      -(r2.num * (r1.den : Int) + -(r1.num * (r2.den : Int))) * ((b.den : Int) * ((q1.den : Int) * (q2.den : Int)))) * (b.den : Int)
      = 0 := by
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    have t1 : b.num * (q1.num * (q2.den : Int)) * ((r2.den : Int) * (r1.den : Int)) * (b.den : Int)
        = b.num * q1.num * (r1.den : Int) * ((b.den : Int) * (q2.den : Int) * (r2.den : Int)) := by ac_rfl
    have t2 : b.num * (q2.num * (q1.den : Int)) * ((r2.den : Int) * (r1.den : Int)) * (b.den : Int)
        = b.num * q2.num * (r2.den : Int) * ((b.den : Int) * (q1.den : Int) * (r1.den : Int)) := by ac_rfl
    have t3 : r2.num * (r1.den : Int) * ((b.den : Int) * ((q1.den : Int) * (q2.den : Int))) * (b.den : Int)
        = r2.num * ((b.den : Int) * (q2.den : Int)) * ((b.den : Int) * (q1.den : Int) * (r1.den : Int)) := by ac_rfl
    have t4 : r1.num * (r2.den : Int) * ((b.den : Int) * ((q1.den : Int) * (q2.den : Int))) * (b.den : Int)
        = r1.num * ((b.den : Int) * (q1.den : Int)) * ((b.den : Int) * (q2.den : Int) * (r2.den : Int)) := by ac_rfl
    omega
  have hz := int_eq_zero_of_mul_right hbpos heq_b
  simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg] at hz
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]
  exact hz

/--
  Euclidean Uniqueness Theorem for `PolyDivQ`:
  Any two accepted certificates for the same `dividend` and `divisor` must agree
  on both quotient and remainder at every rational `x ∈ Q`.
-/
theorem checkPolyDiv_unique
    (dividend divisor q1 r1 q2 r2 : PolyExpr)
    (bW q1W r1W q2W r2W : Poly)
    (h1 : checkPolyDiv dividend divisor q1 r1 bW q1W r1W = true)
    (h2 : checkPolyDiv dividend divisor q2 r2 bW q2W r2W = true) :
    ∀ x : RatQ,
      RatQ.Equiv (eval x q1) (eval x q2) ∧ RatQ.Equiv (eval x r1) (eval x r2) := by
  have hs1 := checkPolyDiv_sound dividend divisor q1 r1 bW q1W r1W h1
  have hs2 := checkPolyDiv_sound dividend divisor q2 r2 bW q2W r2W h2
  unfold checkPolyDiv at h1 h2
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, beq_iff_eq] at h1 h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb_ne, hr1_lt⟩, hb_can⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h_b1⟩, h_q1⟩, h_r1⟩, _⟩
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hr2_lt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h_q2⟩, h_r2⟩, _⟩
  let d := polyTrim (polySub q1W q2W)
  let s := polyTrim (polySub r2W r1W)
  have hd_nil : d = [] := by
    by_cases hdn : d = []
    · exact hdn
    · exfalso
      have hb_lnz : lastNonzero bW := lastNonzero_of_witnessCanonical hb_can hb_ne
      have hd_lnz : lastNonzero d := lastNonzero_polyTrim hdn
      have ⟨hmul_len, hmul_lnz⟩ := polyMul_length_and_last bW d hb_lnz hd_lnz
      have hs_len : s.length < (polyMul bW d).length := by
        have h1' : s.length ≤ (polySub r2W r1W).length := polyTrim_length_le _
        have h2' : (polySub r2W r1W).length ≤ max r2W.length r1W.length := polySub_length_le _ _
        have hd_pos : d.length ≥ 1 := by
          cases hd_eq : d with
          | nil => exact absurd hd_eq hdn
          | cons _ _ => simp
        omega
      have hneg_len : (polyNeg s).length < (polyMul bW d).length := by
        rw [polyNeg_length]; exact hs_len
      have ⟨_, hsub_last⟩ := polyAdd_length_and_last_of_gt (polyMul bW d) (polyNeg s) hneg_len
      have hsub_lnz : lastNonzero (polySub (polyMul bW d) s) := by
        unfold polySub lastNonzero
        rw [hsub_last]
        exact hmul_lnz
      have hsub_eval_zero : ∀ x : RatQ,
          RatQ.Equiv (polyEval (polySub (polyMul bW d) s) x) RatQ.zero := by
        intro x
        have heq_a : RatQ.Equiv
            (RatQ.add (RatQ.mul (eval x divisor) (eval x q1)) (eval x r1))
            (RatQ.add (RatQ.mul (eval x divisor) (eval x q2)) (eval x r2)) :=
          RatQ.equiv_trans (RatQ.equiv_symm (hs1.2.2 x)) (hs2.2.2 x)
        have hrearr := rat_div_rearrange
          (eval x divisor) (eval x q1) (eval x r1) (eval x q2) (eval x r2) heq_a
        have eb := normalize_sound divisor x; rw [h_b1] at eb
        have eq1 := normalize_sound q1 x; rw [h_q1] at eq1
        have eq2 := normalize_sound q2 x; rw [h_q2] at eq2
        have er1 := normalize_sound r1 x; rw [h_r1] at er1
        have er2 := normalize_sound r2 x; rw [h_r2] at er2
        have ed : RatQ.Equiv (polyEval d x) (RatQ.sub (eval x q1) (eval x q2)) :=
          RatQ.equiv_trans (polyEval_trim _ x)
            (RatQ.equiv_trans (polyEval_sub q1W q2W x) (RatQ.sub_congr eq1 eq2))
        have es : RatQ.Equiv (polyEval s x) (RatQ.sub (eval x r2) (eval x r1)) :=
          RatQ.equiv_trans (polyEval_trim _ x)
            (RatQ.equiv_trans (polyEval_sub r2W r1W x) (RatQ.sub_congr er2 er1))
        have ebd : RatQ.Equiv (polyEval (polyMul bW d) x)
            (RatQ.mul (eval x divisor) (RatQ.sub (eval x q1) (eval x q2))) :=
          RatQ.equiv_trans (polyEval_mul bW d x) (RatQ.mul_congr eb ed)
        have efull : RatQ.Equiv (polyEval (polySub (polyMul bW d) s) x)
            (RatQ.sub (RatQ.mul (eval x divisor) (RatQ.sub (eval x q1) (eval x q2)))
              (RatQ.sub (eval x r2) (eval x r1))) :=
          RatQ.equiv_trans (polyEval_sub _ _ x) (RatQ.sub_congr ebd es)
        exact RatQ.equiv_trans efull hrearr
      have htrim_nil := polyTrim_eq_nil_of_eval_zero (polySub (polyMul bW d) s) hsub_eval_zero
      rw [polyTrim_eq_self_of_lastNonzero hsub_lnz] at htrim_nil
      exact lastNonzero_ne_nil hsub_lnz htrim_nil
  intro x
  have eq1 := normalize_sound q1 x; rw [h_q1] at eq1
  have eq2 := normalize_sound q2 x; rw [h_q2] at eq2
  have hsub_q : RatQ.Equiv (RatQ.sub (eval x q1) (eval x q2)) RatQ.zero := by
    have h1' : RatQ.Equiv (RatQ.sub (eval x q1) (eval x q2)) (polyEval (polySub q1W q2W) x) :=
      RatQ.equiv_symm (RatQ.equiv_trans (polyEval_sub q1W q2W x) (RatQ.sub_congr eq1 eq2))
    have h2' : RatQ.Equiv (polyEval (polySub q1W q2W) x) (polyEval d x) :=
      RatQ.equiv_symm (polyEval_trim (polySub q1W q2W) x)
    rw [hd_nil] at h2'
    exact RatQ.equiv_trans h1' h2'
  have hq_eq : RatQ.Equiv (eval x q1) (eval x q2) := rat_sub_eq_zero_iff.mp hsub_q
  have hr_eq : RatQ.Equiv (eval x r1) (eval x r2) := by
    have heq_a : RatQ.Equiv
        (RatQ.add (RatQ.mul (eval x divisor) (eval x q1)) (eval x r1))
        (RatQ.add (RatQ.mul (eval x divisor) (eval x q2)) (eval x r2)) :=
      RatQ.equiv_trans (RatQ.equiv_symm (hs1.2.2 x)) (hs2.2.2 x)
    have hmul_eq : RatQ.Equiv (RatQ.mul (eval x divisor) (eval x q1))
        (RatQ.mul (eval x divisor) (eval x q2)) :=
      RatQ.mul_congr (RatQ.equiv_refl _) hq_eq
    have hsame : RatQ.Equiv
        (RatQ.add (RatQ.mul (eval x divisor) (eval x q2)) (eval x r1))
        (RatQ.add (RatQ.mul (eval x divisor) (eval x q2)) (eval x r2)) :=
      RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_symm hmul_eq) (RatQ.equiv_refl _)) heq_a
    have hsub_r : RatQ.Equiv (RatQ.sub (eval x r1) (eval x r2)) RatQ.zero := by
      have hre := rat_div_rearrange (eval x divisor) (eval x q2) (eval x r1) (eval x q2) (eval x r2) hsame
      have hq0 : RatQ.Equiv (RatQ.sub (eval x q2) (eval x q2)) RatQ.zero :=
        rat_sub_eq_zero_iff.mpr (RatQ.equiv_refl _)
      have hbq0 : RatQ.Equiv (RatQ.mul (eval x divisor) (RatQ.sub (eval x q2) (eval x q2))) RatQ.zero :=
        RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) hq0) (RatQ.mul_zero _)
      have hneg_r : RatQ.Equiv (RatQ.neg (RatQ.sub (eval x r2) (eval x r1))) RatQ.zero := by
        have hstep : RatQ.Equiv
            (RatQ.sub (RatQ.mul (eval x divisor) (RatQ.sub (eval x q2) (eval x q2)))
              (RatQ.sub (eval x r2) (eval x r1)))
            (RatQ.neg (RatQ.sub (eval x r2) (eval x r1))) := by
          unfold RatQ.sub
          exact RatQ.equiv_trans (RatQ.add_congr hbq0 (RatQ.equiv_refl _)) (RatQ.zero_add _)
        exact RatQ.equiv_trans (RatQ.equiv_symm hstep) hre
      have hswap : RatQ.Equiv (RatQ.sub (eval x r1) (eval x r2))
          (RatQ.neg (RatQ.sub (eval x r2) (eval x r1))) := by
        have h1' := RatQ.add_equiv_raw (eval x r1) (RatQ.neg (eval x r2))
        have h2' := RatQ.neg_congr (RatQ.add_equiv_raw (eval x r2) (RatQ.neg (eval x r1)))
        apply RatQ.equiv_trans h1'
        apply RatQ.equiv_symm
        apply RatQ.equiv_trans h2'
        unfold RatQ.Equiv RatQ.neg
        dsimp only
        rw [Nat.mul_comm (eval x r2).den (eval x r1).den]
        simp only [Int.neg_mul, Int.add_mul]
        omega
      exact RatQ.equiv_trans hswap hneg_r
    exact rat_sub_eq_zero_iff.mp hsub_r
  exact ⟨hq_eq, hr_eq⟩

end RustMath.Cert
