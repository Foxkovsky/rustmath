/-
  RustMath v4.3 Micro-TCB Lean 4 Extension:
  Formal soundness AND completeness proof for split rational polynomial inequality
  sign-interval certificates (`PolySignIntervalQ`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyRootCert

namespace RustMath.Cert

namespace RatQ

def sign (a : RatQ) : Int :=
  if a.num < 0 then -1 else if a.num = 0 then 0 else 1

def lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def blt (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

theorem blt_iff (a b : RatQ) : blt a b = true ↔ lt a b := by
  unfold blt lt
  simp

theorem lt_irrefl (a : RatQ) : ¬ lt a a := by
  unfold lt; omega

theorem lt_trans {a b c : RatQ} (h1 : lt a b) (h2 : lt b c) : lt a c := by
  unfold lt at *
  have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have hc : (c.den : Int) > 0 := Int.natCast_pos.mpr c.den_pos
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have m3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have eq1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
    omega
  by_cases hlt : a.num * (c.den : Int) < c.num * (a.den : Int)
  · exact hlt
  · have hle : c.num * (a.den : Int) ≤ a.num * (c.den : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hb)
    omega

theorem lt_of_equiv_left {a a' b : RatQ} (heq : Equiv a a') (hlt : lt a b) : lt a' b := by
  unfold Equiv lt at *
  have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have ha' : (a'.den : Int) > 0 := Int.natCast_pos.mpr a'.den_pos
  have m1 : a.num * (b.den : Int) * (a'.den : Int) < b.num * (a.den : Int) * (a'.den : Int) :=
    Int.mul_lt_mul_of_pos_right hlt ha'
  have m2 : a'.num * (b.den : Int) * (a.den : Int) < b.num * (a'.den : Int) * (a.den : Int) := by
    have e1 : a'.num * (b.den : Int) * (a.den : Int) = (a'.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
    have e2 : a.num * (b.den : Int) * (a'.den : Int) = (a.num * (a'.den : Int)) * (b.den : Int) := by ac_rfl
    have e3 : b.num * (a.den : Int) * (a'.den : Int) = b.num * (a'.den : Int) * (a.den : Int) := by ac_rfl
    rw [e1, ← heq, ← e2, ← e3]
    exact m1
  by_cases hlt' : a'.num * (b.den : Int) < b.num * (a'.den : Int)
  · exact hlt'
  · have hle : b.num * (a'.den : Int) ≤ a'.num * (b.den : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt ha)
    omega

theorem lt_of_equiv_right {a b b' : RatQ} (heq : Equiv b b') (hlt : lt a b) : lt a b' := by
  unfold Equiv lt at *
  have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have hb' : (b'.den : Int) > 0 := Int.natCast_pos.mpr b'.den_pos
  have m1 : a.num * (b.den : Int) * (b'.den : Int) < b.num * (a.den : Int) * (b'.den : Int) :=
    Int.mul_lt_mul_of_pos_right hlt hb'
  have m2 : a.num * (b'.den : Int) * (b.den : Int) < b'.num * (a.den : Int) * (b.den : Int) := by
    have e1 : a.num * (b'.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (b'.den : Int) := by ac_rfl
    have e2 : b.num * (a.den : Int) * (b'.den : Int) = (b.num * (b'.den : Int)) * (a.den : Int) := by ac_rfl
    have e3 : b'.num * (a.den : Int) * (b.den : Int) = (b'.num * (b.den : Int)) * (a.den : Int) := by ac_rfl
    rw [e1, e3, ← heq, ← e2]
    exact m1
  by_cases hlt' : a.num * (b'.den : Int) < b'.num * (a.den : Int)
  · exact hlt'
  · have hle : b'.num * (a.den : Int) ≤ a.num * (b'.den : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hb)
    omega

theorem le_iff_lt_or_equiv (a b : RatQ) : le a b ↔ lt a b ∨ Equiv a b := by
  unfold le lt Equiv; omega

theorem trichotomy (a b : RatQ) : lt a b ∨ Equiv a b ∨ lt b a := by
  unfold lt Equiv; omega

theorem sign_equiv {a b : RatQ} (h : Equiv a b) : sign a = sign b := by
  unfold Equiv at h
  have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  unfold sign
  split
  · next hneg =>
    have hmul : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg hb
    have hbneg : b.num < 0 := by
      by_cases hbn : b.num < 0
      · exact hbn
      · have hnn : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt ha)
        omega
    simp [hbneg]
  · next hnn =>
    split
    · next hz =>
      have hbz : b.num = 0 := by
        rw [hz, Int.zero_mul] at h
        exact (Int.mul_eq_zero.mp h.symm).resolve_right (by omega)
      simp [hbz]
    · next hpos =>
      have hmul : 0 < a.num * (b.den : Int) := Int.mul_pos (by omega) hb
      have hbpos : 0 < b.num := by
        by_cases hbp : 0 < b.num
        · exact hbp
        · have hnp : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt ha)
          omega
      have h1 : ¬ b.num < 0 := by omega
      have h2 : ¬ b.num = 0 := by omega
      simp [h1, h2]

theorem sign_mul (a b : RatQ) : sign (mul a b) = sign a * sign b := by
  rw [sign_equiv (mul_equiv_raw a b)]
  unfold sign
  dsimp only
  by_cases ha0 : a.num = 0
  · simp [ha0]
  · by_cases hb0 : b.num = 0
    · simp [hb0]
    · by_cases han : a.num < 0 <;> by_cases hbn : b.num < 0
      · have hp : 0 < a.num * b.num := Int.mul_pos_of_neg_of_neg han hbn
        have h1 : ¬ a.num * b.num < 0 := by omega
        have h2 : ¬ a.num * b.num = 0 := by omega
        simp [han, hbn, h1, h2]
      · have hn : a.num * b.num < 0 := Int.mul_neg_of_neg_of_pos han (by omega)
        simp [han, hbn, hb0, hn]
      · have hn : a.num * b.num < 0 := Int.mul_neg_of_pos_of_neg (by omega) hbn
        simp [han, hbn, ha0, hn]
      · have hp : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
        have h1 : ¬ a.num * b.num < 0 := by omega
        have h2 : ¬ a.num * b.num = 0 := by omega
        simp [han, hbn, ha0, hb0, h1, h2]

def signPow (s : Int) : Nat → Int
  | 0 => 1
  | n + 1 => signPow s n * s

theorem sign_pow (a : RatQ) : ∀ n, sign (pow a n) = signPow (sign a) n
  | 0 => by simp [pow, sign, one, signPow]
  | n + 1 => by
      change sign (mul (pow a n) a) = signPow (sign a) n * sign a
      rw [sign_mul, sign_pow a n]

theorem sign_sub (a b : RatQ) :
    (sign (sub a b) = -1 ↔ lt a b) ∧
    (sign (sub a b) = 0 ↔ Equiv a b) ∧
    (sign (sub a b) = 1 ↔ lt b a) := by
  unfold sub
  rw [sign_equiv (add_equiv_raw a (neg b))]
  unfold sign lt Equiv neg
  dsimp only
  simp only [Int.neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> split at * <;> omega
  · constructor <;> intro h <;> split at * <;> omega
  · constructor <;> intro h <;> split at * <;> omega

theorem sign_sub_lt {a b : RatQ} (h : lt a b) : sign (sub a b) = -1 :=
  (sign_sub a b).1.mpr h

theorem sign_sub_gt {a b : RatQ} (h : lt b a) : sign (sub a b) = 1 :=
  (sign_sub a b).2.2.mpr h

theorem sign_sub_eq {a b : RatQ} (h : Equiv a b) : sign (sub a b) = 0 :=
  (sign_sub a b).2.1.mpr h

end RatQ

inductive RelOp where
  | lt | le | gt | ge
deriving DecidableEq, Repr

def holdsRel (op : RelOp) (a b : RatQ) : Prop :=
  match op with
  | .lt => RatQ.lt a b
  | .le => RatQ.le a b
  | .gt => RatQ.lt b a
  | .ge => RatQ.le b a

def signMatches (op : RelOp) (s : Int) : Bool :=
  match op with
  | .lt => s < 0
  | .le => s ≤ 0
  | .gt => s > 0
  | .ge => s ≥ 0

theorem holdsRel_iff_signMatches (op : RelOp) (a b : RatQ) :
    holdsRel op a b ↔ signMatches op (RatQ.sign (RatQ.sub a b)) = true := by
  have hsub := RatQ.sign_sub a b
  have htri := RatQ.trichotomy a b
  cases op with
  | lt =>
    unfold holdsRel signMatches
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [hsub.1.mpr h]; omega
    · intro h; rcases htri with hlt | heq | hgt
      · exact hlt
      · rw [hsub.2.1.mpr heq] at h; omega
      · rw [hsub.2.2.mpr hgt] at h; omega
  | le =>
    unfold holdsRel signMatches
    rw [RatQ.le_iff_lt_or_equiv]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rcases h with hlt | heq
      · rw [hsub.1.mpr hlt]; omega
      · rw [hsub.2.1.mpr heq]; omega
    · intro h; rcases htri with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · rw [hsub.2.2.mpr hgt] at h; omega
  | gt =>
    unfold holdsRel signMatches
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [hsub.2.2.mpr h]; omega
    · intro h; rcases htri with hlt | heq | hgt
      · rw [hsub.1.mpr hlt] at h; omega
      · rw [hsub.2.1.mpr heq] at h; omega
      · exact hgt
  | ge =>
    unfold holdsRel signMatches
    rw [RatQ.le_iff_lt_or_equiv b a]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rcases h with hgt | heq
      · rw [hsub.2.2.mpr hgt]; omega
      · rw [hsub.2.1.mpr (RatQ.equiv_symm heq)]; omega
    · intro h; rcases htri with hlt | heq | hgt
      · rw [hsub.1.mpr hlt] at h; omega
      · exact Or.inr (RatQ.equiv_symm heq)
      · exact Or.inl hgt

def factorSign (lead : RatQ) : List RootFactor → RatQ → Int
  | [], _ => RatQ.sign lead
  | f :: fs, x => factorSign lead fs x * RatQ.signPow (RatQ.sign (RatQ.sub x f.root)) f.mult

theorem sign_polyFromFactors (lead : RatQ) : ∀ (fs : List RootFactor) (x : RatQ),
    RatQ.sign (polyEval (polyFromFactors lead fs) x) = factorSign lead fs x
  | [], x => by
      simp only [polyFromFactors, factorSign]
      have h0 := RatQ.equiv_trans (polyEval_trim [lead] x)
        (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl lead) (RatQ.mul_zero x)) (RatQ.add_zero lead))
      exact RatQ.sign_equiv h0
  | f :: fs, x => by
      change RatQ.sign (polyEval (polyTrim (polyMul (polyPow (linearPoly f.root) f.mult) (polyFromFactors lead fs))) x) = _
      have hev : RatQ.Equiv
          (polyEval (polyTrim (polyMul (polyPow (linearPoly f.root) f.mult) (polyFromFactors lead fs))) x)
          (RatQ.mul (RatQ.pow (RatQ.sub x f.root) f.mult) (polyEval (polyFromFactors lead fs) x)) := by
        apply RatQ.equiv_trans (polyEval_trim _ x)
        apply RatQ.equiv_trans (polyEval_mul _ _ x)
        apply RatQ.mul_congr _ (RatQ.equiv_refl _)
        exact RatQ.equiv_trans (polyEval_pow _ _ x) (RatQ.pow_congr (polyEval_linearPoly f.root x) f.mult)
      rw [RatQ.sign_equiv hev, RatQ.sign_mul, RatQ.sign_pow, sign_polyFromFactors lead fs x, Int.mul_comm]
      rfl

theorem signPow_one : ∀ n, RatQ.signPow 1 n = 1
  | 0 => rfl
  | n + 1 => by simp [RatQ.signPow, signPow_one n]

theorem signPow_zero : ∀ n, n > 0 → RatQ.signPow 0 n = 0
  | 0, h => by omega
  | n + 1, _ => by simp [RatQ.signPow]

def negParity (m : Nat) : Int :=
  if m % 2 = 1 then -1 else 1

theorem signPow_neg_one : ∀ n, RatQ.signPow (-1) n = negParity n
  | 0 => rfl
  | n + 1 => by
      unfold RatQ.signPow
      rw [signPow_neg_one n]
      unfold negParity
      split <;> split <;> omega

structure RatBound where
  val : Option RatQ
  closed : Bool
deriving DecidableEq, Repr

structure RatInterval where
  lo : RatBound
  hi : RatBound
deriving DecidableEq, Repr

def aboveBound (b : RatBound) (x : RatQ) : Prop :=
  match b.val with
  | none => True
  | some r => if b.closed then RatQ.le r x else RatQ.lt r x

def belowBound (b : RatBound) (x : RatQ) : Prop :=
  match b.val with
  | none => True
  | some r => if b.closed then RatQ.le x r else RatQ.lt x r

def inInterval (iv : RatInterval) (x : RatQ) : Prop :=
  aboveBound iv.lo x ∧ belowBound iv.hi x

def inIntervals (ivs : List RatInterval) (x : RatQ) : Prop :=
  ∃ iv ∈ ivs, inInterval iv x

def tailParitySign : List RootFactor → Int
  | [] => 1
  | f :: fs => tailParitySign fs * negParity f.mult

def factorsValid : List RootFactor → Bool
  | [] => true
  | [f] => f.root.isCanonical && (f.mult > 0)
  | f1 :: f2 :: fs =>
      f1.root.isCanonical && (f1.mult > 0) &&
      RatQ.blt f1.root f2.root &&
      factorsValid (f2 :: fs)

theorem factorsValid_pos {fs : List RootFactor} (hv : factorsValid fs = true) :
    ∀ f ∈ fs, f.mult > 0 := by
  induction fs with
  | nil => intro f hf; cases hf
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro f hf
      simp only [List.mem_singleton] at hf; subst hf
      unfold factorsValid at hv
      have h2 := (Bool.and_eq_true_iff.mp hv).2
      exact of_decide_eq_true h2
    | cons b tail =>
      unfold factorsValid at hv
      have hr := (Bool.and_eq_true_iff.mp hv).2
      have hl := (Bool.and_eq_true_iff.mp hv).1
      have ha_pos : a.mult > 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl).1).2
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hmem
      · exact ha_pos
      · exact ih hr f hmem

theorem factorsValid_tail {a : RootFactor} {rest : List RootFactor}
    (hv : factorsValid (a :: rest) = true) : factorsValid rest = true := by
  cases rest with
  | nil => rfl
  | cons b tail =>
    unfold factorsValid at hv
    exact (Bool.and_eq_true_iff.mp hv).2

theorem factorsValid_head_lt_all {a : RootFactor} {rest : List RootFactor}
    (hv : factorsValid (a :: rest) = true) : ∀ f ∈ rest, RatQ.lt a.root f.root := by
  induction rest generalizing a with
  | nil => intro f hf; cases hf
  | cons b tail ih =>
    unfold factorsValid at hv
    have hr := (Bool.and_eq_true_iff.mp hv).2
    have hab : RatQ.lt a.root b.root := (RatQ.blt_iff _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact hab
    · exact RatQ.lt_trans hab (ih hr f hmem)

theorem factorSign_all_lt {lead : RatQ} {fs : List RootFactor} {x : RatQ}
    (h : ∀ f ∈ fs, RatQ.lt x f.root) :
    factorSign lead fs x = RatQ.sign lead * tailParitySign fs := by
  induction fs with
  | nil => simp [factorSign, tailParitySign]
  | cons f rest ih =>
    have hf : RatQ.lt x f.root := h f (List.mem_cons_self ..)
    have hrest : ∀ g ∈ rest, RatQ.lt x g.root := fun g hg => h g (List.mem_cons_of_mem f hg)
    simp only [factorSign, tailParitySign, RatQ.sign_sub_lt hf, signPow_neg_one]
    rw [ih hrest]
    ac_rfl

theorem factorSign_all_gt {lead : RatQ} {fs : List RootFactor} {x : RatQ}
    (h : ∀ f ∈ fs, RatQ.lt f.root x) :
    factorSign lead fs x = RatQ.sign lead := by
  induction fs with
  | nil => simp [factorSign]
  | cons f rest ih =>
    have hf : RatQ.lt f.root x := h f (List.mem_cons_self ..)
    have hrest : ∀ g ∈ rest, RatQ.lt g.root x := fun g hg => h g (List.mem_cons_of_mem f hg)
    simp only [factorSign, RatQ.sign_sub_gt hf, signPow_one, Int.mul_one]
    exact ih hrest

theorem factorSign_at_root {lead : RatQ} {fs : List RootFactor} {x : RatQ}
    (hv : ∀ f ∈ fs, f.mult > 0) (hm : ∃ f ∈ fs, RatQ.Equiv x f.root) :
    factorSign lead fs x = 0 := by
  induction fs with
  | nil => rcases hm with ⟨_, hf, _⟩; cases hf
  | cons f rest ih =>
    rcases hm with ⟨g, hg, heq⟩
    rcases List.mem_cons.mp hg with rfl | hmem
    · have hpos : g.mult > 0 := hv g (List.mem_cons_self ..)
      simp only [factorSign, RatQ.sign_sub_eq heq, signPow_zero g.mult hpos, Int.mul_zero]
    · have h0 := ih (fun u hu => hv u (List.mem_cons_of_mem f hu)) ⟨g, hmem, heq⟩
      simp only [factorSign, h0, Int.zero_mul]

/-- Builds uncoalesced open cells and closed root points for `op` over sorted `factors`. -/
def buildCells (op : RelOp) (lead : RatQ) (lo : Option RatQ) : List RootFactor → List RatInterval
  | [] =>
      if signMatches op (RatQ.sign lead) then
        [⟨⟨lo, false⟩, ⟨none, false⟩⟩]
      else []
  | f :: fs =>
      let cell :=
        if signMatches op (RatQ.sign lead * tailParitySign (f :: fs)) then
          [⟨⟨lo, false⟩, ⟨some f.root, false⟩⟩]
        else []
      let pt :=
        if signMatches op 0 then
          [⟨⟨some f.root, true⟩, ⟨some f.root, true⟩⟩]
        else []
      cell ++ pt ++ buildCells op lead (some f.root) fs

theorem le_of_lt {a b : RatQ} (h : RatQ.lt a b) : RatQ.le a b :=
  (RatQ.le_iff_lt_or_equiv a b).mpr (Or.inl h)

theorem le_trans {a b c : RatQ} (h1 : RatQ.le a b) (h2 : RatQ.le b c) : RatQ.le a c := by
  rw [RatQ.le_iff_lt_or_equiv] at *
  rcases h1 with hlt1 | heq1 <;> rcases h2 with hlt2 | heq2
  · exact Or.inl (RatQ.lt_trans hlt1 hlt2)
  · exact Or.inl (RatQ.lt_of_equiv_right heq2 hlt1)
  · exact Or.inl (RatQ.lt_of_equiv_left (RatQ.equiv_symm heq1) hlt2)
  · exact Or.inr (RatQ.equiv_trans heq1 heq2)

theorem not_lt_of_le {a b : RatQ} (hle : RatQ.le a b) (hlt : RatQ.lt b a) : False := by
  rw [RatQ.le_iff_lt_or_equiv] at hle
  rcases hle with h1 | h2
  · exact RatQ.lt_irrefl a (RatQ.lt_trans h1 hlt)
  · exact RatQ.lt_irrefl a (RatQ.lt_of_equiv_left (RatQ.equiv_symm h2) hlt)

theorem buildCells_lower_bound (op : RelOp) (lead : RatQ) :
    ∀ (fs : List RootFactor) (b x : RatQ),
      factorsValid fs = true →
      (∀ f ∈ fs, RatQ.lt b f.root) →
      inIntervals (buildCells op lead (some b) fs) x →
      RatQ.lt b x
  | [], b, x, _, _, ⟨iv, hiv, hxin⟩ => by
      unfold buildCells at hiv
      split at hiv
      · simp only [List.mem_singleton] at hiv; subst hiv
        exact hxin.1
      · cases hiv
  | f :: fs, b, x, hv, hb, ⟨iv, hiv, hxin⟩ => by
      unfold buildCells at hiv
      simp only [List.mem_append] at hiv
      have hbf : RatQ.lt b f.root := hb f (List.mem_cons_self ..)
      rcases hiv with (hc | hp) | hr
      · split at hc
        · simp only [List.mem_singleton] at hc; subst hc
          exact hxin.1
        · cases hc
      · split at hp
        · simp only [List.mem_singleton] at hp; subst hp
          have hfx : RatQ.le f.root x := hxin.1
          rw [RatQ.le_iff_lt_or_equiv] at hfx
          rcases hfx with h1 | h2
          · exact RatQ.lt_trans hbf h1
          · exact RatQ.lt_of_equiv_right h2 hbf
        · cases hp
      · have hfx := buildCells_lower_bound op lead fs f.root x
          (factorsValid_tail hv) (factorsValid_head_lt_all hv) ⟨iv, hr, hxin⟩
        exact RatQ.lt_trans hbf hfx

theorem in_buildCells_iff (op : RelOp) (lead : RatQ) :
    ∀ (fs : List RootFactor) (lo : Option RatQ) (x : RatQ),
      factorsValid fs = true →
      (∀ r, lo = some r → RatQ.lt r x) →
      (∀ r, lo = some r → ∀ f ∈ fs, RatQ.lt r f.root) →
      (inIntervals (buildCells op lead lo fs) x ↔ signMatches op (factorSign lead fs x) = true)
  | [], lo, x, _, hlo, _ => by
      unfold buildCells factorSign
      by_cases hm : signMatches op (RatQ.sign lead) = true
      · simp only [hm, ↓reduceIte, inIntervals, List.mem_singleton, exists_eq_left, inInterval, belowBound, and_true]
        constructor
        · intro _; trivial
        · intro _
          cases lo with
          | none => trivial
          | some r => exact hlo r rfl
      · have hmf : signMatches op (RatQ.sign lead) = false := Bool.eq_false_iff.mpr hm
        simp [hmf, inIntervals]
  | f :: fs, lo, x, hv, hlo, hlo_fs => by
      unfold buildCells
      have h_pos_all := factorsValid_pos hv
      have h_lt_tail := factorsValid_head_lt_all hv
      have hv_tail := factorsValid_tail hv
      rcases RatQ.trichotomy x f.root with hlt | heq | hgt
      · -- Case 1: x < f.root
        have h_all_lt : ∀ g ∈ f :: fs, RatQ.lt x g.root := by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hm
          · exact hlt
          · exact RatQ.lt_trans hlt (h_lt_tail g hm)
        rw [factorSign_all_lt h_all_lt]
        constructor
        · intro ⟨iv, hiv, hxin⟩
          simp only [List.mem_append] at hiv
          rcases hiv with (hc | hp) | hr
          · split at hc
            · next hmatch => exact hmatch
            · cases hc
          · split at hp
            · simp only [List.mem_singleton] at hp; subst hp
              exact False.elim (not_lt_of_le hxin.1 hlt)
            · cases hp
          · have hfx := buildCells_lower_bound op lead fs f.root x hv_tail h_lt_tail ⟨iv, hr, hxin⟩
            exact False.elim (RatQ.lt_irrefl x (RatQ.lt_trans hlt hfx))
        · intro hmatch
          refine ⟨⟨⟨lo, false⟩, ⟨some f.root, false⟩⟩, ?_, ?_⟩
          · simp only [List.mem_append, hmatch, ↓reduceIte, List.mem_singleton, true_or]
          · constructor
            · cases lo with
              | none => trivial
              | some r => exact hlo r rfl
            · exact hlt
      · -- Case 2: x == f.root
        have h_zero : factorSign lead (f :: fs) x = 0 :=
          factorSign_at_root h_pos_all ⟨f, List.mem_cons_self .., heq⟩
        rw [h_zero]
        constructor
        · intro ⟨iv, hiv, hxin⟩
          simp only [List.mem_append] at hiv
          rcases hiv with (hc | hp) | hr
          · split at hc
            · simp only [List.mem_singleton] at hc; subst hc
              have hlt' : RatQ.lt x f.root := hxin.2
              exact False.elim (RatQ.lt_irrefl f.root (RatQ.lt_of_equiv_left heq hlt'))
            · cases hc
          · split at hp
            · next hmatch => exact hmatch
            · cases hp
          · have hfx := buildCells_lower_bound op lead fs f.root x hv_tail h_lt_tail ⟨iv, hr, hxin⟩
            exact False.elim (RatQ.lt_irrefl f.root (RatQ.lt_of_equiv_right heq hfx))
        · intro hmatch
          refine ⟨⟨⟨some f.root, true⟩, ⟨some f.root, true⟩⟩, ?_, ?_⟩
          · simp only [List.mem_append, hmatch, ↓reduceIte, List.mem_singleton, or_true, true_or]
          · constructor
            · exact (RatQ.le_iff_lt_or_equiv _ _).mpr (Or.inr (RatQ.equiv_symm heq))
            · exact (RatQ.le_iff_lt_or_equiv _ _).mpr (Or.inr heq)
      · -- Case 3: f.root < x
        have h_factor_tail : factorSign lead (f :: fs) x = factorSign lead fs x := by
          simp only [factorSign, RatQ.sign_sub_gt hgt, signPow_one, Int.mul_one]
        rw [h_factor_tail]
        have ih := in_buildCells_iff op lead fs (some f.root) x hv_tail
          (fun r hr => by injection hr with hr'; subst hr'; exact hgt)
          (fun r hr => by injection hr with hr'; subst hr'; exact h_lt_tail)
        constructor
        · intro ⟨iv, hiv, hxin⟩
          simp only [List.mem_append] at hiv
          rcases hiv with (hc | hp) | hr
          · split at hc
            · simp only [List.mem_singleton] at hc; subst hc
              exact False.elim (RatQ.lt_irrefl x (RatQ.lt_trans hxin.2 hgt))
            · cases hc
          · split at hp
            · simp only [List.mem_singleton] at hp; subst hp
              exact False.elim (not_lt_of_le hxin.2 hgt)
            · cases hp
          · exact ih.mp ⟨iv, hr, hxin⟩
        · intro hmatch
          rcases ih.mpr hmatch with ⟨iv, hr, hxin⟩
          exact ⟨iv, List.mem_append_right _ hr, hxin⟩

/-- Adjacent intervals `[a, r)` and `[r, b]` (or `[a, r]` and `(r, b]`) merge into `[a, b]`
    with the exact same set of points in `Q`. -/
def canMerge (a b : RatInterval) : Bool :=
  match a.hi.val, b.lo.val with
  | some r1, some r2 => (r1 == r2) && (a.hi.closed || b.lo.closed)
  | _, _ => false

def coalesceAux (cur : RatInterval) : List RatInterval → List RatInterval
  | [] => [cur]
  | b :: rest =>
      if canMerge cur b then
        coalesceAux ⟨cur.lo, b.hi⟩ rest
      else
        cur :: coalesceAux b rest

def coalesceList : List RatInterval → List RatInterval
  | [] => []
  | a :: rest => coalesceAux a rest

def wellOrderedInterval (iv : RatInterval) : Prop :=
  match iv.lo.val, iv.hi.val with
  | some a, some b => if iv.lo.closed && iv.hi.closed then RatQ.le a b else RatQ.lt a b
  | _, _ => True

theorem merge_inInterval_iff {a b : RatInterval} {x : RatQ}
    (hm : canMerge a b = true)
    (ha : wellOrderedInterval a) (hb : wellOrderedInterval b) :
    inInterval ⟨a.lo, b.hi⟩ x ↔ (inInterval a x ∨ inInterval b x) := by
  unfold canMerge at hm
  cases hahi : a.hi.val with
  | none => simp [hahi] at hm
  | some r1 =>
    cases hblo : b.lo.val with
    | none => simp [hahi, hblo] at hm
    | some r2 =>
      simp only [hahi, hblo, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm
      obtain ⟨rfl, hcl⟩ := hm
      constructor
      · intro ⟨hlo, hhi⟩
        rcases RatQ.trichotomy x r1 with hlt | heq | hgt
        · left
          refine ⟨hlo, ?_⟩
          unfold belowBound; rw [hahi]
          cases a.hi.closed
          · exact hlt
          · exact le_of_lt hlt
        · rcases hcl with hac | hbc
          · left
            refine ⟨hlo, ?_⟩
            unfold belowBound; rw [hahi, hac]; exact (RatQ.le_iff_lt_or_equiv _ _).mpr (Or.inr heq)
          · right
            refine ⟨?_, hhi⟩
            unfold aboveBound; rw [hblo, hbc]; exact (RatQ.le_iff_lt_or_equiv _ _).mpr (Or.inr (RatQ.equiv_symm heq))
        · right
          refine ⟨?_, hhi⟩
          unfold aboveBound; rw [hblo]
          cases b.lo.closed
          · exact hgt
          · exact le_of_lt hgt
      · intro hor
        rcases hor with ⟨hlo, hhi_a⟩ | ⟨hlo_b, hhi⟩
        · refine ⟨hlo, ?_⟩
          unfold belowBound at hhi_a ⊢
          rw [hahi] at hhi_a
          have hxr : RatQ.le x r1 := by
            cases hac : a.hi.closed <;> rw [hac] at hhi_a
            · exact le_of_lt hhi_a
            · exact hhi_a
          cases hbhi : b.hi.val with
          | none => trivial
          | some u =>
            unfold wellOrderedInterval at hb
            rw [hblo, hbhi] at hb
            cases hbc : b.hi.closed
            · have hru : RatQ.lt r1 u := by
                cases hbl : b.lo.closed <;> simp [hbl, hbc] at hb <;> exact hb
              rw [RatQ.le_iff_lt_or_equiv] at hxr
              rcases hxr with h1 | h2
              · exact RatQ.lt_trans h1 hru
              · exact RatQ.lt_of_equiv_left (RatQ.equiv_symm h2) hru
            · have hru : RatQ.le r1 u := by
                cases hbl : b.lo.closed <;> simp [hbl, hbc] at hb
                · exact le_of_lt hb
                · exact hb
              exact le_trans hxr hru
        · refine ⟨?_, hhi⟩
          unfold aboveBound at hlo_b ⊢
          rw [hblo] at hlo_b
          have hrx : RatQ.le r1 x := by
            cases hbl : b.lo.closed <;> rw [hbl] at hlo_b
            · exact le_of_lt hlo_b
            · exact hlo_b
          cases halo : a.lo.val with
          | none => trivial
          | some l =>
            unfold wellOrderedInterval at ha
            rw [halo, hahi] at ha
            cases halc : a.lo.closed
            · have hlr : RatQ.lt l r1 := by
                cases hac : a.hi.closed <;> simp [halc, hac] at ha <;> exact ha
              rw [RatQ.le_iff_lt_or_equiv] at hrx
              rcases hrx with h1 | h2
              · exact RatQ.lt_trans hlr h1
              · exact RatQ.lt_of_equiv_right h2 hlr
            · have hlr : RatQ.le l r1 := by
                cases hac : a.hi.closed <;> simp [halc, hac] at ha
                · exact le_of_lt ha
                · exact ha
              exact le_trans hlr hrx

theorem merged_wellOrdered {a b : RatInterval}
    (hm : canMerge a b = true)
    (ha : wellOrderedInterval a) (hb : wellOrderedInterval b) :
    wellOrderedInterval ⟨a.lo, b.hi⟩ := by
  unfold canMerge at hm
  cases hahi : a.hi.val with
  | none => simp [hahi] at hm
  | some r1 =>
    cases hblo : b.lo.val with
    | none => simp [hahi, hblo] at hm
    | some r2 =>
      simp only [hahi, hblo, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm
      obtain ⟨rfl, _⟩ := hm
      unfold wellOrderedInterval at ha hb ⊢
      rw [hahi] at ha; rw [hblo] at hb
      cases halo : a.lo.val with
      | none => trivial
      | some l =>
        cases hbhi : b.hi.val with
        | none => trivial
        | some u =>
          rw [halo] at ha; rw [hbhi] at hb
          cases halc : a.lo.closed <;> cases hbhc : b.hi.closed
          · have hlr : RatQ.lt l r1 := by cases hac : a.hi.closed <;> simp [halc, hac] at ha <;> exact ha
            have hru : RatQ.lt r1 u := by cases hbl : b.lo.closed <;> simp [hbl, hbhc] at hb <;> exact hb
            simp [RatQ.lt_trans hlr hru]
          · have hlr : RatQ.lt l r1 := by cases hac : a.hi.closed <;> simp [halc, hac] at ha <;> exact ha
            have hru : RatQ.le r1 u := by
              cases hbl : b.lo.closed <;> simp [hbl, hbhc] at hb
              · exact le_of_lt hb
              · exact hb
            rw [RatQ.le_iff_lt_or_equiv] at hru
            rcases hru with h1 | h2
            · simp [RatQ.lt_trans hlr h1]
            · simp [RatQ.lt_of_equiv_right h2 hlr]
          · have hlr : RatQ.le l r1 := by
              cases hac : a.hi.closed <;> simp [halc, hac] at ha
              · exact le_of_lt ha
              · exact ha
            have hru : RatQ.lt r1 u := by cases hbl : b.lo.closed <;> simp [hbl, hbhc] at hb <;> exact hb
            rw [RatQ.le_iff_lt_or_equiv] at hlr
            rcases hlr with h1 | h2
            · simp [RatQ.lt_trans h1 hru]
            · simp [RatQ.lt_of_equiv_left (RatQ.equiv_symm h2) hru]
          · have hlr : RatQ.le l r1 := by
              cases hac : a.hi.closed <;> simp [halc, hac] at ha
              · exact le_of_lt ha
              · exact ha
            have hru : RatQ.le r1 u := by
              cases hbl : b.lo.closed <;> simp [hbl, hbhc] at hb
              · exact le_of_lt hb
              · exact hb
            simp [le_trans hlr hru]

theorem in_coalesceAux_iff : ∀ (rest : List RatInterval) (cur : RatInterval) (x : RatQ),
    wellOrderedInterval cur →
    (∀ iv ∈ rest, wellOrderedInterval iv) →
    (inIntervals (coalesceAux cur rest) x ↔ (inInterval cur x ∨ inIntervals rest x))
  | [], cur, x, _, _ => by
      simp [coalesceAux, inIntervals]
  | b :: rest, cur, x, hcur, hrest => by
      have hb : wellOrderedInterval b := hrest b (List.mem_cons_self ..)
      have htail : ∀ iv ∈ rest, wellOrderedInterval iv :=
        fun iv hiv => hrest iv (List.mem_cons_of_mem b hiv)
      unfold coalesceAux
      split
      · next hm =>
        have hmerged := merged_wellOrdered hm hcur hb
        rw [in_coalesceAux_iff rest ⟨cur.lo, b.hi⟩ x hmerged htail]
        rw [merge_inInterval_iff hm hcur hb]
        simp only [inIntervals, List.mem_cons, exists_eq_or_imp, or_assoc]
      · next _ =>
        simp only [inIntervals, List.mem_cons, exists_eq_or_imp]
        have ih := in_coalesceAux_iff rest b x hb htail
        simp only [inIntervals] at ih
        rw [ih]

theorem in_coalesceList_iff (ivs : List RatInterval) (x : RatQ)
    (hwo : ∀ iv ∈ ivs, wellOrderedInterval iv) :
    inIntervals (coalesceList ivs) x ↔ inIntervals ivs x := by
  cases ivs with
  | nil => simp [coalesceList]
  | cons a rest =>
      have ha : wellOrderedInterval a := hwo a (List.mem_cons_self ..)
      have hrest : ∀ iv ∈ rest, wellOrderedInterval iv :=
        fun iv hiv => hwo iv (List.mem_cons_of_mem a hiv)
      unfold coalesceList
      rw [in_coalesceAux_iff rest a x ha hrest]
      simp only [inIntervals, List.mem_cons, exists_eq_or_imp]

theorem buildCells_wellOrdered (op : RelOp) (lead : RatQ) :
    ∀ (fs : List RootFactor) (lo : Option RatQ),
      factorsValid fs = true →
      (∀ r, lo = some r → ∀ f ∈ fs, RatQ.lt r f.root) →
      ∀ iv ∈ buildCells op lead lo fs, wellOrderedInterval iv
  | [], lo, _, _ => by
      intro iv hiv
      unfold buildCells at hiv
      split at hiv
      · simp only [List.mem_singleton] at hiv; subst hiv; simp [wellOrderedInterval]
      · cases hiv
  | f :: fs, lo, hv, hlo => by
      intro iv hiv
      unfold buildCells at hiv
      simp only [List.mem_append] at hiv
      rcases hiv with (hc | hp) | hr
      · split at hc
        · simp only [List.mem_singleton] at hc; subst hc
          unfold wellOrderedInterval
          cases lo with
          | none => trivial
          | some r => exact hlo r rfl f (List.mem_cons_self ..)
        · cases hc
      · split at hp
        · simp only [List.mem_singleton] at hp; subst hp
          unfold wellOrderedInterval
          simp [(RatQ.le_iff_lt_or_equiv _ _).mpr (Or.inr (RatQ.equiv_refl f.root))]
        · cases hp
      · exact buildCells_wellOrdered op lead fs (some f.root) (factorsValid_tail hv)
          (fun r hr => by injection hr with hr'; subst hr'; exact factorsValid_head_lt_all hv)
          iv hr

def expectedIntervals (op : RelOp) (lead : RatQ) (factors : List RootFactor) : List RatInterval :=
  coalesceList (buildCells op lead none factors)

/-- Executable checker mirroring `math_cert_legacy::ineq_q::check_poly_ineq_q`. -/
def checkPolyIneq
    (op : RelOp) (lhs rhs : PolyExpr) (lead : RatQ)
    (factors : List RootFactor) (claimed : List RatInterval) : Bool :=
  exprCanonical lhs &&
  exprCanonical rhs &&
  lead.isCanonical &&
  (!lead.isZero) &&
  factorsValid factors &&
  (polyTrim (polySub (normalize lhs) (normalize rhs)) == polyFromFactors lead factors) &&
  (claimed == expectedIntervals op lead factors)

/--
  Main Soundness AND Completeness Theorem for `PolySignIntervalQ`:
  If `checkPolyIneq op lhs rhs lead factors claimed = true`, then for EVERY rational `x`,
  `lhs(x) op rhs(x)` holds if and only if `x` lies in one of the claimed canonical intervals.
-/
theorem checkPolyIneq_sound_and_complete
    (op : RelOp) (lhs rhs : PolyExpr) (lead : RatQ)
    (factors : List RootFactor) (claimed : List RatInterval)
    (h_ok : checkPolyIneq op lhs rhs lead factors claimed = true) :
    ∀ x : RatQ, holdsRel op (eval x lhs) (eval x rhs) ↔ inIntervals claimed x := by
  unfold checkPolyIneq at h_ok
  have h7 := (Bool.and_eq_true_iff.mp h_ok).2
  have r6 := (Bool.and_eq_true_iff.mp h_ok).1
  have h6 := (Bool.and_eq_true_iff.mp r6).2
  have r5 := (Bool.and_eq_true_iff.mp r6).1
  have hv := (Bool.and_eq_true_iff.mp r5).2
  have h_claimed : claimed = expectedIntervals op lead factors := eq_of_beq h7
  have h_poly : polyTrim (polySub (normalize lhs) (normalize rhs)) = polyFromFactors lead factors :=
    eq_of_beq h6
  intro x
  rw [holdsRel_iff_signMatches]
  have h_eval : RatQ.Equiv
      (RatQ.sub (eval x lhs) (eval x rhs))
      (polyEval (polyFromFactors lead factors) x) := by
    have h_l := RatQ.equiv_symm (normalize_sound lhs x)
    have h_r := RatQ.equiv_symm (normalize_sound rhs x)
    have h_sub := RatQ.equiv_trans (RatQ.sub_congr h_l h_r)
      (RatQ.equiv_symm (polyEval_sub (normalize lhs) (normalize rhs) x))
    have h_tr := RatQ.equiv_trans h_sub (RatQ.equiv_symm (polyEval_trim _ x))
    rw [h_poly] at h_tr
    exact h_tr
  rw [RatQ.sign_equiv h_eval, sign_polyFromFactors lead factors x]
  rw [h_claimed, expectedIntervals]
  have hwo := buildCells_wellOrdered op lead factors none hv (fun _ hr => by cases hr)
  rw [in_coalesceList_iff _ x hwo]
  exact (in_buildCells_iff op lead factors none x hv (fun _ hr => by cases hr) (fun _ hr => by cases hr)).symm

end RustMath.Cert
