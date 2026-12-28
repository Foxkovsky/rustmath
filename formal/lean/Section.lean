import Std

/-! Transport of a real-line result through a checked coordinate.
The two inverse identities are the interface with the rank proof. The
filter is imposed outside the user formula, including under negation.
The objective may be undefined. -/

namespace RustMath.Section

variable {X T V : Type}

structure Chart (X T : Type) where
  feasible : X → Prop
  axis : T → Prop
  lift : T → X
  project : X → T
  forward : ∀ t, axis t → feasible (lift t) ∧ project (lift t) = t
  inverse : ∀ x, feasible x → axis (project x) ∧ lift (project x) = x

def singleton (x : X) (p : X → T) : Chart X T where
  feasible y := y = x
  axis t := t = p x
  lift _ := x
  project := p
  forward _ h := ⟨rfl, h.symm⟩
  inverse _ h := ⟨congrArg p h, h.symm⟩

def empty (x : X) (p : X → T) : Chart X T where
  feasible _ := False
  axis _ := False
  lift _ := x
  project := p
  forward _ h := False.elim h
  inverse _ h := False.elim h

variable (c : Chart X T)

/-- A free parameter describes the entire line. -/
def free : Chart T T where
  feasible _ := True
  axis _ := True
  lift := id
  project := id
  forward _ _ := ⟨trivial, rfl⟩
  inverse _ _ := ⟨trivial, rfl⟩

/-- Adjoin a coordinate defined by a partial function. The fallback can
only be read off the chart, including when a denominator vanishes. -/
def adjoin {Y : Type} (f : X → Option Y) (fallback : Y) : Chart (X × Y) T where
  feasible p := c.feasible p.1 ∧ f p.1 = some p.2
  axis t := c.axis t ∧ ∃ y, f (c.lift t) = some y
  lift t := (c.lift t, (f (c.lift t)).getD fallback)
  project p := c.project p.1
  forward t h := by
    obtain ⟨ht, y, hy⟩ := h
    exact ⟨⟨(c.forward t ht).1, by simp [hy]⟩, (c.forward t ht).2⟩
  inverse p h := by
    obtain ⟨ht, he⟩ := c.inverse p.1 h.1
    refine ⟨⟨ht, p.2, by rw [he, h.2]⟩, ?_⟩
    simp [he, h.2]

/-- On a reversed factor the new variable determines the old parameter.
The preceding chart supplies all earlier coordinates and restrictions. -/
def changeAxis {Y : Type} (f : Y → Option T) (fallback : T) : Chart (X × Y) Y where
  feasible p := c.feasible p.1 ∧ f p.2 = some (c.project p.1)
  axis y := ∃ t, f y = some t ∧ c.axis t
  lift y := (c.lift ((f y).getD fallback), y)
  project p := p.2
  forward y h := by
    obtain ⟨t, hy, ht⟩ := h
    obtain ⟨ok, eq⟩ := c.forward t ht
    simp [hy, ok, eq]
  inverse p h := by
    obtain ⟨ok, eq⟩ := c.inverse p.1 h.1
    exact ⟨⟨c.project p.1, h.2, ok⟩, by simp [h.2, eq]⟩

#print axioms changeAxis

/-- Every residual equation restricts both descriptions of the locus. -/
def restrictTo (p : X → Prop) : Chart X T where
  feasible x := c.feasible x ∧ p x
  axis t := c.axis t ∧ p (c.lift t)
  lift := c.lift
  project := c.project
  forward t h := ⟨⟨(c.forward t h.1).1, h.2⟩, (c.forward t h.1).2⟩
  inverse x h := by
    obtain ⟨ht, he⟩ := c.inverse x h.1
    exact ⟨⟨ht, he.symm ▸ h.2⟩, he⟩


/-- Over an exceptional parameter the new coordinate is arbitrary. -/
def fiber {Y : Type} (t : T) : Chart (X × Y) Y where
  feasible p := c.axis t ∧ c.lift t = p.1
  axis _ := c.axis t
  lift y := (c.lift t, y)
  project p := p.2
  forward _ h := ⟨⟨h, rfl⟩, rfl⟩
  inverse p h := ⟨h.1, by rw [h.2]⟩

theorem fiberParameter {Y : Type} {t : T} {p : X × Y}
    (h : (fiber c t).feasible p) : c.feasible p.1 ∧ c.project p.1 = t := by
  rw [← h.2]
  exact c.forward t h.1

theorem disjointFibers {Y : Type} {t u : T} {p : X × Y}
    (a : (fiber c t).feasible p) (b : (fiber c u).feasible p) : t = u :=
  (fiberParameter c a).2.symm.trans (fiberParameter c b).2

#print axioms fiber
#print axioms fiberParameter
#print axioms disjointFibers

#print axioms free
#print axioms adjoin
#print axioms restrictTo

theorem projection (P : X → Prop) (t : T) :
    (c.axis t ∧ P (c.lift t)) ↔
      ∃ x, c.feasible x ∧ P x ∧ c.project x = t := by
  constructor
  · rintro ⟨h, hf⟩
    exact ⟨c.lift t, (c.forward t h).1, hf, (c.forward t h).2⟩
  · rintro ⟨x, hx, hp, rfl⟩
    exact ⟨(c.inverse x hx).1, (c.inverse x hx).2.symm ▸ hp⟩

theorem transport (P : X → Prop) :
    (∀ t, c.axis t → P (c.lift t)) ↔ ∀ x, c.feasible x → P x := by
  constructor
  · intro h x hx
    obtain ⟨ht, e⟩ := c.inverse x hx
    exact e ▸ h (c.project x) ht
  · intro h t ht
    exact h (c.lift t) (c.forward t ht).1

/-- All defined values under all supplied premises coincide. This
preserves the set of lower and upper bounds, including missing limits. -/
theorem rangeEq (guard : X → Prop) (f : X → Option V) (v : V) :
    (∃ t, c.axis t ∧ guard (c.lift t) ∧ f (c.lift t) = some v) ↔
      ∃ x, c.feasible x ∧ guard x ∧ f x = some v := by
  constructor
  · rintro ⟨t, h, h'⟩
    exact ⟨c.lift t, (c.forward t h).1, h'⟩
  · rintro ⟨x, h, h'⟩
    obtain ⟨ht, e⟩ := c.inverse x h
    exact ⟨c.project x, ht, by rw [e]; exact h'⟩

theorem optimizers (guard : X → Prop) (f : X → Option V) (v : V)
    (R : V → V → Prop) (t : T) :
    (c.axis t ∧ guard (c.lift t) ∧ f (c.lift t) = some v ∧
      ∀ u, c.axis u → guard (c.lift u) → ∀ w, f (c.lift u) = some w → R v w) ↔
    (∃ x, c.feasible x ∧ (guard x ∧ f x = some v ∧
      ∀ y, c.feasible y → guard y → ∀ w, f y = some w → R v w) ∧ c.project x = t) := by
  rw [← projection c, transport c (fun y => guard y → ∀ w, f y = some w → R v w)]

#print axioms projection
#print axioms transport
#print axioms rangeEq
#print axioms optimizers

/-! At a parameter in the intersection of all coefficient domains,
a joint pivot without a split requires exclusion of the free fiber.
Consistency still requires evaluating every original equation. -/
section Elimination
open Std Lean.Grind
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def norm : List (R × R) → R
  | [] => 0
  | (a, _) :: rest => a * a + norm rest

def dot : List (R × R) → R
  | [] => 0
  | (a, b) :: rest => a * b + dot rest

def satisfies (rs : List (R × R)) (y : R) : Prop :=
  ∀ r ∈ rs, r.1 * y + r.2 = 0

private theorem squares (rs : List (R × R)) :
    0 ≤ norm rs ∧ (norm rs = 0 → ∀ r ∈ rs, r.1 = 0) := by
  induction rs with
  | nil => simp [norm] <;> grind
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    have sq : 0 ≤ a * a := OrderedRing.mul_nonneg_iff.mpr (by grind)
    simp only [norm, List.mem_cons]
    refine ⟨by grind, ?_⟩
    intro hz q hq
    have ha : a * a = 0 := by grind
    rcases hq with rfl | h
    · exact (Field.of_mul_eq_zero ha).elim id id
    · exact ih.2 (by grind) _ h

private theorem weighted (rs : List (R × R)) (y : R) (h : satisfies rs y) :
    norm rs * y + dot rs = 0 := by
  induction rs with
  | nil => simp [dot, norm, Semiring.zero_mul] <;> grind
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    have lead : a * y + b = 0 := h _ List.mem_cons_self
    have rem := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [norm, dot]
    grind

theorem eliminate (rs : List (R × R)) (y : R)
    (determinate : ∃ r ∈ rs, r.1 ≠ 0 ∨ r.2 ≠ 0) :
    satisfies rs y ↔
      norm rs ≠ 0 ∧ y = -dot rs / norm rs ∧ satisfies rs (-dot rs / norm rs) := by
  constructor
  · intro h
    have nonzero : norm rs ≠ 0 := by
      intro hz
      obtain ⟨r, hr, hne⟩ := determinate
      have := (squares rs).2 hz r hr
      have := h r hr
      grind
    have e : y = -dot rs / norm rs := by
      rw [Field.div_eq_mul_inv]
      have := Field.mul_inv_cancel nonzero
      have := weighted rs y h
      grind
    exact ⟨nonzero, e, e ▸ h⟩
  · rintro ⟨_, rfl, h⟩
    exact h

#print axioms eliminate

def singular (rs : List (R × R)) : Prop :=
  ∀ r ∈ rs, r.1 = 0 ∧ r.2 = 0

/-- Only simultaneous zeros give free fibers. A zero norm alone can
also describe an inconsistent system. -/
theorem partition (rs : List (R × R)) (y : R) :
    satisfies rs y ↔
      (norm rs ≠ 0 ∧ y = -dot rs / norm rs ∧ satisfies rs (-dot rs / norm rs)) ∨
      singular rs := by
  by_cases h : ∃ r ∈ rs, r.1 ≠ 0 ∨ r.2 ≠ 0
  · have hs : ¬singular rs := by
      intro s
      obtain ⟨r, hr, hne⟩ := h
      exact hne.elim (fun hn => hn (s r hr).1) (fun hn => hn (s r hr).2)
    rw [or_iff_left hs, eliminate rs y h]
  · have s : singular rs := by
      intro r hr
      have hn : ¬(r.1 ≠ 0 ∨ r.2 ≠ 0) := fun he => h ⟨r, hr, he⟩
      grind
    refine ⟨fun _ => Or.inr s, fun _ r hr => ?_⟩
    rw [(s r hr).1, (s r hr).2, Semiring.zero_mul]
    grind

theorem singularNorm (rs : List (R × R)) (h : singular rs) : norm rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have head := (h r List.mem_cons_self).1
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases r
    simp only [norm, tail]
    grind

/-- A prefix carries all domain and residual restrictions from earlier
bindings. Each surviving input belongs to the regular graph or to the
unique fiber over its own prefix parameter. -/
theorem cover (rows : X → List (R × R)) (p : X × R) :
    (c.feasible p.1 ∧ satisfies (rows p.1) p.2) ↔
      (c.feasible p.1 ∧ norm (rows p.1) ≠ 0 ∧
        p.2 = -dot (rows p.1) / norm (rows p.1) ∧
        satisfies (rows p.1) (-dot (rows p.1) / norm (rows p.1))) ∨
      (∃ t, (fiber c t).feasible p ∧ singular (rows (c.lift t))) := by
  rw [partition]
  constructor
  · rintro ⟨ha, he | hs⟩
    · exact Or.inl ⟨ha, he⟩
    · obtain ⟨ht,hl⟩ := c.inverse p.1 ha
      exact Or.inr ⟨_, ⟨ht,hl⟩, by rw [hl]; exact hs⟩
  · rintro (⟨ha, he⟩ | ⟨t, ht, hs⟩)
    · exact ⟨ha, Or.inl he⟩
    · rw [ht.2] at hs
      exact ⟨(fiberParameter c ht).1, Or.inr hs⟩

#print axioms partition
#print axioms singularNorm
#print axioms cover

/-! At a fixed parameter use the product identity after checking every
coefficient domain. Each pair is (denominator, numerator), followed by
the multiplicity minus one. Coprimality rules out simultaneous zeros. -/

abbrev Factor (K : Type) := (K × K) × Nat

def residual (f : Factor R) (y : R) : R := f.1.1 * y - f.1.2

def product (y : R) : List (Factor R) → R
  | [] => 1
  | f :: fs => residual f y ^ (f.2 + 1) * product y fs

def owns (y : R) : List (Factor R) → Nat → Prop
  | [], _ => False
  | f :: _, 0 => f.1.1 ≠ 0 ∧ y = f.1.2 / f.1.1
  | f :: fs, k + 1 => residual f y ≠ 0 ∧ owns y fs k

private theorem current (f : Factor R) (y : R) (hs : List (Factor R))
    (h : f.1.1 ≠ 0 ∨ f.1.2 ≠ 0) :
    residual f y = 0 ↔ owns y (f :: hs) 0 := by
  simp only [residual, owns, Field.div_eq_mul_inv]
  constructor
  · intro hz
    have d : f.1.1 ≠ 0 := by grind
    have := Field.mul_inv_cancel d
    exact ⟨d, by grind⟩
  · rintro ⟨d, e⟩
    have := Field.mul_inv_cancel d
    grind

theorem productZero (fs : List (Factor R)) (y : R)
    (h : ∀ f ∈ fs, f.1.1 ≠ 0 ∨ f.1.2 ≠ 0) :
    product y fs = 0 ↔ ∃ k, owns y fs k := by
  induction fs with
  | nil =>
    simp only [product, owns]
    grind
  | cons f fs ih =>
    have root := current f y fs (h _ List.mem_cons_self)
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [product]
    constructor
    · intro hz
      by_cases e : residual f y = 0
      · exact ⟨0, root.mp e⟩
      · have pn : residual f y ^ (f.2 + 1) ≠ 0 :=
          fun hp => e (Field.of_pow_eq_zero _ _ hp)
        obtain ⟨k, hk⟩ := tail.mp ((Field.of_mul_eq_zero hz).resolve_left pn)
        exact ⟨k+1, e, hk⟩
    · rintro ⟨_ | k, hk⟩
      · rw [root.mpr hk, Semiring.pow_succ, Semiring.mul_zero, Semiring.zero_mul]
      · rw [tail.mpr ⟨k, hk.2⟩, Semiring.mul_zero]

theorem uniqueOwner (fs : List (Factor R)) (y : R) (i j : Nat)
    (h : ∀ f ∈ fs, f.1.1 ≠ 0 ∨ f.1.2 ≠ 0)
    (a : owns y fs i) (b : owns y fs j) : i = j := by
  induction fs generalizing i j with
  | nil => exact False.elim a
  | cons f fs ih =>
    have root := current f y fs (h _ List.mem_cons_self)
    cases i <;> cases j
    · rfl
    · exact False.elim (b.1 (root.mpr a))
    · exact False.elim (a.1 (root.mpr b))
    · exact congrArg Nat.succ
        (ih _ _ (fun q hq => h q (List.mem_cons_of_mem _ hq)) a.2 b.2)

theorem productCover (fs : List (Factor R)) (y c : R)
    (h : ∀ f ∈ fs, f.1.1 ≠ 0 ∨ f.1.2 ≠ 0) :
    c * product y fs = 0 ↔ c = 0 ∨ (c ≠ 0 ∧ ∃ k, owns y fs k) := by
  rw [← productZero fs y h]
  constructor
  · intro he
    have := Field.of_mul_eq_zero he
    grind
  · rintro (hc | ⟨_, hz⟩) <;> grind

/-- A direct root owns an intersection. An earlier pole has nonzero
residual and so cannot prevent a later factor from owning the point. -/
def mixed (a b : List (Factor R)) (x y : R) : Sum Nat Nat → Prop
  | .inl i => owns y a i
  | .inr j => product y a ≠ 0 ∧ owns x b j

theorem mixedCover (a b : List (Factor R)) (x y : R)
    (ha : ∀ f ∈ a, f.1.1 ≠ 0 ∨ f.1.2 ≠ 0)
    (hb : ∀ f ∈ b, f.1.1 ≠ 0 ∨ f.1.2 ≠ 0) :
    product y a * product x b = 0 ↔ ∃ k, mixed a b x y k := by
  constructor
  · intro h
    by_cases hz : product y a = 0
    · obtain ⟨i, hi⟩ := (productZero a y ha).mp hz
      exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := (productZero b x hb).mp ((Field.of_mul_eq_zero h).resolve_left hz)
      exact ⟨.inr i, hz, hi⟩
  · rintro (⟨i | j, h⟩)
    · rw [(productZero a y ha).mpr ⟨i, h⟩, Semiring.zero_mul]
    · rw [(productZero b x hb).mpr ⟨j, h.2⟩, Semiring.mul_zero]

theorem uniqueMixed (a b : List (Factor R)) (x y : R) (i j : Sum Nat Nat)
    (ha : ∀ f ∈ a, f.1.1 ≠ 0 ∨ f.1.2 ≠ 0)
    (hb : ∀ f ∈ b, f.1.1 ≠ 0 ∨ f.1.2 ≠ 0)
    (u : mixed a b x y i) (v : mixed a b x y j) : i = j := by
  cases i <;> cases j
  · exact congrArg Sum.inl (uniqueOwner a y _ _ ha u v)
  · exact False.elim (v.1 ((productZero a y ha).mpr ⟨_, u⟩))
  · exact False.elim (u.1 ((productZero a y ha).mpr ⟨_, v⟩))
  · exact congrArg Sum.inr (uniqueOwner b x _ _ hb u.2 v.2)

#print axioms mixedCover
#print axioms uniqueMixed
#print axioms productZero
#print axioms uniqueOwner
#print axioms productCover

/-- A joint pivot. The original equations include the rows used to
construct a left multiplier. Division is justified on the regular chart.
Every exceptional point must be covered by an independently verified
child, even when the displayed fractions have a removable singularity. -/
theorem blockCover {n m : Nat}
    (A : (Fin n → R) → Fin m → R) (W : (Fin m → R) → Fin n → R)
    (b : Fin m → R) (d : R) (ok child : (Fin n → R) → Prop)
    (left : ∀ y i, W (A y) i = d * y i)
    (rows : ∀ y, ok y → A y = b)
    (singularCase : d = 0 → (∀ i, W b i = 0) → ∀ y, child y ↔ ok y)
    (y : Fin n → R) :
    ok y ↔
      (d ≠ 0 ∧ y = (fun i => W b i / d) ∧ ok (fun i => W b i / d)) ∨
      (d = 0 ∧ (∀ i, W b i = 0) ∧ child y) := by
  constructor
  · intro h
    have mul (i : Fin n) : W b i = d * y i := by
      rw [← rows y h]
      exact left y i
    by_cases hz : d = 0
    · have hzero (i : Fin n) : W b i = 0 := by
        rw [mul, hz, Semiring.zero_mul]
      exact Or.inr ⟨hz, hzero, (singularCase hz hzero y).mpr h⟩
    · have eq : y = (fun i => W b i / d) := by
        funext i
        rw [mul, Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel hz
        grind
      exact Or.inl ⟨hz, eq, eq ▸ h⟩
  · rintro (⟨_, rfl, h⟩ | ⟨hz, hzero, h⟩)
    · exact h
    · exact (singularCase hz hzero y).mp h

#print axioms blockCover

end Elimination

end RustMath.Section
