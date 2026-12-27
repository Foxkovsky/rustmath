import Std

/-! Transport of a real-line result through a checked affine coordinate.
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

end RustMath.Section
