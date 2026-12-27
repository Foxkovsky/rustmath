import Std

/-!
Meaning of scalar domain guards in the ordered-field export. A raw
value outside the domain is arbitrary. Only its observation is relevant.
-/

set_option autoImplicit false

namespace RustMath.Partial

structure Val (α : Type) where
  ok : Prop
  raw : α

variable {α β γ ι : Type}

noncomputable def observe (p : Val α) : Option α := by
  classical
  exact if p.ok then some p.raw else none

theorem definedCorrect (p : Val α) :
    observe p ≠ none ↔ p.ok := by
  classical
  by_cases h : p.ok <;> simp [observe, h]

def eqGuard (p q : Val α) : Prop :=
  (p.ok ↔ q.ok) ∧ (p.ok ∧ q.ok → p.raw = q.raw)

theorem eqCorrect (p q : Val α) :
    eqGuard p q ↔ observe p = observe q := by
  classical
  by_cases hp : p.ok <;> by_cases hq : q.ok <;>
    simp [eqGuard, observe, hp, hq]

theorem strictCorrect (f g : ι → Val α) :
    (∀ i, eqGuard (f i) (g i)) ↔
    (fun i => observe (f i)) = (fun i => observe (g i)) := by
  constructor
  · intro h
    exact funext fun i => (eqCorrect _ _).mp (h i)
  · intro h i
    exact (eqCorrect _ _).mpr (congrFun h i)

def commonGuard (f g : ι → Val α) : Prop :=
  (∃ i, (f i).ok ∧ (g i).ok) ∧
  (∀ i, (f i).ok ∧ (g i).ok → (f i).raw = (g i).raw)

def common (f g : ι → Option α) : Prop :=
  (∃ i, f i ≠ none ∧ g i ≠ none) ∧
  (∀ i, f i ≠ none ∧ g i ≠ none → f i = g i)

theorem commonPoint (p q : Val α) :
    (p.ok ∧ q.ok → observe p = observe q) ↔
    (p.ok ∧ q.ok → p.raw = q.raw) := by
  classical
  by_cases hp : p.ok <;> by_cases hq : q.ok <;>
    simp [observe, hp, hq]

theorem commonCorrect (f g : ι → Val α) :
    commonGuard f g ↔
    common (fun i => observe (f i)) (fun i => observe (g i)) := by
  simp only [commonGuard, common, definedCorrect, commonPoint]

def requireArg (x : Val α) (body : Val β) : Val β :=
  ⟨x.ok ∧ body.ok, body.raw⟩

def call (f : α → Val β) (x : Val α) : Val β :=
  requireArg x (f x.raw)

theorem callCorrect (f : α → Val β) (x : Val α) :
    observe (call f x) =
    (observe x).bind (fun a => observe (f a)) := by
  classical
  by_cases h : x.ok <;> simp [call, requireArg, observe, h]

theorem ignoredArgument (x : Val α) (body : Val β) (h : ¬ x.ok) :
    observe (call (fun _ => body) x) = none := by
  classical
  simp [call, requireArg, observe, h]

def binary (op : α → β → γ) (allow : α → β → Prop)
    (x : Val α) (y : Val β) : Val γ :=
  call (fun a => call (fun b => ⟨allow a b, op a b⟩) y) x

theorem binaryCorrect (op : α → β → γ) (allow : α → β → Prop)
    (x : Val α) (y : Val β) :
    observe (binary op allow x y) =
    (observe x).bind (fun a =>
      (observe y).bind (fun b => observe ⟨allow a b, op a b⟩)) := by
  simp only [binary, callCorrect]

theorem binaryGuard (op : α → β → γ) (allow : α → β → Prop)
    (x : Val α) (y : Val β) :
    observe (binary op allow x y) ≠ none ↔ x.ok ∧ y.ok ∧ allow x.raw y.raw := by
  rw [definedCorrect]
  rfl

theorem divisionGuard [Div α] [Zero α] (x y : Val α) :
    observe (binary (fun a b : α => a / b)
      (fun _ b => b ≠ 0) x y) ≠ none ↔ x.ok ∧ y.ok ∧ y.raw ≠ 0 := by
  exact binaryGuard _ _ x y

#print axioms definedCorrect
#print axioms eqCorrect
#print axioms strictCorrect
#print axioms commonCorrect
#print axioms callCorrect
#print axioms ignoredArgument
#print axioms binaryCorrect
#print axioms binaryGuard
#print axioms divisionGuard

end RustMath.Partial
