import Std

/-!
Semantic model of the predicate fragment of the real-line checker and
its ordered-field export. An atom's truth and falsity may both fail if
the corresponding scalar expression lies outside its domain.
-/

set_option autoImplicit false

namespace RustMath.Predicate

inductive Tri where
  | T | F | U

structure Signs where
  yes : Prop
  no : Prop

def Rep (p : Signs) (v : Tri) : Prop :=
  (p.yes ↔ v = .T) ∧ (p.no ↔ v = .F)

theorem disjoint {p : Signs} {v : Tri} (h : Rep p v) : ¬ (p.yes ∧ p.no) := by
  intro ⟨t, f⟩
  have wrong : Tri.T = Tri.F := (h.1.mp t).symm.trans (h.2.mp f)
  cases wrong

theorem undefined {p : Signs} {v : Tri} (h : Rep p v) :
    (¬ p.yes ∧ ¬ p.no) ↔ v = .U := by
  cases v <;> simp [h.1, h.2]

theorem defined {p : Signs} {v : Tri} (h : Rep p v) :
    p.yes ∨ p.no ↔ v ≠ .U := by
  cases v <;> simp [h.1, h.2]

inductive Op where
  | conj | disj | imp | eqv

def tNeg : Tri → Tri
  | .T => .F
  | .F => .T
  | .U => .U

def tAnd : Tri → Tri → Tri
  | .F, _ => .F
  | _, .F => .F
  | .T, .T => .T
  | _, _ => .U

def tEq : Tri → Tri → Tri
  | .U, _ => .U
  | _, .U => .U
  | .T, .T => .T
  | .F, .F => .T
  | _, _ => .F

def tBin : Op → Tri → Tri → Tri
  | .conj, a, b => tAnd a b
  | .disj, a, b => tNeg (tAnd (tNeg a) (tNeg b))
  | .imp, a, b => tNeg (tAnd a (tNeg b))
  | .eqv, a, b => tEq a b

def sNeg (p : Signs) : Signs := ⟨p.no, p.yes⟩

def sBin : Op → Signs → Signs → Signs
  | .conj, p, q => ⟨p.yes ∧ q.yes, p.no ∨ q.no⟩
  | .disj, p, q => ⟨p.yes ∨ q.yes, p.no ∧ q.no⟩
  | .imp, p, q => ⟨p.no ∨ q.yes, p.yes ∧ q.no⟩
  | .eqv, p, q =>
    ⟨(p.yes ∧ q.yes) ∨ (p.no ∧ q.no),
     (p.yes ∧ q.no) ∨ (p.no ∧ q.yes)⟩

theorem negRep {p : Signs} {a : Tri} (h : Rep p a) :
    Rep (sNeg p) (tNeg a) := by
  cases a <;> simp [Rep, sNeg, tNeg, h.1, h.2]

theorem binRep (o : Op) {p q : Signs} {a b : Tri}
    (h : Rep p a) (k : Rep q b) :
    Rep (sBin o p q) (tBin o a b) := by
  cases o <;> cases a <;> cases b <;>
    simp [Rep, sBin, tBin, tAnd, tNeg, tEq, h.1, h.2, k.1, k.2]

inductive Form (α : Type) where
  | atom (x : α)
  | neg (f : Form α)
  | bin (o : Op) (f g : Form α)

variable {α : Type}

def eval (ρ : α → Tri) : Form α → Tri
  | .atom x => ρ x
  | .neg f => tNeg (eval ρ f)
  | .bin o f g => tBin o (eval ρ f) (eval ρ g)

def translate (σ : α → Signs) : Form α → Signs
  | .atom x => σ x
  | .neg f => sNeg (translate σ f)
  | .bin o f g => sBin o (translate σ f) (translate σ g)

theorem correct (ρ : α → Tri) (σ : α → Signs)
    (atoms : ∀ x, Rep (σ x) (ρ x)) (f : Form α) :
    Rep (translate σ f) (eval ρ f) := by
  induction f with
  | atom x => exact atoms x
  | neg f ih => exact negRep ih
  | bin o f g ih jh => exact binRep o ih jh

inductive Mode where
  | strict | common | solutions | forward

def holds : Mode → Tri → Tri → Prop
  | .strict, a, b => a = b
  | .common, a, b => a ≠ .U ∧ b ≠ .U → a = b
  | .solutions, a, b => a = .T ↔ b = .T
  | .forward, a, b => a = .T → b = .T

def check : Mode → Signs → Signs → Prop
  | .strict, p, q => (p.yes ↔ q.yes) ∧ (p.no ↔ q.no)
  | .common, p, q =>
    (p.yes ∨ p.no) ∧ (q.yes ∨ q.no) → (p.yes ↔ q.yes)
  | .solutions, p, q => p.yes ↔ q.yes
  | .forward, p, q => p.yes → q.yes

theorem checkCorrect (m : Mode) {p q : Signs} {a b : Tri}
    (hp : Rep p a) (hq : Rep q b) :
    check m p q ↔ holds m a b := by
  cases m <;> cases a <;> cases b <;> simp [check, holds, hp.1, hp.2, hq.1, hq.2]

variable {ι : Type} (ρ : ι → α → Tri) (σ : ι → α → Signs)
  (atoms : ∀ i x, Rep (σ i x) (ρ i x))

include atoms in
theorem guardedCorrect (m : Mode) (c l r : Form α) :
    (∀ i, (translate (σ i) c).yes →
      check m (translate (σ i) l) (translate (σ i) r)) ↔
    (∀ i, eval (ρ i) c = .T →
      holds m (eval (ρ i) l) (eval (ρ i) r)) := by
  have rep (i : ι) (f : Form α) := correct (ρ i) (σ i) (atoms i) f
  constructor
  · intro h i hc
    exact (checkCorrect m (rep i l) (rep i r)).mp (h i ((rep i c).1.mpr hc))
  · intro h i hc
    exact (checkCorrect m (rep i l) (rep i r)).mpr (h i ((rep i c).1.mp hc))

-- Common-domain equality also requires a point of joint definition.
include atoms in
theorem overlapCorrect (c l r : Form α) :
    (∃ i, (translate (σ i) c).yes ∧
      ((translate (σ i) l).yes ∨ (translate (σ i) l).no) ∧
      ((translate (σ i) r).yes ∨ (translate (σ i) r).no)) ↔
    (∃ i, eval (ρ i) c = .T ∧ eval (ρ i) l ≠ .U ∧ eval (ρ i) r ≠ .U) := by
  have rep (i : ι) (f : Form α) := correct (ρ i) (σ i) (atoms i) f
  apply exists_congr
  intro i
  exact and_congr (rep i c).1 (and_congr (defined (rep i l)) (defined (rep i r)))

#print axioms disjoint
#print axioms undefined
#print axioms defined
#print axioms correct
#print axioms checkCorrect
#print axioms guardedCorrect
#print axioms overlapCorrect

end RustMath.Predicate
