/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for bidirectional inequality-step preservation certificates (`IneqStepQ`):
    Covers `Obligation::InequalityPreserved` over `Q[x]`:
      1. Adding any polynomial `delta(x) ∈ Q[x]` preserves `<` / `≤` / `>` / `≥` direction.
      2. Multiplying by a positive constant `c > 0` preserves inequality direction.
      3. Multiplying by a negative constant `c < 0` flips inequality direction (`< ↔ >`, `≤ ↔ ≥`).
    Proves exact bidirectional equivalence at every `x ∈ Q`!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Strict and non-strict rational order relations on `Q`. -/
inductive IneqDir where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- Flips inequality direction under multiplication by a negative scalar. -/
def IneqDir.flip : IneqDir → IneqDir
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

/-- Semantic rational inequality relation `evalDir dir a b`. -/
def evalDir (dir : IneqDir) (a b : RatQ) : Prop :=
  match dir with
  | .lt => a.num * (b.den : Int) < b.num * (a.den : Int)
  | .le => a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  | .gt => b.num * (a.den : Int) < a.num * (b.den : Int)
  | .ge => b.num * (a.den : Int) ≤ a.num * (b.den : Int)

/-- Elementary inequality transformation over `Q[x]`. -/
inductive IneqStepOp where
  | addPoly (delta : Poly)
  | scaleConst (factor : RatQ)
  deriving DecidableEq, Repr

/-- Checks that `(dir', lhs', rhs')` is an equivalent inequality step from `(dir, lhs, rhs)`. -/
def checkIneqStep (op : IneqStepOp) (dir : IneqDir) (lhs rhs : Poly)
    (dir' : IneqDir) (lhs' rhs' : Poly) : Bool :=
  witnessCanonical lhs && witnessCanonical rhs &&
  witnessCanonical lhs' && witnessCanonical rhs' &&
  match op with
  | .addPoly delta =>
      witnessCanonical delta &&
      (dir' == dir) &&
      (polyTrim (polyAdd lhs delta) == lhs') &&
      (polyTrim (polyAdd rhs delta) == rhs')
  | .scaleConst c =>
      c.isCanonical && (!c.isZero) &&
      (dir' == (if c.num < 0 then dir.flip else dir)) &&
      (polyTrim (polyScale c lhs) == lhs') &&
      (polyTrim (polyScale c rhs) == rhs')

private theorem evalDir_congr {dir : IneqDir} {a a' b b' : RatQ}
    (ha : RatQ.Equiv a a') (hb : RatQ.Equiv b b') :
    evalDir dir a b ↔ evalDir dir a' b' := by
  unfold RatQ.Equiv at ha hb
  have hda : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
  have hda' : (0 : Int) < (a'.den : Int) := Int.natCast_pos.mpr a'.den_pos
  have hdb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have hdb' : (0 : Int) < (b'.den : Int) := Int.natCast_pos.mpr b'.den_pos
  have hpos1 : (0 : Int) < (a'.den : Int) * (b'.den : Int) := Int.mul_pos hda' hdb'
  have hpos2 : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos hda hdb
  have hL : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
      (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have t1 : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
        (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
    have t2 : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
    rw [t1, t2, ha]
  have hR : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
      (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have t1 : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
        (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
    have t2 : (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
    rw [t1, t2, hb]
  have lt_iff : ∀ u v u' v' : Int,
      u * ((a'.den : Int) * (b'.den : Int)) = u' * ((a.den : Int) * (b.den : Int)) →
      v * ((a'.den : Int) * (b'.den : Int)) = v' * ((a.den : Int) * (b.den : Int)) →
      (u < v ↔ u' < v') := by
    intro u v u' v' hu hv
    constructor
    · intro hlt
      have hm : u * ((a'.den : Int) * (b'.den : Int)) < v * ((a'.den : Int) * (b'.den : Int)) :=
        Int.mul_lt_mul_of_pos_right hlt hpos1
      rw [hu, hv] at hm
      exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hpos2)
    · intro hlt
      have hm : u' * ((a.den : Int) * (b.den : Int)) < v' * ((a.den : Int) * (b.den : Int)) :=
        Int.mul_lt_mul_of_pos_right hlt hpos2
      rw [← hu, ← hv] at hm
      exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hpos1)
  have le_iff : ∀ u v u' v' : Int,
      u * ((a'.den : Int) * (b'.den : Int)) = u' * ((a.den : Int) * (b.den : Int)) →
      v * ((a'.den : Int) * (b'.den : Int)) = v' * ((a.den : Int) * (b.den : Int)) →
      (u ≤ v ↔ u' ≤ v') := by
    intro u v u' v' hu hv
    constructor
    · intro hle
      have hm : u * ((a'.den : Int) * (b'.den : Int)) ≤ v * ((a'.den : Int) * (b'.den : Int)) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos1)
      rw [hu, hv] at hm
      exact Int.le_of_mul_le_mul_right hm hpos2
    · intro hle
      have hm : u' * ((a.den : Int) * (b.den : Int)) ≤ v' * ((a.den : Int) * (b.den : Int)) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos2)
      rw [← hu, ← hv] at hm
      exact Int.le_of_mul_le_mul_right hm hpos1
  cases dir
  · exact lt_iff _ _ _ _ hL hR
  · exact le_iff _ _ _ _ hL hR
  · exact lt_iff _ _ _ _ hR hL
  · exact le_iff _ _ _ _ hR hL

private theorem evalDir_add_iff (dir : IneqDir) (a b c : RatQ) :
    evalDir dir a b ↔ evalDir dir (RatQ.add a c) (RatQ.add b c) := by
  let ra : RatQ := ⟨a.num * (c.den : Int) + c.num * (a.den : Int), a.den * c.den, Nat.mul_pos a.den_pos c.den_pos⟩
  let rb : RatQ := ⟨b.num * (c.den : Int) + c.num * (b.den : Int), b.den * c.den, Nat.mul_pos b.den_pos c.den_pos⟩
  have hca : RatQ.Equiv (RatQ.add a c) ra := RatQ.add_equiv_raw a c
  have hcb : RatQ.Equiv (RatQ.add b c) rb := RatQ.add_equiv_raw b c
  rw [evalDir_congr hca hcb]
  have hdc : (0 : Int) < (c.den : Int) * (c.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr c.den_pos) (Int.natCast_pos.mpr c.den_pos)
  have hA : ra.num * (rb.den : Int) =
      (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) +
      c.num * (a.den : Int) * (b.den : Int) * (c.den : Int) := by
    simp only [ra, rb, Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  have hB : rb.num * (ra.den : Int) =
      (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) +
      c.num * (a.den : Int) * (b.den : Int) * (c.den : Int) := by
    simp only [ra, rb, Int.natCast_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  cases dir <;> unfold evalDir <;> rw [hA, hB]
  · constructor
    · intro h; have := Int.mul_lt_mul_of_pos_right h hdc; omega
    · intro h; exact Int.lt_of_mul_lt_mul_right (by omega) (Int.le_of_lt hdc)
  · constructor
    · intro h; have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hdc); omega
    · intro h; exact Int.le_of_mul_le_mul_right (by omega) hdc
  · constructor
    · intro h; have := Int.mul_lt_mul_of_pos_right h hdc; omega
    · intro h; exact Int.lt_of_mul_lt_mul_right (by omega) (Int.le_of_lt hdc)
  · constructor
    · intro h; have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hdc); omega
    · intro h; exact Int.le_of_mul_le_mul_right (by omega) hdc

private theorem evalDir_mul_pos_iff (dir : IneqDir) {c : RatQ} (hc : 0 < c.num) (a b : RatQ) :
    evalDir dir a b ↔ evalDir dir (RatQ.mul c a) (RatQ.mul c b) := by
  let ra : RatQ := ⟨c.num * a.num, c.den * a.den, Nat.mul_pos c.den_pos a.den_pos⟩
  let rb : RatQ := ⟨c.num * b.num, c.den * b.den, Nat.mul_pos c.den_pos b.den_pos⟩
  rw [evalDir_congr (RatQ.mul_equiv_raw c a) (RatQ.mul_equiv_raw c b)]
  have hpos : (0 : Int) < c.num * (c.den : Int) := Int.mul_pos hc (Int.natCast_pos.mpr c.den_pos)
  have hA : ra.num * (rb.den : Int) = (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
    simp only [ra, rb, Int.natCast_mul]; ac_rfl
  have hB : rb.num * (ra.den : Int) = (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    simp only [ra, rb, Int.natCast_mul]; ac_rfl
  cases dir <;> unfold evalDir <;> rw [hA, hB]
  · exact ⟨fun h => Int.mul_lt_mul_of_pos_right h hpos, fun h => Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hpos)⟩
  · exact ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos), fun h => Int.le_of_mul_le_mul_right h hpos⟩
  · exact ⟨fun h => Int.mul_lt_mul_of_pos_right h hpos, fun h => Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hpos)⟩
  · exact ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos), fun h => Int.le_of_mul_le_mul_right h hpos⟩

private theorem evalDir_mul_neg_iff (dir : IneqDir) {c : RatQ} (hc : c.num < 0) (a b : RatQ) :
    evalDir dir a b ↔ evalDir dir.flip (RatQ.mul c a) (RatQ.mul c b) := by
  let ra : RatQ := ⟨c.num * a.num, c.den * a.den, Nat.mul_pos c.den_pos a.den_pos⟩
  let rb : RatQ := ⟨c.num * b.num, c.den * b.den, Nat.mul_pos c.den_pos b.den_pos⟩
  rw [evalDir_congr (RatQ.mul_equiv_raw c a) (RatQ.mul_equiv_raw c b)]
  have hpos : (0 : Int) < (-c.num) * (c.den : Int) :=
    Int.mul_pos (by omega) (Int.natCast_pos.mpr c.den_pos)
  have hA : ra.num * (rb.den : Int) = -((a.num * (b.den : Int)) * ((-c.num) * (c.den : Int))) := by
    simp only [ra, rb, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
  have hB : rb.num * (ra.den : Int) = -((b.num * (a.den : Int)) * ((-c.num) * (c.den : Int))) := by
    simp only [ra, rb, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
  cases dir <;> unfold IneqDir.flip evalDir <;> rw [hA, hB]
  · constructor
    · intro h; have := Int.mul_lt_mul_of_pos_right h hpos; omega
    · intro h; exact Int.lt_of_mul_lt_mul_right (by omega) (Int.le_of_lt hpos)
  · constructor
    · intro h; have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos); omega
    · intro h; exact Int.le_of_mul_le_mul_right (by omega) hpos
  · constructor
    · intro h; have := Int.mul_lt_mul_of_pos_right h hpos; omega
    · intro h; exact Int.lt_of_mul_lt_mul_right (by omega) (Int.le_of_lt hpos)
  · constructor
    · intro h; have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos); omega
    · intro h; exact Int.le_of_mul_le_mul_right (by omega) hpos

/-- Bidirectional soundness of `checkIneqStep`: for EVERY `x ∈ Q`,
    `lhs(x) ⋈ rhs(x)  ↔  lhs'(x) ⋈' rhs'(x)`. -/
theorem checkIneqStep_equiv (op : IneqStepOp) (dir : IneqDir) (lhs rhs : Poly)
    (dir' : IneqDir) (lhs' rhs' : Poly)
    (h : checkIneqStep op dir lhs rhs dir' lhs' rhs' = true) :
    ∀ x : RatQ,
      evalDir dir (polyEval lhs x) (polyEval rhs x) ↔
        evalDir dir' (polyEval lhs' x) (polyEval rhs' x) := by
  unfold checkIneqStep at h
  cases op with
  | addPoly delta =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨_, ⟨⟨⟨_, hdir⟩, hl⟩, hr⟩⟩
      intro x
      rw [hdir, ← hl, ← hr]
      have hL := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_add lhs delta x)
      have hR := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_add rhs delta x)
      rw [evalDir_congr hL hR]
      exact evalDir_add_iff dir (polyEval lhs x) (polyEval rhs x) (polyEval delta x)
  | scaleConst c =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', RatQ.isZero, beq_eq_false_iff_ne] at h
      rcases h with ⟨_, ⟨⟨⟨⟨_, hc⟩, hdir⟩, hl⟩, hr⟩⟩
      intro x
      rw [hdir, ← hl, ← hr]
      have hL := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_scale c lhs x)
      have hR := RatQ.equiv_trans (polyEval_trim _ x) (polyEval_scale c rhs x)
      rw [evalDir_congr hL hR]
      if hneg : c.num < 0 then
        simp only [hneg, ↓reduceIte]
        exact evalDir_mul_neg_iff dir hneg (polyEval lhs x) (polyEval rhs x)
      else
        simp only [hneg, ↓reduceIte]
        have hpos : 0 < c.num := by omega
        exact evalDir_mul_pos_iff dir hpos (polyEval lhs x) (polyEval rhs x)

end RustMath.Cert

#print axioms RustMath.Cert.checkIneqStep_equiv
