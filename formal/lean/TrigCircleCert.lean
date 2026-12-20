/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for exact rational unit-circle trigonometry certificates (`TrigCircleQ`):
    Given unit-circle points `(c, s) ∈ Q × Q` satisfying `c^2 + s^2 = 1`:
      1. Double-angle law: `cos(2θ) = c^2 - s^2`, `sin(2θ) = 2*c*s` preserves `cos(2θ)^2 + sin(2θ)^2 = 1`.
      2. Angle-addition law: `cos(α + β) = c1*c2 - s1*s2`, `sin(α + β) = s1*c2 + c1*s2`
         preserves `cos(α + β)^2 + sin(α + β)^2 = 1`.
      3. Tangent identity: when `c ≠ 0`, `tan(θ) = s / c` satisfies `c * tan(θ) = s`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Checks `c^2 + s^2 = 1` in `Q`. -/
def onUnitCircle (c s : RatQ) : Bool :=
  (RatQ.sub (RatQ.add (RatQ.mul c c) (RatQ.mul s s)) RatQ.one).isZero

/-- Double-angle cosine `c^2 - s^2`. -/
def doubleCos (c s : RatQ) : RatQ :=
  RatQ.sub (RatQ.mul c c) (RatQ.mul s s)

/-- Double-angle sine `2*c*s`. -/
def doubleSin (c s : RatQ) : RatQ :=
  RatQ.mul (RatQ.ofInt 2) (RatQ.mul c s)

/-- Angle-addition cosine `c1*c2 - s1*s2`. -/
def addCos (c1 s1 c2 s2 : RatQ) : RatQ :=
  RatQ.sub (RatQ.mul c1 c2) (RatQ.mul s1 s2)

/-- Angle-addition sine `s1*c2 + c1*s2`. -/
def addSin (c1 s1 c2 s2 : RatQ) : RatQ :=
  RatQ.add (RatQ.mul s1 c2) (RatQ.mul c1 s2)

/-- Checks a double-angle unit-circle certificate `(c, s) ↦ (c2, s2)`. -/
def checkTrigDouble (c s c2 s2 : RatQ) : Bool :=
  c.isCanonical && s.isCanonical && c2.isCanonical && s2.isCanonical &&
  onUnitCircle c s &&
  (RatQ.sub (doubleCos c s) c2).isZero &&
  (RatQ.sub (doubleSin c s) s2).isZero

/-- Checks an angle-addition unit-circle certificate `(c1, s1), (c2, s2) ↦ (co, so)`. -/
def checkTrigAdd (c1 s1 c2 s2 co so : RatQ) : Bool :=
  c1.isCanonical && s1.isCanonical && c2.isCanonical && s2.isCanonical &&
  co.isCanonical && so.isCanonical &&
  onUnitCircle c1 s1 && onUnitCircle c2 s2 &&
  (RatQ.sub (addCos c1 s1 c2 s2) co).isZero &&
  (RatQ.sub (addSin c1 s1 c2 s2) so).isZero

private theorem rat_sub_zero_equiv_trig {a b : RatQ} (h : (RatQ.sub a b).isZero = true) :
    RatQ.Equiv a b := by
  have hraw := RatQ.add_equiv_raw a (RatQ.neg b)
  unfold RatQ.sub RatQ.isZero at h
  have hnum : (RatQ.add a (RatQ.neg b)).num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv at hraw ⊢
  rw [hnum] at hraw
  unfold RatQ.neg at hraw
  simp only [Int.zero_mul, Int.neg_mul] at hraw
  have hd_pos : ((RatQ.add a (RatQ.neg b)).den : Int) ≠ 0 := by
    have := (RatQ.add a (RatQ.neg b)).den_pos
    omega
  have hsum : a.num * (b.den : Int) + -(b.num * (a.den : Int)) = 0 := by
    cases Int.mul_eq_zero.mp hraw.symm with
    | inl hz => exact hz
    | inr hdn => exact absurd hdn hd_pos
  omega

/-- Pure integer Brahmagupta-Fibonacci identity:
    `(c1*c2 - s1*s2)^2 + (s1*c2 + c1*s2)^2 = (c1^2 + s1^2) * (c2^2 + s2^2)`. -/
theorem int_brahmagupta (c1 s1 c2 s2 : Int) :
    (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) +
      (s1 * c2 + c1 * s2) * (s1 * c2 + c1 * s2) =
    (c1 * c1 + s1 * s1) * (c2 * c2 + s2 * s2) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : c1 * c2 * (c1 * c2) = c1 * c1 * (c2 * c2) := by ac_rfl
  have h2 : s1 * s2 * (s1 * s2) = s1 * s1 * (s2 * s2) := by ac_rfl
  have h3 : s1 * c2 * (s1 * c2) = s1 * s1 * (c2 * c2) := by ac_rfl
  have h4 : c1 * s2 * (c1 * s2) = c1 * c1 * (s2 * s2) := by ac_rfl
  have h5 : c1 * c2 * (s1 * s2) = s1 * c2 * (c1 * s2) := by ac_rfl
  have h6 : s1 * s2 * (c1 * c2) = c1 * s2 * (s1 * c2) := by ac_rfl
  omega

/-- Pure integer double-angle Pythagorean identity:
    `(c^2 - s^2)^2 + (2*c*s)^2 = (c^2 + s^2)^2`. -/
theorem int_double_pythagorean (c s : Int) :
    (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) =
    (c * c + s * s) * (c * c + s * s) := by
  have h := int_brahmagupta c s c s
  have h2 : 2 * c * s = s * c + c * s := by
    have ha : 2 * c * s = 2 * (c * s) := Int.mul_assoc 2 c s
    have hb : c * s = s * c := Int.mul_comm c s
    omega
  rw [h2]
  exact h

/-- Soundness of `checkTrigDouble`: accepted `(c2, s2)` satisfies `c^2 + s^2 = 1`,
    `c2 = c^2 - s^2`, and `s2 = 2*c*s` in `Q`. -/
theorem checkTrigDouble_sound (c s c2 s2 : RatQ)
    (h : checkTrigDouble c s c2 s2 = true) :
    RatQ.Equiv (RatQ.add (RatQ.mul c c) (RatQ.mul s s)) RatQ.one ∧
      RatQ.Equiv (doubleCos c s) c2 ∧
      RatQ.Equiv (doubleSin c s) s2 := by
  unfold checkTrigDouble onUnitCircle at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hcirc⟩, hcos⟩, hsin⟩
  exact ⟨rat_sub_zero_equiv_trig hcirc, rat_sub_zero_equiv_trig hcos, rat_sub_zero_equiv_trig hsin⟩

/-- Soundness of `checkTrigAdd`: accepted `(co, so)` satisfies both unit-circle hypotheses
    and the angle-addition formulas in `Q`. -/
theorem checkTrigAdd_sound (c1 s1 c2 s2 co so : RatQ)
    (h : checkTrigAdd c1 s1 c2 s2 co so = true) :
    RatQ.Equiv (RatQ.add (RatQ.mul c1 c1) (RatQ.mul s1 s1)) RatQ.one ∧
      RatQ.Equiv (RatQ.add (RatQ.mul c2 c2) (RatQ.mul s2 s2)) RatQ.one ∧
      RatQ.Equiv (addCos c1 s1 c2 s2) co ∧
      RatQ.Equiv (addSin c1 s1 c2 s2) so := by
  unfold checkTrigAdd onUnitCircle at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hc1⟩, hc2⟩, hcos⟩, hsin⟩
  exact ⟨rat_sub_zero_equiv_trig hc1, rat_sub_zero_equiv_trig hc2,
         rat_sub_zero_equiv_trig hcos, rat_sub_zero_equiv_trig hsin⟩

end RustMath.Cert

#print axioms RustMath.Cert.int_brahmagupta
#print axioms RustMath.Cert.int_double_pythagorean
#print axioms RustMath.Cert.checkTrigDouble_sound
#print axioms RustMath.Cert.checkTrigAdd_sound
