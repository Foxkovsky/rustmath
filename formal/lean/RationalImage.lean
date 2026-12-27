import Std

/-! Denominator clearing and branch selection for real algebraic images.
The statement begins with the source polynomials evaluated at the chosen
point. The input must be in the original domain. -/

namespace RustMath.RationalImage
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {R : Type} [Field R]

/-- Monic polynomial, lower coefficients in increasing order. -/
def eval (x : R) : List R → R
  | [] => 1
  | c :: cs => x * eval x cs + c

/-- Homogeneous evaluation with no division inside the recurrence. -/
def cleared (a b : R) : List R → R
  | [] => 1
  | c :: cs => a * cleared a b cs + b ^ (cs.length + 1) * c

theorem homogenize (a b x : R) (hx : b * x = a) (cs : List R) :
    cleared a b cs = b ^ cs.length * eval x cs := by
  induction cs with
  | nil => simp only [cleared, eval, List.length_nil, Semiring.pow_zero, Semiring.one_mul]
  | cons c cs ih =>
    simp only [cleared, eval, List.length_cons, ih, Semiring.pow_succ]
    rw [← hx]
    grind

theorem root (a b : R) (cs : List R) (hb : b ≠ 0)
    (h : cleared a b cs = 0) : eval (a / b) cs = 0 := by
  have hd : b * (a / b) = a := by
    rw [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel hb
    grind
  rw [homogenize a b (a / b) hd cs] at h
  exact (Field.of_mul_eq_zero h).resolve_left (fun e => hb (Field.of_pow_eq_zero _ _ e))

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem identify (a b lo hi chosen : R) (cs : List R)
    (hb : b ≠ 0) (h : cleared a b cs = 0)
    (cuts : (0 < b ∧ lo*b < a ∧ a < hi*b) ∨ (b < 0 ∧ a < lo*b ∧ hi*b < a))
    (unique : ∀ x, eval x cs = 0 → lo < x → x < hi → x = chosen) :
    a / b = chosen := by
  refine unique _ (root a b cs hb h) ?_ ?_
  · rw [Field.div_eq_mul_inv]
    rcases cuts with ⟨hp, hl, _⟩ | ⟨hn, hl, _⟩
    · exact (Field.IsOrdered.lt_mul_inv_iff_mul_lt lo a hp).mpr hl
    · exact (Field.IsOrdered.lt_mul_inv_iff_lt_mul_of_neg lo a hn).mpr hl
  · rw [Field.div_eq_mul_inv]
    rcases cuts with ⟨hp, _, hu⟩ | ⟨hn, _, hu⟩
    · exact (Field.IsOrdered.mul_inv_lt_iff_lt_mul a hi hp).mpr hu
    · exact (Field.IsOrdered.mul_inv_lt_iff_mul_lt_of_neg a hi hn).mpr hu

#print axioms homogenize
#print axioms root
#print axioms identify

end RustMath.RationalImage
