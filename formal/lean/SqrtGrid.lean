import Std

/-!
A grid certificate for outward rounding of a nonnegative rational
square root. For n/d on a grid with scale s, take N = n * s^2.
-/

set_option autoImplicit false

namespace RustMath.SqrtGrid

theorem cell {N d a : Nat} (hd : 0 < d)
    (lo : a ^ 2 ≤ N / d)
    (hi : N / d < (a + 1) ^ 2) :
    d * a ^ 2 ≤ N ∧ N < d * (a + 1) ^ 2 := by
  have h0 := Nat.mod_add_div N d
  have h1 := Nat.mod_lt N hd
  have h2 := Nat.mul_le_mul_left d lo
  have h3 := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at h3
  omega

def upperIndex (N d a : Nat) : Nat :=
  if d * a ^ 2 = N then a else a + 1

theorem enclosure {N d a : Nat} (hd : 0 < d)
    (lo : a ^ 2 ≤ N / d)
    (hi : N / d < (a + 1) ^ 2) :
    d * a ^ 2 ≤ N ∧
    N ≤ d * (upperIndex N d a) ^ 2 ∧
    a ≤ upperIndex N d a ∧
    upperIndex N d a ≤ a + 1 := by
  obtain ⟨hl, hu⟩ := cell hd lo hi
  by_cases e : d * a ^ 2 = N
  · simp only [upperIndex, if_pos e]
    omega
  · simp only [upperIndex, if_neg e]
    omega

#print axioms cell
#print axioms enclosure

end RustMath.SqrtGrid
