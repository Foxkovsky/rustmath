import Std

/-!
Binary search used to recover a rational root in a strict isolator.
The sign oracle need only be correct at *interior* grid indices. If a
root is on this grid, the stated logarithmic budget suffices to find it.
-/

set_option autoImplicit false

namespace RustMath.RootGrid

def Agrees (f : Int → Ordering) (k l h : Int) : Prop :=
  ∀ i, l < i → i < h →
    (f i = .lt → i < k) ∧ (f i = .eq → i = k) ∧ (f i = .gt → k < i)

def search (f : Int → Ordering) : Nat → Int → Int → Option Int
  | 0, _, _ => none
  | n + 1, l, h =>
    let m := (l + h) / 2
    if l < m ∧ m < h then
      match f m with
      | .lt => search f n m h
      | .eq => some m
      | .gt => search f n l m
    else none

theorem searchSpec (f : Int → Ordering) (k : Int)
    (n : Nat) (l h : Int)
    (hl : l < k) (hh : k < h) (hf : Agrees f k l h) :
    (∀ x, search f n l h = some x → x = k) ∧
    ((h - l).toNat ≤ 2 ^ n → search f n l h = some k) := by
  induction n generalizing l h with
  | zero =>
    constructor
    · intro x hx
      simp [search] at hx
    · intro hb
      change (h - l).toNat ≤ 1 at hb
      omega
  | succ n ih =>
    simp only [search]
    generalize hm : (l + h) / 2 = m
    have mid : l < m ∧ m < h := by omega
    have half (hb : (h - l).toNat ≤ 2 ^ (n + 1)) :
        (m - l).toNat ≤ 2 ^ n ∧ (h - m).toNat ≤ 2 ^ n := by
      rw [Nat.pow_succ] at hb
      omega
    obtain ⟨isLt, isEq, isGt⟩ := hf m mid.1 mid.2
    simp only [if_pos mid]
    cases he : f m with
    | lt =>
      have r := ih m h (isLt he) hh (fun i a b => hf i (by omega) b)
      exact ⟨r.1, fun hb => r.2 (half hb).2⟩
    | gt =>
      have r := ih l m hl (isGt he) (fun i a b => hf i a (by omega))
      exact ⟨r.1, fun hb => r.2 (half hb).1⟩
    | eq =>
      have e := isEq he
      constructor
      · intro x hx
        exact (Option.some.inj hx).symm.trans e
      · intro _
        exact congrArg some e

-- This does not assume a root exists anywhere on the grid.
theorem sound (f : Int → Ordering) (n : Nat) (l h x : Int)
    (hit : search f n l h = some x) :
    l < x ∧ x < h ∧ f x = .eq := by
  induction n generalizing l h with
  | zero => simp [search] at hit
  | succ n ih =>
    simp only [search] at hit
    generalize hm : (l + h) / 2 = m at hit
    split at hit
    next ht =>
      cases he : f m with
      | lt =>
        simp only [he] at hit
        obtain ⟨a, b, c⟩ := ih m h hit
        exact ⟨by omega, b, c⟩
      | eq =>
        simp [he] at hit
        exact hit ▸ ⟨ht.1, ht.2, he⟩
      | gt =>
        simp only [he] at hit
        obtain ⟨a, b, c⟩ := ih l m hit
        exact ⟨a, by omega, c⟩
    next => contradiction

#print axioms searchSpec
#print axioms sound

end RustMath.RootGrid
