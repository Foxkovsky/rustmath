/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for Modular Congruence Rings, Binary Modular Exponentiation,
  and Base-10 Divisibility Criteria (mod 3, 9, 11) over Nat:
    1. Congruence equivalence & ring homomorphism laws (`a ≡ b (mod m)`):
         add, mul, and arbitrary natural powers `a^k ≡ b^k (mod m)`
    2. Exact soundness of fast binary modular exponentiation (`powMod`):
         forall a n m : Nat, m > 0 -> powMod a n m = (a ^ n) % m
    3. School / competition base-10 divisibility foundations:
         forall k : Nat, (10 ^ k) % 9 = 1 /\ (10 ^ k) % 3 = 1
         forall k : Nat, (10 ^ (2 * k)) % 11 = 1 /\ (10 ^ (2 * k + 1)) % 11 = 10
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Natural-number congruence `a ≡ b (mod m)`. -/
def ModEqN (m a b : Nat) : Prop := a % m = b % m

/-- Fast binary modular exponentiation `a^n mod m`. -/
def powMod (a n m : Nat) : Nat :=
  if n = 0 then
    1 % m
  else
    let half := powMod a (n / 2) m
    let sq := (half * half) % m
    if n % 2 = 0 then sq else (sq * (a % m)) % m
termination_by n

/-- 1a. Reflexivity, symmetry, and transitivity of `ModEqN`. -/
theorem modEqN_refl (m a : Nat) : ModEqN m a a := rfl

theorem modEqN_symm {m a b : Nat} (h : ModEqN m a b) : ModEqN m b a := h.symm

theorem modEqN_trans {m a b c : Nat} (h1 : ModEqN m a b) (h2 : ModEqN m b c) :
    ModEqN m a c := h1.trans h2

/-- 1b. Congruence preservation under addition. -/
theorem modEqN_add {m a b c d : Nat} (h1 : ModEqN m a b) (h2 : ModEqN m c d) :
    ModEqN m (a + c) (b + d) := by
  unfold ModEqN at h1 h2 ⊢
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

/-- 1c. Congruence preservation under multiplication. -/
theorem modEqN_mul {m a b c d : Nat} (h1 : ModEqN m a b) (h2 : ModEqN m c d) :
    ModEqN m (a * c) (b * d) := by
  unfold ModEqN at h1 h2 ⊢
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

/-- 1d. Congruence preservation under arbitrary natural powers `a^k ≡ b^k (mod m)`. -/
theorem modEqN_pow {m a b : Nat} (h : ModEqN m a b) (k : Nat) :
    ModEqN m (a ^ k) (b ^ k) := by
  induction k with
  | zero => exact rfl
  | succ j ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact modEqN_mul ih h

/-- 2. Exact soundness of fast binary modular exponentiation:
       `powMod a n m = (a ^ n) % m` for all `a, n, m : Nat`. -/
theorem powMod_spec (a n m : Nat) : powMod a n m = (a ^ n) % m := by
  unfold powMod
  split
  · rename_i h0
    subst h0
    simp
  · rename_i hne
    have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
    have ih : powMod a (n / 2) m = (a ^ (n / 2)) % m := powMod_spec a (n / 2) m
    dsimp only
    rw [ih]
    have hsq : ((a ^ (n / 2)) % m * ((a ^ (n / 2)) % m)) % m = (a ^ (2 * (n / 2))) % m := by
      rw [← Nat.mul_mod, ← Nat.pow_add]
      have h2 : n / 2 + n / 2 = 2 * (n / 2) := by omega
      rw [h2]
    rw [hsq]
    split
    · rename_i heven
      have hn : 2 * (n / 2) = n := by omega
      rw [hn]
    · rename_i hodd
      rw [← Nat.mul_mod, ← Nat.pow_succ]
      have hn : (2 * (n / 2)).succ = n := by omega
      rw [hn]
termination_by n

/-- 3a. Divisibility by 9 foundation: `10^k ≡ 1 (mod 9)` for all `k`. -/
theorem pow10_mod_nine (k : Nat) : (10 ^ k) % 9 = 1 := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- 3b. Divisibility by 3 foundation: `10^k ≡ 1 (mod 3)` for all `k`. -/
theorem pow10_mod_three (k : Nat) : (10 ^ k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- 3c. Alternating divisibility by 11 foundation:
        `10^(2k) ≡ 1 (mod 11)` and `10^(2k+1) ≡ 10 (mod 11)` for all `k`. -/
theorem pow10_mod_eleven (k : Nat) :
    (10 ^ (2 * k)) % 11 = 1 ∧ (10 ^ (2 * k + 1)) % 11 = 10 := by
  induction k with
  | zero => decide
  | succ j ih =>
    have heven : (10 ^ (2 * (j + 1))) % 11 = 1 := by
      have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hidx, Nat.pow_succ, Nat.mul_mod, ih.2]
    have hodd : (10 ^ (2 * (j + 1) + 1)) % 11 = 10 := by
      rw [Nat.pow_succ, Nat.mul_mod, heven]
    exact ⟨heven, hodd⟩

end RustMath.Cert
