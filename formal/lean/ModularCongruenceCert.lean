/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive formal proofs for modular arithmetic, linear congruences via Bezout inverses,
  and the two-modulus Chinese Remainder Theorem (existence & uniqueness modulo m1 * m2):
    1. Congruence ring laws (`ModEq m a b := a % m = b % m`):
         reflexivity, symmetry, transitivity, add, mul, and power congruence.
    2. Linear congruence soundness & uniqueness:
         a * u + m * v = 1 -> ModEq m (a * (u * b)) b
         a * u + m * v = 1 -> ModEq m (a * y) b -> ModEq m y (u * b)
    3. Two-modulus Chinese Remainder Theorem (CRT):
         m1 * u + m2 * v = 1 ->
           let x := r1 + m1 * u * (r2 - r1)
           ModEq m1 x r1 /\ ModEq m2 x r2
         m1 * u + m2 * v = 1 -> ModEq m1 x y -> ModEq m2 x y -> ModEq (m1 * m2) x y
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import BinomialPascalCert

namespace RustMath.Cert

/-- Modular congruence `a ≡ b (mod m)` over `Int` using Lean's Euclidean `Int.emod`. -/
def ModEq (m a b : Int) : Prop :=
  a % m = b % m

theorem modEq_refl (m a : Int) : ModEq m a a := rfl
theorem modEq_symm {m a b : Int} (h : ModEq m a b) : ModEq m b a := h.symm
theorem modEq_trans {m a b c : Int} (h1 : ModEq m a b) (h2 : ModEq m b c) : ModEq m a c :=
  h1.trans h2

/-- 1a. Congruence respects addition. -/
theorem modEq_add {m a b c d : Int} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a + c) (b + d) := by
  unfold ModEq at h1 h2 ⊢
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

/-- 1b. Congruence respects multiplication. -/
theorem modEq_mul {m a b c d : Int} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a * c) (b * d) := by
  unfold ModEq at h1 h2 ⊢
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

/-- 1c. Congruence respects natural exponentiation (modular fast powering). -/
theorem modEq_pow {m a b : Int} (h : ModEq m a b) :
    ∀ k : Nat, ModEq m (intPow a k) (intPow b k)
  | 0 => rfl
  | k + 1 => modEq_mul (modEq_pow h k) h

/-- Divisibility characterization: adding any multiple of `m` preserves residue modulo `m`. -/
theorem modEq_add_mul (m a k : Int) : ModEq m (a + m * k) a := by
  unfold ModEq
  rw [Int.add_mul_emod_self_left]

/-- Exact divisibility form: `m ∣ (a - b) -> ModEq m a b`. -/
theorem modEq_of_sub_eq_mul {m a b k : Int} (h : a - b = m * k) : ModEq m a b := by
  have heq : a = b + m * k := by omega
  rw [heq]
  exact modEq_add_mul m b k

/-- Converse divisibility: `ModEq m a b -> ∃ k, a - b = m * k`. -/
theorem sub_eq_mul_of_modEq {m a b : Int} (h : ModEq m a b) :
    ∃ k : Int, a - b = m * k := by
  unfold ModEq at h
  refine ⟨a / m - b / m, ?_⟩
  have ha := Int.mul_ediv_add_emod a m
  have hb := Int.mul_ediv_add_emod b m
  rw [Int.mul_sub]
  omega

/-- 2a. Bezout inverse law: `a * u + m * v = 1 -> ModEq m (a * u) 1`. -/
theorem modEq_bezout_inv {m a u v : Int} (h : a * u + m * v = 1) :
    ModEq m (a * u) 1 := by
  apply modEq_of_sub_eq_mul (k := -v)
  have hneg : m * (-v) = -(m * v) := Int.mul_neg m v
  omega

/-- 2b. Linear congruence existence: `a * u + m * v = 1 -> ModEq m (a * (u * b)) b`. -/
theorem linear_congruence_solves {m a b u v : Int} (h : a * u + m * v = 1) :
    ModEq m (a * (u * b)) b := by
  have hinv := modEq_bezout_inv h
  have hmul := modEq_mul hinv (modEq_refl m b)
  have hassoc : a * (u * b) = (a * u) * b := by ac_rfl
  rw [hassoc]
  simpa [Int.one_mul] using hmul

/-- 2c. Linear congruence uniqueness modulo `m`: any `y` with `a * y ≡ b` satisfies `y ≡ u * b`. -/
theorem linear_congruence_unique {m a b u v y : Int}
    (h : a * u + m * v = 1) (hy : ModEq m (a * y) b) :
    ModEq m y (u * b) := by
  have hinv := modEq_bezout_inv h
  have h1 : ModEq m (u * (a * y)) (u * b) := modEq_mul (modEq_refl m u) hy
  have h2 : ModEq m ((a * u) * y) (1 * y) := modEq_mul hinv (modEq_refl m y)
  have hcomm : u * (a * y) = (a * u) * y := by ac_rfl
  rw [hcomm] at h1
  rw [Int.one_mul] at h2
  exact modEq_trans (modEq_symm h2) h1

/-- 3a. Constructive Chinese Remainder Theorem (existence) for coprime moduli `m1, m2`. -/
theorem crt_two_exists {m1 m2 r1 r2 u v : Int} (hcop : m1 * u + m2 * v = 1) :
    let x := r1 + m1 * u * (r2 - r1)
    ModEq m1 x r1 ∧ ModEq m2 x r2 := by
  dsimp only
  constructor
  · apply modEq_of_sub_eq_mul (k := u * (r2 - r1))
    have hassoc : m1 * u * (r2 - r1) = m1 * (u * (r2 - r1)) := by ac_rfl
    omega
  · apply modEq_of_sub_eq_mul (k := -v * (r2 - r1))
    have hmul : (m1 * u + m2 * v) * (r2 - r1) = 1 * (r2 - r1) := congrArg (· * (r2 - r1)) hcop
    rw [Int.add_mul, Int.one_mul] at hmul
    have hneg : m2 * (-v * (r2 - r1)) = -(m2 * v * (r2 - r1)) := by
      rw [Int.neg_mul, Int.mul_neg]
      have hassoc : m2 * (v * (r2 - r1)) = m2 * v * (r2 - r1) := by ac_rfl
      rw [hassoc]
    omega

/-- 3b. Constructive Chinese Remainder Theorem (uniqueness modulo `m1 * m2`). -/
theorem crt_two_unique {m1 m2 u v x y : Int}
    (hcop : m1 * u + m2 * v = 1)
    (h1 : ModEq m1 x y) (h2 : ModEq m2 x y) :
    ModEq (m1 * m2) x y := by
  obtain ⟨k1, hk1⟩ := sub_eq_mul_of_modEq h1
  obtain ⟨k2, hk2⟩ := sub_eq_mul_of_modEq h2
  apply modEq_of_sub_eq_mul (k := u * k2 + v * k1)
  have hcomb : (x - y) * 1 = (x - y) * (m1 * u + m2 * v) := congrArg ((x - y) * ·) hcop.symm
  rw [Int.mul_one, Int.mul_add] at hcomb
  have t1 : (x - y) * (m1 * u) = m1 * m2 * (u * k2) := by
    rw [hk2]; ac_rfl
  have t2 : (x - y) * (m2 * v) = m1 * m2 * (v * k1) := by
    rw [hk1]; ac_rfl
  rw [t1, t2, ← Int.mul_add] at hcomb
  exact hcomb

end RustMath.Cert
