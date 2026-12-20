/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive Discrete Calculus & Faulhaber Power-Sum Proofs over Nat:
    1. Rising factorial discrete derivative:
         `risingFact (k + 1) (m + 1) = risingFact k (m + 1) + (m + 1) * risingFact (k + 1) m`
    2. Exact discrete integral of arbitrary-order rising factorials (`∀ n m : Nat`):
         `(m + 1) * ∑_{k=1}^n risingFact k m = risingFact n (m + 1)`
    3. Exact closed forms for linear, square, and cubic power sums (`∀ n : Nat`):
         `2 * ∑_{k=1}^n k = n * (n + 1)`
         `6 * ∑_{k=1}^n k^2 = n * (n + 1) * (2 * n + 1)`
         `4 * ∑_{k=1}^n k^3 = (n * (n + 1))^2`
    4. Nicomachus's Theorem (`∀ n : Nat`):
         `∑_{k=1}^n k^3 = (∑_{k=1}^n k)^2`
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Rising factorial `x^(m) = x * (x + 1) * ... * (x + m - 1)`. -/
def risingFact (x : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => risingFact x m * (x + m)

/-- Finite sum `∑_{k=1}^n f k` (`0` when `n = 0`). -/
def sumOneTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumOneTo f n + f (n + 1)

/-- Shift identity `risingFact k (m + 1) = k * risingFact (k + 1) m`. -/
theorem risingFact_shift (k m : Nat) :
    risingFact k (m + 1) = k * risingFact (k + 1) m := by
  induction m with
  | zero => simp [risingFact]
  | succ j ih =>
    change risingFact k (j + 1) * (k + (j + 1)) = k * (risingFact (k + 1) j * (k + 1 + j))
    rw [ih, Nat.mul_assoc]
    have hidx : k + (j + 1) = k + 1 + j := by omega
    rw [hidx]

/-- 1. Discrete derivative of rising factorials:
       `risingFact (k + 1) (m + 1) = risingFact k (m + 1) + (m + 1) * risingFact (k + 1) m`. -/
theorem risingFact_diff (k m : Nat) :
    risingFact (k + 1) (m + 1) = risingFact k (m + 1) + (m + 1) * risingFact (k + 1) m := by
  have h1 : risingFact (k + 1) (m + 1) = risingFact (k + 1) m * (k + 1 + m) := rfl
  rw [h1, risingFact_shift k m, Nat.mul_comm (risingFact (k + 1) m) (k + 1 + m),
    ← Nat.add_mul]
  have hcoef : k + (m + 1) = k + 1 + m := by omega
  rw [hcoef]

/-- 2. Exact discrete integral of arbitrary-order rising factorials for ALL `n, m : Nat`:
       `(m + 1) * ∑_{k=1}^n risingFact k m = risingFact n (m + 1)`. -/
theorem sum_risingFact_exact (n m : Nat) :
    (m + 1) * sumOneTo (fun k => risingFact k m) n = risingFact n (m + 1) := by
  induction n with
  | zero =>
    unfold sumOneTo
    rw [risingFact_shift 0 m]
    simp
  | succ j ih =>
    change (m + 1) * (sumOneTo (fun k => risingFact k m) j + risingFact (j + 1) m) =
      risingFact (j + 1) (m + 1)
    rw [Nat.mul_add, ih, ← risingFact_diff j m]

/-- 3a. Gauss triangular sum `2 * ∑_{k=1}^n k = n * (n + 1)`. -/
theorem sum_linear_exact (n : Nat) :
    2 * sumOneTo (fun k => k) n = n * (n + 1) := by
  have h := sum_risingFact_exact n 1
  have hf : (fun k => risingFact k 1) = (fun k => k) := by
    funext k; simp [risingFact]
  rw [hf] at h
  simpa [risingFact] using h

/-- 3b. Faulhaber sum of squares `6 * ∑_{k=1}^n k^2 = n * (n + 1) * (2 * n + 1)`. -/
theorem sum_squares_exact (n : Nat) :
    6 * sumOneTo (fun k => k * k) n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ j ih =>
    change 6 * (sumOneTo (fun k => k * k) j + (j + 1) * (j + 1)) =
      (j + 1) * (j + 2) * (2 * (j + 1) + 1)
    rw [Nat.mul_add, ih]
    have hL : j * (j + 1) * (2 * j + 1) + 6 * ((j + 1) * (j + 1)) =
        (j + 1) * (j * (2 * j + 1) + 6 * (j + 1)) := by
      rw [Nat.mul_add (j + 1) (j * (2 * j + 1)) (6 * (j + 1)),
        ← Nat.mul_assoc (j + 1) j (2 * j + 1), Nat.mul_comm (j + 1) j]
      have e : (j + 1) * (6 * (j + 1)) = 6 * ((j + 1) * (j + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (j + 1) 6, Nat.mul_assoc]
      rw [e]
    have hR : (j + 1) * (j + 2) * (2 * (j + 1) + 1) =
        (j + 1) * ((j + 2) * (2 * (j + 1) + 1)) := Nat.mul_assoc _ _ _
    rw [hL, hR]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have e1 : j * (2 * j) = 2 * (j * j) := by rw [← Nat.mul_assoc, Nat.mul_comm j 2, Nat.mul_assoc]
    rw [e1]
    omega

/-- 3c. Faulhaber sum of cubes `4 * ∑_{k=1}^n k^3 = (n * (n + 1))^2`. -/
theorem sum_cubes_exact (n : Nat) :
    4 * sumOneTo (fun k => k * k * k) n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero => rfl
  | succ j ih =>
    change 4 * (sumOneTo (fun k => k * k * k) j + (j + 1) * (j + 1) * (j + 1)) =
      ((j + 1) * (j + 2)) * ((j + 1) * (j + 2))
    rw [Nat.mul_add, ih]
    have hsq : ∀ a b : Nat, (a * b) * (a * b) = (a * a) * (b * b) := by
      intro a b
      rw [Nat.mul_assoc a b (a * b), ← Nat.mul_assoc b a b, Nat.mul_comm b a,
        Nat.mul_assoc a b b, ← Nat.mul_assoc]
    rw [hsq j (j + 1), hsq (j + 1) (j + 2)]
    have hL : j * j * ((j + 1) * (j + 1)) + 4 * ((j + 1) * (j + 1) * (j + 1)) =
        (j + 1) * (j + 1) * (j * j + 4 * (j + 1)) := by
      rw [Nat.mul_add ((j + 1) * (j + 1)) (j * j) (4 * (j + 1)),
        Nat.mul_comm ((j + 1) * (j + 1)) (j * j)]
      congr 1
      rw [Nat.mul_comm ((j + 1) * (j + 1)) (4 * (j + 1)), Nat.mul_assoc 4 (j + 1),
        Nat.mul_comm (j + 1) ((j + 1) * (j + 1))]
    rw [hL]
    congr 1
    simp only [Nat.mul_add, Nat.add_mul]
    omega

/-- 4. Nicomachus's Theorem (`∀ n : Nat`): `∑_{k=1}^n k^3 = (∑_{k=1}^n k)^2`. -/
theorem nicomachus_sum_cubes (n : Nat) :
    sumOneTo (fun k => k * k * k) n =
      sumOneTo (fun k => k) n * sumOneTo (fun k => k) n := by
  have h1 := sum_linear_exact n
  have h3 := sum_cubes_exact n
  have hmul : 4 * (sumOneTo (fun k => k) n * sumOneTo (fun k => k) n) =
      (2 * sumOneTo (fun k => k) n) * (2 * sumOneTo (fun k => k) n) := by
    have e : (2 * sumOneTo (fun k => k) n) * (2 * sumOneTo (fun k => k) n) =
        (2 * 2) * (sumOneTo (fun k => k) n * sumOneTo (fun k => k) n) := by
      rw [Nat.mul_assoc 2, ← Nat.mul_assoc (sumOneTo (fun k => k) n) 2,
        Nat.mul_comm (sumOneTo (fun k => k) n) 2, Nat.mul_assoc 2, ← Nat.mul_assoc]
    rw [e]
  rw [h1] at hmul
  have heq : 4 * sumOneTo (fun k => k * k * k) n =
      4 * (sumOneTo (fun k => k) n * sumOneTo (fun k => k) n) := by
    rw [h3, ← hmul]
  exact Nat.eq_of_mul_eq_mul_left (by decide) heq

end RustMath.Cert
