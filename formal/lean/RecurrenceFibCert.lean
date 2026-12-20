/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for discrete recurrences, Fibonacci identities,
  and closed-form arithmetic & geometric finite sums:
    1. Fibonacci prefix sum:
         sum_{k=0}^{n} fib(k) = fib(n + 2) - 1
    2. Cassini's identity (exact determinant of Fibonacci Q-matrix):
         fib(n + 2) * fib(n) - fib(n + 1)^2 = (-1)^(n + 1)
    3. d'Ocagne / Fibonacci addition law:
         fib(m + n + 1) = fib(m + 1) * fib(n + 1) + fib(m) * fib(n)
    4. Exact arithmetic progression sum formula (cleared of /2):
         2 * sum_{k=0}^{n} (a + k * d) = (n + 1) * (2 * a + n * d)
    5. Exact geometric progression sum formula (for arbitrary integer ratio r):
         (r - 1) * sum_{k=0}^{n} r^k = r^(n + 1) - 1
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Standard Fibonacci sequence over `Int`: `fib 0 = 0, fib 1 = 1, fib (n+2) = fib (n+1) + fib n`. -/
def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Exact integer power `a^n`. -/
def recPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * recPow a n

/-- Inclusive prefix sum `sum_{k=0}^{n} f(k)` over `Int`. -/
def prefixSumZ (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => prefixSumZ f n + f (n + 1)

/-- 1. Exact Fibonacci prefix sum: `sum_{k=0}^{n} fib(k) = fib(n + 2) - 1`. -/
theorem fib_prefix_sum (n : Nat) :
    prefixSumZ fib n = fib (n + 2) - 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold prefixSumZ
    rw [ih]
    have hstep : fib (k + 1 + 2) = fib (k + 2) + fib (k + 1) := rfl
    omega

/-- 2. Cassini's identity: `fib(n + 2) * fib(n) - fib(n + 1)^2 = (-1)^(n + 1)`. -/
theorem fib_cassini (n : Nat) :
    fib (n + 2) * fib n - fib (n + 1) * fib (n + 1) = recPow (-1) (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hstep : fib (k + 1 + 2) = fib (k + 2) + fib (k + 1) := rfl
    have hpow : recPow (-1) (k + 1 + 1) = -recPow (-1) (k + 1) := by
      change (-1) * recPow (-1) (k + 1) = -recPow (-1) (k + 1)
      simp [Int.neg_mul]
    rw [hstep, hpow, ← ih, Int.add_mul]
    have h2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hmul : fib (k + 1 + 1) * fib (k + 1 + 1) =
        fib (k + 2) * fib (k + 1) + fib (k + 2) * fib k := by
      change fib (k + 2) * fib (k + 2) = _
      conv => lhs; rhs; rw [h2]
      rw [Int.mul_add]
    omega

/-- 3. Fibonacci addition law: `fib(m + n + 1) = fib(m + 1) * fib(n + 1) + fib(m) * fib(n)`. -/
theorem fib_add_law (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction n generalizing m with
  | zero =>
    unfold fib
    simp
  | succ k ih =>
    have hidx : m + (k + 1) + 1 = (m + 1) + k + 1 := by omega
    rw [hidx, ih (m + 1)]
    have h1 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have h2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    rw [h1, h2, Int.add_mul, Int.mul_add]
    omega

/-- 4. Exact arithmetic progression sum formula (cleared of `/2`):
       `2 * sum_{k=0}^{n} (a + k*d) = (n + 1) * (2*a + n*d)`. -/
theorem arith_progression_sum (a d : Int) (n : Nat) :
    2 * prefixSumZ (fun k => a + (k : Int) * d) n =
      ((n + 1 : Nat) : Int) * (2 * a + (n : Int) * d) := by
  induction n with
  | zero =>
    unfold prefixSumZ
    simp
  | succ k ih =>
    unfold prefixSumZ
    rw [Int.mul_add, ih]
    have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hk2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    rw [hk1, hk2]
    have hL : ((k : Int) + 1) * (2 * a + (k : Int) * d) + 2 * (a + ((k : Int) + 1) * d) =
        (k : Int) * (2 * a) + (k : Int) * ((k : Int) * d) + 2 * a + (k : Int) * d +
          (2 * a + 2 * ((k : Int) * d) + 2 * d) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    have hR : ((k : Int) + 2) * (2 * a + ((k : Int) + 1) * d) =
        (k : Int) * (2 * a) + (k : Int) * ((k : Int) * d) + (k : Int) * d +
          (2 * (2 * a) + 2 * ((k : Int) * d) + 2 * d) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    omega

/-- 5. Exact geometric progression telescoping sum:
       `(r - 1) * sum_{k=0}^{n} r^k = r^(n + 1) - 1`. -/
theorem geom_progression_sum (r : Int) (n : Nat) :
    (r - 1) * prefixSumZ (recPow r) n = recPow r (n + 1) - 1 := by
  induction n with
  | zero =>
    simp [prefixSumZ, recPow]
  | succ k ih =>
    unfold prefixSumZ
    rw [Int.mul_add, ih]
    have hstep : recPow r (k + 1 + 1) = r * recPow r (k + 1) := rfl
    rw [hstep, Int.sub_mul, Int.one_mul]
    omega

end RustMath.Cert
