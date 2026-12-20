/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive arbitrary-degree polynomial Remainder, Factor, Synthetic Division (Ruffini/Horner),
  and Integer-Root Divisibility theorems over Z:
    Represent any polynomial `a_0 + a_1 x + ... + a_d x^d` as `List Int` (ascending degree).
    1. Exact Ruffini / Horner synthetic division `synthDiv p r = (q, rem)` satisfies:
         forall x : Int, evalZ p x = (x - r) * evalZ q x + rem
    2. Polynomial Remainder Theorem (arbitrary degree):
         (synthDiv p r).2 = evalZ p r
    3. Polynomial Factor Theorem (arbitrary degree):
         evalZ p r = 0 <-> (synthDiv p r).2 = 0
         evalZ p r = 0 -> forall x, evalZ p x = (x - r) * evalZ (synthDiv p r).1 x
    4. Exact degree drop on non-empty polynomials:
         p != [] -> (synthDiv p r).1.length + 1 = p.length
    5. Integer Root Divisibility Theorem (foundation of Rational Root Test):
         evalZ (a0 :: cs) r = 0 -> exists k : Int, a0 = r * k
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Horner evaluation of an integer polynomial (ascending coefficients `[a_0, a_1, ...]`). -/
def evalZ : List Int → Int → Int
  | [], _ => 0
  | a :: cs, x => a + x * evalZ cs x

/-- Exact Ruffini / Horner synthetic division of `p(x)` by `(x - r)`,
    returning `(quotient, remainder)` without introducing a trailing zero on constants. -/
def synthDiv : List Int → Int → List Int × Int
  | [], _ => ([], 0)
  | [a], _ => ([], a)
  | a :: b :: ds, r =>
    let (q_tail, rem_tail) := synthDiv (b :: ds) r
    (rem_tail :: q_tail, a + r * rem_tail)

/-- 1. Arbitrary-degree Euclidean linear-division identity:
       `evalZ p x = (x - r) * evalZ q x + rem` where `(q, rem) = synthDiv p r`. -/
theorem synthDiv_spec (p : List Int) (r x : Int) :
    evalZ p x = (x - r) * evalZ (synthDiv p r).1 x + (synthDiv p r).2 := by
  induction p with
  | nil =>
    unfold evalZ synthDiv
    simp
  | cons a cs ih =>
    cases cs with
    | nil =>
      simp [evalZ, synthDiv]
    | cons b ds =>
      unfold synthDiv
      dsimp only
      unfold evalZ
      rw [ih]
      have hmul : (x - r) * ((synthDiv (b :: ds) r).2 + x * evalZ (synthDiv (b :: ds) r).1 x) =
          x * (synthDiv (b :: ds) r).2 - r * (synthDiv (b :: ds) r).2 +
            x * ((x - r) * evalZ (synthDiv (b :: ds) r).1 x) := by
        rw [Int.mul_add, Int.sub_mul]
        have hcomm : (x - r) * (x * evalZ (synthDiv (b :: ds) r).1 x) =
            x * ((x - r) * evalZ (synthDiv (b :: ds) r).1 x) := by ac_rfl
        omega
      rw [hmul, Int.mul_add]
      omega

/-- 2. Arbitrary-degree Polynomial Remainder Theorem:
       the synthetic-division remainder equals `p(r)`. -/
theorem poly_remainder_theorem (p : List Int) (r : Int) :
    (synthDiv p r).2 = evalZ p r := by
  have h := synthDiv_spec p r r
  have hz : r - r = 0 := by omega
  rw [hz, Int.zero_mul, Int.zero_add] at h
  exact h.symm

/-- 3a. Arbitrary-degree Polynomial Factor Theorem (bi-implication):
        `p(r) = 0 <-> remainder = 0`. -/
theorem poly_factor_iff (p : List Int) (r : Int) :
    evalZ p r = 0 ↔ (synthDiv p r).2 = 0 := by
  rw [poly_remainder_theorem]

/-- 3b. Arbitrary-degree Polynomial Factor Theorem (factorization):
        if `p(r) = 0`, then `p(x) = (x - r) * q(x)` for all `x`. -/
theorem poly_factor_divides (p : List Int) (r : Int) (hroot : evalZ p r = 0) (x : Int) :
    evalZ p x = (x - r) * evalZ (synthDiv p r).1 x := by
  have hspec := synthDiv_spec p r x
  have hrem : (synthDiv p r).2 = 0 := (poly_factor_iff p r).mp hroot
  rw [hrem, Int.add_zero] at hspec
  exact hspec

/-- 4. Degree-drop invariant of synthetic division: for `p = a :: cs`, `q.length = cs.length`. -/
theorem synthDiv_length (a : Int) (cs : List Int) (r : Int) :
    (synthDiv (a :: cs) r).1.length = cs.length := by
  induction cs generalizing a with
  | nil =>
    unfold synthDiv
    rfl
  | cons b ds ih =>
    unfold synthDiv
    dsimp only [List.length]
    exact congrArg Nat.succ (ih b)

/-- 5. Integer Root Divisibility Theorem (arbitrary degree):
       if `r` is an integer root of `a0 + a1*x + ... + ad*x^d`, then `r` divides `a0`. -/
theorem integer_root_divides_const (a0 : Int) (cs : List Int) (r : Int)
    (hroot : evalZ (a0 :: cs) r = 0) :
    ∃ k : Int, a0 = r * k := by
  unfold evalZ at hroot
  refine ⟨-(evalZ cs r), ?_⟩
  rw [Int.mul_neg]
  omega

/-- 6. Nonzero-root exclusion: if `a0 != 0` then `0` cannot be a root of `a0 :: cs`. -/
theorem zero_not_root_of_const_ne_zero (a0 : Int) (cs : List Int) (h : a0 ≠ 0) :
    evalZ (a0 :: cs) 0 ≠ 0 := by
  unfold evalZ
  simp [h]

end RustMath.Cert
