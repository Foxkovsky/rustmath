/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive Arbitrary-Degree Rational Root Theorem over Z, Monic Integer-Root
  Corollary, and Exact Quartic Vieta / Biquadratic Factoring Identities:
    1. Exact homogeneous polynomial evaluation `homEval [a_0, ..., a_d] p q = sum_{i=0}^d a_i * p^i * q^{d-i}`
    2. Exact reversal symmetry: `homEval cs.reverse q p = homEval cs p q`
    3. Arbitrary-degree Rational Root Theorem (`rational_root_theorem`):
         if `Nat.Coprime p.natAbs q.natAbs` and `homEval cs p q = 0`, then
           - `p ∣ a_0` (numerator divides the constant term)
           - `q ∣ a_d` (denominator divides the leading coefficient)
    4. Monic Rational Root Corollary (`monic_rational_root_is_int`):
         every rational root `p/q` (`q > 0`, `gcd(|p|, q) = 1`) of a monic integer polynomial
         satisfies `q = 1` and `p ∣ a_0`
    5. Exact Quartic Vieta Expansion & Biquadratic Factoring Identities over Int.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Integer power `a^n` (local helper). -/
def rrPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * rrPow a n

/-- Homogeneous evaluation of `P(x) = sum_{i=0}^{d} a_i x^i` (low-degree-first list)
    at `x = p / q`, cleared by `q^d`: `homEval [a_0, ..., a_d] p q = sum a_i p^i q^{d-i}`. -/
def homEval : List Int → Int → Int → Int
  | [], _, _ => 0
  | [a], _, _ => a
  | a :: b :: rest, p, q => a * rrPow q (rest.length + 1) + p * homEval (b :: rest) p q

private theorem rrPow_natAbs (a : Int) (n : Nat) :
    (rrPow a n).natAbs = a.natAbs ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold rrPow
    rw [Int.natAbs_mul, ih, Nat.pow_succ, Nat.mul_comm]

private theorem homEval_append_singleton (cs : List Int) (c p q : Int) :
    homEval (cs ++ [c]) p q =
      match cs with
      | [] => c
      | _ :: _ => q * homEval cs p q + c * rrPow p cs.length := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      change a * rrPow q 1 + p * c = q * a + c * rrPow p 1
      simp only [rrPow, Int.mul_one]
      rw [Int.mul_comm a q, Int.mul_comm p c]
    | cons b tail =>
      change a * rrPow q ((tail ++ [c]).length + 1) + p * homEval ((b :: tail) ++ [c]) p q =
        q * (a * rrPow q (tail.length + 1) + p * homEval (b :: tail) p q) +
          c * rrPow p (tail.length + 2)
      rw [ih]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      have hq : rrPow q (tail.length + 1 + 1) = q * rrPow q (tail.length + 1) := rfl
      have hp : rrPow p (tail.length + 2) = p * rrPow p (tail.length + 1) := rfl
      rw [hq, hp]
      rw [Int.mul_add, Int.mul_add]
      have e1 : a * (q * rrPow q (tail.length + 1)) = q * (a * rrPow q (tail.length + 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm a q, Int.mul_assoc]
      have e2 : p * (q * homEval (b :: tail) p q) = q * (p * homEval (b :: tail) p q) := by
        rw [← Int.mul_assoc, Int.mul_comm p q, Int.mul_assoc]
      have e3 : p * (c * rrPow p (tail.length + 1)) = c * (p * rrPow p (tail.length + 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm p c, Int.mul_assoc]
      rw [e1, e2, e3]
      omega

/-- 1. Exact reversal symmetry of homogeneous polynomial evaluation:
       `homEval cs.reverse q p = homEval cs p q`. -/
theorem homEval_reverse (cs : List Int) (p q : Int) :
    homEval cs.reverse q p = homEval cs p q := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      rw [List.reverse_cons, homEval_append_singleton]
      have hne : (b :: tail).reverse ≠ [] := by
        intro h
        have := congrArg List.length h
        simp at this
      cases hr : (b :: tail).reverse with
      | nil => exact absurd hr hne
      | cons h t =>
        dsimp only
        rw [← hr, ih, List.length_reverse]
        change p * homEval (b :: tail) p q + a * rrPow q (tail.length + 1) =
          a * rrPow q (tail.length + 1) + p * homEval (b :: tail) p q
        omega

private theorem coprime_pow_right {a b : Nat} (h : Nat.Coprime a b) (k : Nat) :
    Nat.Coprime a (b ^ k) := by
  induction k with
  | zero => exact Nat.coprime_one_right a
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right ih h

private theorem int_dvd_of_natAbs_dvd {a b : Int} (h : a.natAbs ∣ b.natAbs) : a ∣ b :=
  Int.natAbs_dvd_natAbs.mp h

/-- 2. Constant-term divisibility: if `gcd(|p|, |q|) = 1` and `homEval (a0 :: rest) p q = 0`,
       then `p ∣ a0`. -/
theorem rational_root_dvd_const {a0 : Int} {rest : List Int} {p q : Int}
    (hcop : Nat.Coprime p.natAbs q.natAbs)
    (hroot : homEval (a0 :: rest) p q = 0) :
    p ∣ a0 := by
  cases rest with
  | nil =>
    change a0 = 0 at hroot
    rw [hroot]
    exact Int.dvd_zero p
  | cons b tail =>
    change a0 * rrPow q (tail.length + 1) + p * homEval (b :: tail) p q = 0 at hroot
    have hmul : p ∣ a0 * rrPow q (tail.length + 1) := by
      refine ⟨-homEval (b :: tail) p q, ?_⟩
      rw [Int.mul_neg]
      omega
    have hnat : p.natAbs ∣ a0.natAbs * (q.natAbs ^ (tail.length + 1)) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hmul
      rw [Int.natAbs_mul, rrPow_natAbs] at h1
      exact h1
    have hcp : Nat.Coprime p.natAbs (q.natAbs ^ (tail.length + 1)) :=
      coprime_pow_right hcop (tail.length + 1)
    have hdvd : p.natAbs ∣ a0.natAbs := hcp.dvd_of_dvd_mul_right hnat
    exact int_dvd_of_natAbs_dvd hdvd

/-- 3. Arbitrary-degree Rational Root Theorem:
       For any integer polynomial `cs` with constant term `a0` and leading coefficient `ad`
       (i.e. `cs.head? = some a0` and `cs.getLast? = some ad`), if `gcd(|p|, |q|) = 1` and
       `homEval cs p q = 0`, then `p ∣ a0` AND `q ∣ ad`. -/
theorem rational_root_theorem {cs : List Int} {a0 ad p q : Int}
    (hhead : cs.head? = some a0)
    (hlast : cs.getLast? = some ad)
    (hcop : Nat.Coprime p.natAbs q.natAbs)
    (hroot : homEval cs p q = 0) :
    p ∣ a0 ∧ q ∣ ad := by
  have hp : p ∣ a0 := by
    cases cs with
    | nil => cases hhead
    | cons x xs =>
      cases hhead
      exact rational_root_dvd_const hcop hroot
  have hq : q ∣ ad := by
    have hrev_root : homEval cs.reverse q p = 0 := by
      rw [homEval_reverse]
      exact hroot
    have hrev_head : cs.reverse.head? = some ad := by
      rw [List.head?_reverse]
      exact hlast
    cases hr : cs.reverse with
    | nil =>
      rw [hr] at hrev_head
      cases hrev_head
    | cons y ys =>
      rw [hr] at hrev_head hrev_root
      cases hrev_head
      exact rational_root_dvd_const hcop.symm hrev_root
  exact ⟨hp, hq⟩

/-- 4. Monic Integer-Root Corollary:
       if a monic integer polynomial (`ad = 1`) has a reduced rational root `p / q` (`q > 0`),
       then `q = 1` (the root is an integer) and `p ∣ a0`. -/
theorem monic_rational_root_is_int {cs : List Int} {a0 p : Int} {q : Nat}
    (hhead : cs.head? = some a0)
    (hmonic : cs.getLast? = some 1)
    (hcop : Nat.Coprime p.natAbs q)
    (hroot : homEval cs p (q : Int) = 0) :
    q = 1 ∧ p ∣ a0 := by
  have hcop' : Nat.Coprime p.natAbs ((q : Int).natAbs) := by
    simpa using hcop
  have ⟨hp, hq⟩ := rational_root_theorem hhead hmonic hcop' hroot
  have hq_nat : q ∣ 1 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hq
    simpa using h1
  exact ⟨Nat.dvd_one.mp hq_nat, hp⟩

/-- 5. Exact Quartic Vieta Expansion:
       `(x - r1)(x - r2)(x - r3)(x - r4) = x^4 - s1 x^3 + s2 x^2 - s3 x + s4`. -/
theorem quartic_vieta_expand (x r1 r2 r3 r4 : Int) :
    (x - r1) * (x - r2) * (x - r3) * (x - r4) =
      x * x * x * x
      - (r1 + r2 + r3 + r4) * (x * x * x)
      + (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * (x * x)
      - (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * x
      + r1 * r2 * r3 * r4 := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
  have c1 : r1 * x * x * x = r1 * (x * x * x) := by ac_rfl
  have c2 : x * r2 * x * x = r2 * (x * x * x) := by ac_rfl
  have c3 : x * x * r3 * x = r3 * (x * x * x) := by ac_rfl
  have c4 : x * x * x * r4 = r4 * (x * x * x) := by ac_rfl
  have d1 : r1 * r2 * x * x = r1 * r2 * (x * x) := by ac_rfl
  have d2 : r1 * x * r3 * x = r1 * r3 * (x * x) := by ac_rfl
  have d3 : r1 * x * x * r4 = r1 * r4 * (x * x) := by ac_rfl
  have d4 : x * r2 * r3 * x = r2 * r3 * (x * x) := by ac_rfl
  have d5 : x * r2 * x * r4 = r2 * r4 * (x * x) := by ac_rfl
  have d6 : x * x * r3 * r4 = r3 * r4 * (x * x) := by ac_rfl
  have t2 : r1 * r2 * x * r4 = r1 * r2 * r4 * x := by ac_rfl
  have t3 : r1 * x * r3 * r4 = r1 * r3 * r4 * x := by ac_rfl
  have t4 : x * r2 * r3 * r4 = r2 * r3 * r4 * x := by ac_rfl
  rw [c1, c2, c3, c4, d1, d2, d3, d4, d5, d6, t2, t3, t4]
  omega

/-- 6. Exact Biquadratic Factoring Identity:
       `(x^2 - u)(x^2 - v) = x^4 - (u + v)x^2 + u * v`. -/
theorem biquadratic_factor (x u v : Int) :
    (x * x - u) * (x * x - v) = x * x * x * x - (u + v) * (x * x) + u * v := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
  have e1 : x * x * (x * x) = x * x * x * x := by ac_rfl
  have e2 : x * x * v = v * (x * x) := by ac_rfl
  rw [e1, e2]
  omega

end RustMath.Cert
