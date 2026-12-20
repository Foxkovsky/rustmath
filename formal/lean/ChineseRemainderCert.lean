/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive Chinese Remainder Theorem (CRT) over Z:
    1. Constructive Bezout witness formula `crtSol m n u v a b = a * v * n + b * u * m`:
         if `u * m + v * n = 1`, then `m ∣ (x - a)` AND `n ∣ (x - b)`
    2. Coprime product divisibility (`coprime_mul_dvd_int`):
         if `Nat.Coprime m n`, `(m : Int) ∣ d`, and `(n : Int) ∣ d`, then `((m * n : Nat) : Int) ∣ d`
    3. Exact CRT Uniqueness modulo `m * n` (`crt_unique`):
         any two simultaneous solutions are congruent modulo `m * n`
    4. Canonical CRT Solution in `[0, m * n)` (`crt_canonical`):
         reduced remainder `x0 = (crtSol m n u v a b) % (m * n)` satisfies `0 ≤ x0 < m * n`,
         solves both congruences, and is UNIQUE in `[0, m * n)`
    5. Constructive existence via `EuclidGcdBezoutCert.extGcd` (`crt_exists_canonical`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import EuclidGcdBezoutCert

namespace RustMath.Cert

/-- Constructive Chinese Remainder combination from Bezout coefficients `u * m + v * n = 1`. -/
def crtSol (m n : Nat) (u v a b : Int) : Int :=
  a * v * (n : Int) + b * u * (m : Int)

/-- 1. Soundness of the constructive CRT formula:
       if `u * m + v * n = 1`, then `crtSol m n u v a b` satisfies both congruences
       `x ≡ a (mod m)` and `x ≡ b (mod n)`. -/
theorem crtSol_sound {m n : Nat} {u v a b : Int}
    (hbez : u * (m : Int) + v * (n : Int) = 1) :
    ((m : Int) ∣ (crtSol m n u v a b - a)) ∧ ((n : Int) ∣ (crtSol m n u v a b - b)) := by
  unfold crtSol
  constructor
  · refine ⟨(b - a) * u, ?_⟩
    have hv : v * (n : Int) = 1 - u * (m : Int) := by omega
    calc
      a * v * (n : Int) + b * u * (m : Int) - a
          = a * (v * (n : Int)) + b * u * (m : Int) - a := by rw [Int.mul_assoc]
      _ = a * (1 - u * (m : Int)) + b * u * (m : Int) - a := by rw [hv]
      _ = (m : Int) * ((b - a) * u) := by
            simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
            have e1 : a * (u * (m : Int)) = (m : Int) * (a * u) := by ac_rfl
            have e2 : b * u * (m : Int) = (m : Int) * (b * u) := by ac_rfl
            rw [e1, e2]
            omega
  · refine ⟨(a - b) * v, ?_⟩
    have hu : u * (m : Int) = 1 - v * (n : Int) := by omega
    calc
      a * v * (n : Int) + b * u * (m : Int) - b
          = a * v * (n : Int) + b * (u * (m : Int)) - b := by rw [Int.mul_assoc b u]
      _ = a * v * (n : Int) + b * (1 - v * (n : Int)) - b := by rw [hu]
      _ = (n : Int) * ((a - b) * v) := by
            simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
            have e1 : a * v * (n : Int) = (n : Int) * (a * v) := by ac_rfl
            have e2 : b * (v * (n : Int)) = (n : Int) * (b * v) := by ac_rfl
            rw [e1, e2]
            omega

/-- 2. Coprime product divisibility over `Int`:
       if `Nat.Coprime m n`, `m ∣ d`, and `n ∣ d`, then `(m * n) ∣ d`. -/
theorem coprime_mul_dvd_int {m n : Nat} {d : Int}
    (hcop : Nat.Coprime m n) (hm : (m : Int) ∣ d) (hn : (n : Int) ∣ d) :
    ((m * n : Nat) : Int) ∣ d := by
  have hm_nat : m ∣ d.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hm
    simpa using h
  have hn_nat : n ∣ d.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hn
    simpa using h
  have hmn_nat : m * n ∣ d.natAbs := hcop.mul_dvd_of_dvd_of_dvd hm_nat hn_nat
  have hmn_int : ((m * n : Nat) : Int).natAbs ∣ d.natAbs := by
    rw [Int.natAbs_natCast]
    exact hmn_nat
  exact Int.natAbs_dvd_natAbs.mp hmn_int

/-- 3. Exact CRT Uniqueness modulo `m * n`:
       if `Nat.Coprime m n` and both `x1, x2` solve `x ≡ a (mod m)` and `x ≡ b (mod n)`,
       then `(m * n) ∣ (x1 - x2)`. -/
theorem crt_unique {m n : Nat} {a b x1 x2 : Int}
    (hcop : Nat.Coprime m n)
    (h1m : (m : Int) ∣ (x1 - a)) (h1n : (n : Int) ∣ (x1 - b))
    (h2m : (m : Int) ∣ (x2 - a)) (h2n : (n : Int) ∣ (x2 - b)) :
    ((m * n : Nat) : Int) ∣ (x1 - x2) := by
  have hm : (m : Int) ∣ (x1 - x2) := by
    have hsub := Int.dvd_sub h1m h2m
    have heq : (x1 - a) - (x2 - a) = x1 - x2 := by omega
    rw [heq] at hsub
    exact hsub
  have hn : (n : Int) ∣ (x1 - x2) := by
    have hsub := Int.dvd_sub h1n h2n
    have heq : (x1 - b) - (x2 - b) = x1 - x2 := by omega
    rw [heq] at hsub
    exact hsub
  exact coprime_mul_dvd_int hcop hm hn

/-- 4. Canonical CRT uniqueness in `[0, m * n)`:
       two solutions in `[0, m * n)` must be literally equal (`x1 = x2`). -/
theorem crt_unique_in_range {m n : Nat} {a b x1 x2 : Int}
    (hcop : Nat.Coprime m n)
    (h1lo : 0 ≤ x1) (h1hi : x1 < ((m * n : Nat) : Int))
    (h2lo : 0 ≤ x2) (h2hi : x2 < ((m * n : Nat) : Int))
    (h1m : (m : Int) ∣ (x1 - a)) (h1n : (n : Int) ∣ (x1 - b))
    (h2m : (m : Int) ∣ (x2 - a)) (h2n : (n : Int) ∣ (x2 - b)) :
    x1 = x2 := by
  have hdvd := crt_unique hcop h1m h1n h2m h2n
  rcases hdvd with ⟨k, hk⟩
  have hMpos : (0 : Int) < ((m * n : Nat) : Int) := by omega
  have hdiff_lt : x1 - x2 < ((m * n : Nat) : Int) := by omega
  have hdiff_gt : -((m * n : Nat) : Int) < x1 - x2 := by omega
  rw [hk] at hdiff_lt hdiff_gt
  have hk0 : k = 0 := by
    by_cases hpos : 1 ≤ k
    · have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ ((m * n : Nat) : Int))
      rw [Int.mul_one] at this
      omega
    · by_cases hneg : k ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ ((m * n : Nat) : Int))
        rw [Int.mul_neg, Int.mul_one] at this
        omega
      · omega
  rw [hk0, Int.mul_zero] at hk
  omega

/-- 5. Constructive CRT Existence in `[0, m * n)` via Extended Euclidean Algorithm:
       for ALL coprime positive moduli `m, n` and arbitrary remainders `a, b : Int`,
       constructs `x0 ∈ [0, m * n)` solving both congruences. -/
theorem crt_exists_canonical {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (a b : Int) :
    ∃ x0 : Int, 0 ≤ x0 ∧ x0 < ((m * n : Nat) : Int) ∧
      ((m : Int) ∣ (x0 - a)) ∧ ((n : Int) ∣ (x0 - b)) := by
  have hgcd : Nat.gcd m n = 1 := hcop
  have ⟨u, v, huv⟩ := bezout_identity m n
  rw [hgcd] at huv
  have hbez : u * (m : Int) + v * (n : Int) = 1 := by
    rw [Int.mul_comm u (m : Int), Int.mul_comm v (n : Int)]
    exact huv
  let x := crtSol m n u v a b
  have ⟨hxm, hxn⟩ := crtSol_sound (a := a) (b := b) hbez
  let M : Int := ((m * n : Nat) : Int)
  have hMpos : 0 < M := by
    change 0 < ((m * n : Nat) : Int)
    exact Int.natCast_pos.mpr (Nat.mul_pos hm hn)
  let x0 := x % M
  refine ⟨x0, Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hMpos, ?_, ?_⟩
  · have hmod : M ∣ (x0 - x) := by
      refine ⟨-(x / M), ?_⟩
      have hdiv := Int.mul_ediv_add_emod x M
      rw [Int.mul_neg]
      omega
    have hmM : (m : Int) ∣ M := by
      refine ⟨(n : Int), ?_⟩
      change ((m * n : Nat) : Int) = (m : Int) * (n : Int)
      exact Int.natCast_mul m n
    have hmx : (m : Int) ∣ (x0 - x) := Int.dvd_trans hmM hmod
    have hadd := Int.dvd_add hmx hxm
    have heq : (x0 - x) + (x - a) = x0 - a := by omega
    rw [heq] at hadd
    exact hadd
  · have hmod : M ∣ (x0 - x) := by
      refine ⟨-(x / M), ?_⟩
      have hdiv := Int.mul_ediv_add_emod x M
      rw [Int.mul_neg]
      omega
    have hnM : (n : Int) ∣ M := by
      refine ⟨(m : Int), ?_⟩
      change ((m * n : Nat) : Int) = (n : Int) * (m : Int)
      rw [Int.natCast_mul, Int.mul_comm]
    have hnx : (n : Int) ∣ (x0 - x) := Int.dvd_trans hnM hmod
    have hadd := Int.dvd_add hnx hxn
    have heq : (x0 - x) + (x - b) = x0 - b := by omega
    rw [heq] at hadd
    exact hadd

end RustMath.Cert
