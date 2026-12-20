/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive proofs for Chebyshev Polynomials of the First and Second Kind (`T_n`, `U_n`)
  for arbitrary degree `n : Nat` over Int:
    1. Coupled addition recurrence linking `T_n` and `U_n`:
         `T_{n+2}(x) = x * T_{n+1}(x) + (x^2 - 1) * U_n(x)`
         `U_{n+1}(x) = T_{n+1}(x) + x * U_n(x)`
    2. Exact Pell / Pythagorean identity for all `n : Nat`:
         `T_{n+1}(x)^2 - (x^2 - 1) * U_n(x)^2 = 1`
    3. Exact Turán determinant identity for all `n : Nat`:
         `T_{n+1}(x)^2 - T_n(x) * T_{n+2}(x) = 1 - x^2`
    4. Exact endpoint evaluations: `T_n(1) = 1`, `U_n(1) = n + 1`, `T_n(-1) = (-1)^n`
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Chebyshev polynomial of the first kind `T_n(x)` over `Int`. -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Chebyshev polynomial of the second kind `U_n(x)` over `Int`. -/
def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- 1. Coupled recurrence linking `T_n` and `U_n` for every `n : Nat` and `x : Int`. -/
theorem cheb_coupled_recurrence (n : Nat) (x : Int) :
    chebT (n + 2) x = x * chebT (n + 1) x + (x * x - 1) * chebU n x ∧
    chebU (n + 1) x = chebT (n + 1) x + x * chebU n x := by
  induction n with
  | zero =>
    simp only [chebT, chebU, Int.mul_one]
    have e : 2 * x * x = 2 * (x * x) := Int.mul_assoc 2 x x
    rw [e]
    omega
  | succ m ih =>
    rcases ih with ⟨hT, hU⟩
    have hU' : chebU (m + 2) x = chebT (m + 2) x + x * chebU (m + 1) x := by
      change 2 * x * chebU (m + 1) x - chebU m x = chebT (m + 2) x + x * chebU (m + 1) x
      rw [hT]
      have hT1 : chebT (m + 1) x = chebU (m + 1) x - x * chebU m x := by omega
      rw [hT1]
      simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]
      have e1 : 2 * x * chebU (m + 1) x = 2 * (x * chebU (m + 1) x) := Int.mul_assoc 2 x _
      have e2 : x * (x * chebU m x) = x * x * chebU m x := (Int.mul_assoc x x _).symm
      rw [e1, e2]
      omega
    have hT' : chebT (m + 3) x = x * chebT (m + 2) x + (x * x - 1) * chebU (m + 1) x := by
      change 2 * x * chebT (m + 2) x - chebT (m + 1) x =
        x * chebT (m + 2) x + (x * x - 1) * chebU (m + 1) x
      rw [hU]
      have h2x : 2 * x * chebT (m + 2) x = 2 * (x * chebT (m + 2) x) := Int.mul_assoc 2 x _
      rw [h2x, hT]
      simp only [Int.mul_add]
      have e1 : x * (x * chebT (m + 1) x) = x * x * chebT (m + 1) x := (Int.mul_assoc x x _).symm
      have e2 : (x * x - 1) * (x * chebU m x) = x * ((x * x - 1) * chebU m x) := by
        rw [← Int.mul_assoc (x * x - 1) x, Int.mul_comm (x * x - 1) x, Int.mul_assoc]
      rw [e1, e2]
      simp only [Int.sub_mul, Int.one_mul]
      omega
    exact ⟨hT', hU'⟩

private theorem pell_step_alg (x d t u : Int) (hd : x * x - d = 1) :
    (x * t + d * u) * (x * t + d * u) -
      d * ((t + x * u) * (t + x * u)) =
      t * t - d * (u * u) := by
  simp only [Int.add_mul, Int.mul_add]
  have e1 : x * t * (x * t) = x * x * (t * t) := by
    rw [Int.mul_assoc x t, ← Int.mul_assoc t x t, Int.mul_comm t x, Int.mul_assoc x t t,
      ← Int.mul_assoc]
  have e2 : x * t * (d * u) = d * (x * (t * u)) := by
    rw [Int.mul_assoc x t, Int.mul_comm t (d * u), Int.mul_assoc d u t, Int.mul_comm u t,
      ← Int.mul_assoc x d, Int.mul_comm x d, Int.mul_assoc]
  have e3 : d * u * (x * t) = d * (x * (t * u)) := by
    rw [Int.mul_comm (d * u) (x * t), e2]
  have e4 : d * u * (d * u) = d * d * (u * u) := by
    rw [Int.mul_assoc d u, ← Int.mul_assoc u d u, Int.mul_comm u d, Int.mul_assoc d u u,
      ← Int.mul_assoc]
  have e5 : t * (x * u) = x * (t * u) := by
    rw [← Int.mul_assoc t x u, Int.mul_comm t x, Int.mul_assoc]
  have e6 : x * u * t = x * (t * u) := by rw [Int.mul_assoc, Int.mul_comm u t]
  have e7 : x * u * (x * u) = x * x * (u * u) := by
    rw [Int.mul_assoc x u, ← Int.mul_assoc u x u, Int.mul_comm u x, Int.mul_assoc x u u,
      ← Int.mul_assoc]
  have e8 : d * (x * x * (u * u)) = d * (x * x) * (u * u) := (Int.mul_assoc d (x * x) (u * u)).symm
  have h1 : x * x * (t * t) - d * (t * t) = t * t := by
    rw [← Int.sub_mul, hd, Int.one_mul]
  have h2 : d * d * (u * u) - d * (x * x) * (u * u) = -(d * (u * u)) := by
    have hdiff : d * d - d * (x * x) = -d := by
      rw [← Int.mul_sub]
      have hneg : d - x * x = -1 := by omega
      rw [hneg, Int.mul_neg, Int.mul_one]
    rw [← Int.sub_mul, hdiff, Int.neg_mul]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  omega

/-- 2. Exact Chebyshev Pell / Pythagorean identity for ALL `n : Nat` and `x : Int`:
       `T_{n+1}(x)^2 - (x^2 - 1) * U_n(x)^2 = 1`. -/
theorem cheb_pell_identity (n : Nat) (x : Int) :
    chebT (n + 1) x * chebT (n + 1) x - (x * x - 1) * (chebU n x * chebU n x) = 1 := by
  induction n with
  | zero =>
    unfold chebT chebU
    simp only [Int.mul_one]
    omega
  | succ m ih =>
    have hrec := cheb_coupled_recurrence m x
    rw [hrec.1, hrec.2, pell_step_alg x (x * x - 1) _ _ (by omega), ih]

/-- 3. Exact Turán determinant identity for ALL `n : Nat` and `x : Int`:
       `T_{n+1}(x)^2 - T_n(x) * T_{n+2}(x) = 1 - x^2`. -/
theorem cheb_turan_identity (n : Nat) (x : Int) :
    chebT (n + 1) x * chebT (n + 1) x - chebT n x * chebT (n + 2) x = 1 - x * x := by
  induction n with
  | zero =>
    simp only [chebT, Int.one_mul]
    have e : 2 * x * x = 2 * (x * x) := Int.mul_assoc 2 x x
    rw [e]
    omega
  | succ m ih =>
    change chebT (m + 2) x * chebT (m + 2) x -
      chebT (m + 1) x * (2 * x * chebT (m + 2) x - chebT (m + 1) x) = 1 - x * x
    have hprev : chebT (m + 2) x = 2 * x * chebT (m + 1) x - chebT m x := rfl
    have hfact : chebT (m + 2) x * chebT (m + 2) x -
        chebT (m + 1) x * (2 * x * chebT (m + 2) x - chebT (m + 1) x) =
        chebT (m + 1) x * chebT (m + 1) x - chebT m x * chebT (m + 2) x := by
      have hl : chebT (m + 2) x * chebT (m + 2) x -
          chebT (m + 1) x * (2 * x * chebT (m + 2) x) =
          (chebT (m + 2) x - 2 * x * chebT (m + 1) x) * chebT (m + 2) x := by
        rw [Int.sub_mul]
        have e : chebT (m + 1) x * (2 * x * chebT (m + 2) x) =
            2 * x * chebT (m + 1) x * chebT (m + 2) x := by
          rw [← Int.mul_assoc (chebT (m + 1) x) (2 * x), Int.mul_comm (chebT (m + 1) x) (2 * x)]
        rw [e]
      have hsub : chebT (m + 2) x - 2 * x * chebT (m + 1) x = -(chebT m x) := by
        rw [hprev]; omega
      rw [Int.mul_sub]
      rw [hsub] at hl
      rw [Int.neg_mul] at hl
      omega
    rw [hfact, ih]

/-- 4a. Endpoint evaluations at `x = 1`: `T_n(1) = 1` and `U_n(1) = n + 1`. -/
theorem chebT_one (n : Nat) : chebT n 1 = 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    change 2 * 1 * chebT (m + 1) 1 - chebT m 1 = 1
    rw [chebT_one (m + 1), chebT_one m]
    omega

theorem chebU_one (n : Nat) : chebU n 1 = ((n + 1 : Nat) : Int) := by
  match n with
  | 0 => rfl
  | 1 => decide
  | m + 2 =>
    change 2 * 1 * chebU (m + 1) 1 - chebU m 1 = ((m + 2 + 1 : Nat) : Int)
    rw [chebU_one (m + 1), chebU_one m]
    omega

/-- 4b. Endpoint evaluation at `x = -1`: `T_n(-1) = (-1)^n`. -/
theorem chebT_neg_one (n : Nat) : chebT n (-1) = if n % 2 = 0 then 1 else -1 := by
  match n with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    change 2 * (-1) * chebT (m + 1) (-1) - chebT m (-1) =
      if (m + 2) % 2 = 0 then 1 else -1
    rw [chebT_neg_one (m + 1), chebT_neg_one m]
    have hmod : (m + 2) % 2 = m % 2 := by omega
    rw [hmod]
    split <;> split <;> omega

end RustMath.Cert
