/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive soundness proofs for the General Leibniz Higher-Order Product Rule:
    Represent any smooth function by its formal derivative jet `f : Nat -> Int`
    where `f k` is the k-th derivative at the expansion point and `shift f k = f (k + 1)`
    is differentiation `D`.
    1. Leibniz jet product `leibnizMul f g n = sum_{k=0}^{n} C(n, k) * f(k) * g(n - k)`
       satisfies the exact product-rule differentiation law for ALL orders `n`:
         D (leibnizMul f g) n = leibnizMul (D f) g n + leibnizMul f (D g) n
    2. General n-th order Leibniz theorem by induction on `n`:
         iterD n (leibnizMul f g) 0 = sum_{k=0}^{n} C(n, k) * f(k) * g(n - k)
    3. Unit & linearity laws of the Leibniz jet product:
         leibnizMul constOneJet g n = g n
         leibnizMul (addJet f1 f2) g n = leibnizMul f1 g n + leibnizMul f2 g n
    4. Exponential jet homomorphism (`d^n/dx^n (e^{ax} * e^{bx}) = (a + b)^n`):
         leibnizMul (expJet a) (expJet b) n = expJet (a + b) n
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import BinomialPascalCert

namespace RustMath.Cert

/-- Formal derivative jet: `f k` represents `f^(k)(x_0)`. -/
abbrev JetZ := Nat → Int

/-- Differentiation operator `D` on derivative jets: `(D f)(k) = f(k + 1)`. -/
def diffJet (f : JetZ) : JetZ := fun k => f (k + 1)

/-- `n`-fold differentiation `D^n` on derivative jets. -/
def iterDiffJet : Nat → JetZ → JetZ
  | 0, f => f
  | n + 1, f => iterDiffJet n (diffJet f)

/-- Pointwise sum of derivative jets. -/
def addJet (f g : JetZ) : JetZ := fun k => f k + g k

/-- Constant-1 derivative jet: `1` at order 0, `0` for all `k >= 1`. -/
def constOneJet : JetZ
  | 0 => 1
  | _ + 1 => 0

/-- Exponential derivative jet for `e^{a x}` at `x = 0`: `k -> a^k`. -/
def expJet (a : Int) : JetZ := fun k => intPow a k

/-- Leibniz product jet: `(f * g)^(n) = sum_{k=0}^{n} C(n, k) * f^(k) * g^(n - k)`. -/
def leibnizMul (f g : JetZ) (n : Nat) : Int :=
  sumInt (fun k => (pascal n k : Int) * f k * g (n - k)) n

private theorem sumInt_congr_le {f g : Nat → Int} {n : Nat}
    (h : ∀ k, k ≤ n → f k = g k) : sumInt f n = sumInt g n := by
  induction n with
  | zero =>
    unfold sumInt
    exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    unfold sumInt
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private theorem sumInt_add_leibniz (f g : Nat → Int) (n : Nat) :
    sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumInt
    rw [ih]
    omega

private theorem sumInt_split_first (f : Nat → Int) (n : Nat) :
    sumInt f (n + 1) = f 0 + sumInt (fun k => f (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumInt
    rw [ih]
    omega

private theorem sumInt_zero_of_all_zero {f : Nat → Int} {n : Nat}
    (h : ∀ k, k ≤ n → f k = 0) : sumInt f n = 0 := by
  induction n with
  | zero =>
    unfold sumInt
    exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    unfold sumInt
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]
    omega

/-- Helper: `iterDiffJet n f k = f (k + n)`. -/
theorem iterDiffJet_eval (n : Nat) (f : JetZ) (k : Nat) :
    iterDiffJet n f k = f (k + n) := by
  induction n generalizing f k with
  | zero =>
    unfold iterDiffJet
    simp
  | succ m ih =>
    unfold iterDiffJet
    rw [ih (diffJet f) k]
    unfold diffJet
    have hidx : k + m + 1 = k + (m + 1) := by omega
    rw [hidx]

/-- 1. Exact product-rule differentiation of the Leibniz jet product for ALL orders `n`:
       `D (leibnizMul f g) n = leibnizMul (D f) g n + leibnizMul f (D g) n`. -/
theorem diff_leibnizMul (f g : JetZ) (n : Nat) :
    diffJet (leibnizMul f g) n = leibnizMul (diffJet f) g n + leibnizMul f (diffJet g) n := by
  unfold diffJet leibnizMul
  rw [sumInt_split_first _ n]
  have hfirst : (pascal (n + 1) 0 : Int) * f 0 * g (n + 1 - 0) =
      (pascal n 0 : Int) * f 0 * g (n + 1) := by
    rw [pascal_zero_right (n + 1), pascal_zero_right n]
    simp
  rw [hfirst]
  have hsplit :
      sumInt (fun k => (pascal (n + 1) (k + 1) : Int) * f (k + 1) * g (n + 1 - (k + 1))) n =
        sumInt (fun k => (pascal n k : Int) * f (k + 1) * g (n - k)) n +
        sumInt (fun k => (pascal n (k + 1) : Int) * f (k + 1) * g (n - k)) n := by
    rw [← sumInt_add_leibniz]
    apply sumInt_congr_le
    intro k _
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
    have hp : (pascal (n + 1) (k + 1) : Int) = (pascal n k : Int) + (pascal n (k + 1) : Int) := by
      change ((pascal n k + pascal n (k + 1) : Nat) : Int) = _
      exact Int.natCast_add _ _
    rw [hp, Int.add_mul, Int.add_mul]
  rw [hsplit]
  have hright :
      sumInt (fun k => (pascal n k : Int) * f k * g (n - k + 1)) n =
        (pascal n 0 : Int) * f 0 * g (n + 1) +
          sumInt (fun k => (pascal n (k + 1) : Int) * f (k + 1) * g (n - k)) n := by
    cases n with
    | zero =>
      unfold sumInt
      have hz : pascal 0 1 = 0 := pascal_gt 0 1 (by omega)
      simp [hz]
    | succ m =>
      rw [sumInt_split_first (fun k => (pascal (m + 1) k : Int) * f k * g (m + 1 - k + 1)) m]
      have h0 : (pascal (m + 1) 0 : Int) * f 0 * g (m + 1 - 0 + 1) =
          (pascal (m + 1) 0 : Int) * f 0 * g (m + 1 + 1) := by rfl
      rw [h0]
      have htail :
          sumInt (fun k => (pascal (m + 1) (k + 1) : Int) * f (k + 1) * g (m + 1 - k)) (m + 1) =
            sumInt (fun k => (pascal (m + 1) (k + 1) : Int) * f (k + 1) * g (m + 1 - (k + 1) + 1)) m := by
        change sumInt (fun k => (pascal (m + 1) (k + 1) : Int) * f (k + 1) * g (m + 1 - k)) m +
          (pascal (m + 1) (m + 2) : Int) * f (m + 2) * g (m + 1 - (m + 1)) = _
        have hlast : pascal (m + 1) (m + 2) = 0 := pascal_gt (m + 1) (m + 2) (by omega)
        have hlast0 : (pascal (m + 1) (m + 2) : Int) * f (m + 2) * g (m + 1 - (m + 1)) = 0 := by
          rw [hlast]; simp
        rw [hlast0, Int.add_zero]
        apply sumInt_congr_le
        intro k hk
        have hidx : m + 1 - k = m + 1 - (k + 1) + 1 := by omega
        rw [hidx]
      rw [htail]
  dsimp only
  rw [hright]
  omega

/-- 2. General `n`-th order Leibniz theorem:
       `D^n (f * g)(0) = sum_{k=0}^{n} C(n, k) * f^(k)(0) * g^(n - k)(0)`. -/
theorem nth_deriv_leibniz (f g : JetZ) (n : Nat) :
    iterDiffJet n (leibnizMul f g) 0 =
      sumInt (fun k => (pascal n k : Int) * f k * g (n - k)) n := by
  rw [iterDiffJet_eval]
  simp [leibnizMul]

/-- 3a. Multiplicative unit: multiplying by constant `1` leaves every derivative unchanged. -/
theorem leibnizMul_constOne_left (g : JetZ) (n : Nat) :
    leibnizMul constOneJet g n = g n := by
  unfold leibnizMul
  cases n with
  | zero =>
    unfold sumInt constOneJet pascal
    simp
  | succ m =>
    rw [sumInt_split_first _ m]
    have hfirst : (pascal (m + 1) 0 : Int) * constOneJet 0 * g (m + 1 - 0) = g (m + 1) := by
      rw [pascal_zero_right]
      unfold constOneJet
      simp
    have hrest :
        sumInt (fun k => (pascal (m + 1) (k + 1) : Int) * constOneJet (k + 1) * g (m + 1 - (k + 1))) m = 0 := by
      apply sumInt_zero_of_all_zero
      intro k _
      unfold constOneJet
      simp
    rw [hfirst, hrest, Int.add_zero]

/-- 3b. Left additivity of the Leibniz product jet. -/
theorem leibnizMul_add_left (f1 f2 g : JetZ) (n : Nat) :
    leibnizMul (addJet f1 f2) g n = leibnizMul f1 g n + leibnizMul f2 g n := by
  unfold leibnizMul addJet
  rw [← sumInt_add_leibniz]
  apply sumInt_congr_le
  intro k _
  rw [Int.mul_add, Int.add_mul]

/-- 4. Exponential homomorphism: `d^n/dx^n (e^{a x} * e^{b x})|_{0} = (a + b)^n`. -/
theorem leibnizMul_exp (a b : Int) (n : Nat) :
    leibnizMul (expJet a) (expJet b) n = expJet (a + b) n := by
  unfold leibnizMul expJet
  exact (binomial_theorem a b n).symm

end RustMath.Cert
