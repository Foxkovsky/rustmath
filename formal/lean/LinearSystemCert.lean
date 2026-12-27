/-
  RustMath v4.3 Micro-TCB Lean 4 Extension:
  Formal soundness AND uniqueness (completeness) proof for rational linear-system
  certificates (`A * x = b` certified by left-inverse `B` with `B * A = I`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in `RatQ`. -/
def sumFin : Nat → (Nat → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | n + 1, f => RatQ.add (sumFin n f) (f n)

theorem sumFin_congr : ∀ (n : Nat) (f g : Nat → RatQ),
    (∀ i, i < n → RatQ.Equiv (f i) (g i)) →
    RatQ.Equiv (sumFin n f) (sumFin n g)
  | 0, _, _, _ => RatQ.equiv_refl RatQ.zero
  | n + 1, f, g, h =>
      RatQ.add_congr
        (sumFin_congr n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

theorem sumFin_zero : ∀ (n : Nat) (f : Nat → RatQ),
    (∀ i, i < n → RatQ.Equiv (f i) RatQ.zero) →
    RatQ.Equiv (sumFin n f) RatQ.zero
  | 0, _, _ => RatQ.equiv_refl RatQ.zero
  | n + 1, f, h =>
      RatQ.equiv_trans
        (RatQ.add_congr (sumFin_zero n f (fun i hi => h i (Nat.lt_succ_of_lt hi)))
          (h n (Nat.lt_succ_self n)))
        (RatQ.add_zero RatQ.zero)

theorem sumFin_add : ∀ (n : Nat) (f g : Nat → RatQ),
    RatQ.Equiv (RatQ.add (sumFin n f) (sumFin n g)) (sumFin n (fun i => RatQ.add (f i) (g i)))
  | 0, _, _ => RatQ.add_zero RatQ.zero
  | n + 1, f, g => by
      change RatQ.Equiv
        (RatQ.add (RatQ.add (sumFin n f) (f n)) (RatQ.add (sumFin n g) (g n)))
        (RatQ.add (sumFin n (fun i => RatQ.add (f i) (g i))) (RatQ.add (f n) (g n)))
      have ih := sumFin_add n f g
      have h1 := RatQ.add_assoc (sumFin n f) (f n) (RatQ.add (sumFin n g) (g n))
      have h2 := RatQ.add_congr (RatQ.equiv_refl (sumFin n f))
        (RatQ.equiv_symm (RatQ.add_assoc (f n) (sumFin n g) (g n)))
      have h3 := RatQ.add_congr (RatQ.equiv_refl (sumFin n f))
        (RatQ.add_congr (RatQ.add_comm (f n) (sumFin n g)) (RatQ.equiv_refl (g n)))
      have h4 := RatQ.add_congr (RatQ.equiv_refl (sumFin n f))
        (RatQ.add_assoc (sumFin n g) (f n) (g n))
      have h5 := RatQ.equiv_symm (RatQ.add_assoc (sumFin n f) (sumFin n g) (RatQ.add (f n) (g n)))
      have h6 := RatQ.add_congr ih (RatQ.equiv_refl (RatQ.add (f n) (g n)))
      exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2
        (RatQ.equiv_trans h3 (RatQ.equiv_trans h4 (RatQ.equiv_trans h5 h6))))

theorem sumFin_mul_left (c : RatQ) : ∀ (n : Nat) (f : Nat → RatQ),
    RatQ.Equiv (RatQ.mul c (sumFin n f)) (sumFin n (fun i => RatQ.mul c (f i)))
  | 0, _ => RatQ.mul_zero c
  | n + 1, f => by
      change RatQ.Equiv
        (RatQ.mul c (RatQ.add (sumFin n f) (f n)))
        (RatQ.add (sumFin n (fun i => RatQ.mul c (f i))) (RatQ.mul c (f n)))
      exact RatQ.equiv_trans
        (RatQ.left_distrib c (sumFin n f) (f n))
        (RatQ.add_congr (sumFin_mul_left c n f) (RatQ.equiv_refl (RatQ.mul c (f n))))

theorem sumFin_mul_right (c : RatQ) : ∀ (n : Nat) (f : Nat → RatQ),
    RatQ.Equiv (RatQ.mul (sumFin n f) c) (sumFin n (fun i => RatQ.mul (f i) c))
  | 0, _ => RatQ.zero_mul c
  | n + 1, f => by
      change RatQ.Equiv
        (RatQ.mul (RatQ.add (sumFin n f) (f n)) c)
        (RatQ.add (sumFin n (fun i => RatQ.mul (f i) c)) (RatQ.mul (f n) c))
      exact RatQ.equiv_trans
        (RatQ.right_distrib (sumFin n f) (f n) c)
        (RatQ.add_congr (sumFin_mul_right c n f) (RatQ.equiv_refl (RatQ.mul (f n) c)))

theorem sumFin_swap : ∀ (m n : Nat) (f : Nat → Nat → RatQ),
    RatQ.Equiv
      (sumFin m (fun i => sumFin n (fun j => f i j)))
      (sumFin n (fun j => sumFin m (fun i => f i j)))
  | 0, n, _ =>
      RatQ.equiv_symm (sumFin_zero n (fun _ => RatQ.zero) (fun _ _ => RatQ.equiv_refl _))
  | m + 1, n, f => by
      change RatQ.Equiv
        (RatQ.add (sumFin m (fun i => sumFin n (fun j => f i j))) (sumFin n (fun j => f m j)))
        (sumFin n (fun j => RatQ.add (sumFin m (fun i => f i j)) (f m j)))
      exact RatQ.equiv_trans
        (RatQ.add_congr (sumFin_swap m n f) (RatQ.equiv_refl _))
        (sumFin_add n (fun j => sumFin m (fun i => f i j)) (fun j => f m j))

def kronecker (i k : Nat) : RatQ :=
  if i == k then RatQ.one else RatQ.zero

theorem sumFin_kronecker (i : Nat) (y : Nat → RatQ) : ∀ (n : Nat),
    i < n → RatQ.Equiv (sumFin n (fun k => RatQ.mul (kronecker i k) (y k))) (y i)
  | 0, hi => by omega
  | n + 1, hi => by
      change RatQ.Equiv
        (RatQ.add (sumFin n (fun k => RatQ.mul (kronecker i k) (y k)))
          (RatQ.mul (kronecker i n) (y n)))
        (y i)
      by_cases h : i = n
      · subst h
        have hzero : RatQ.Equiv (sumFin i (fun k => RatQ.mul (kronecker i k) (y k))) RatQ.zero :=
          sumFin_zero i _ (fun k hk => by
            have hne : (i == k) = false := beq_false_of_ne (by omega)
            simp only [kronecker, hne, Bool.false_eq_true, ↓reduceIte]
            exact RatQ.zero_mul (y k))
        have hself : kronecker i i = RatQ.one := by simp [kronecker]
        rw [hself]
        exact RatQ.equiv_trans
          (RatQ.add_congr hzero (RatQ.one_mul (y i)))
          (RatQ.zero_add (y i))
      · have hlt : i < n := by omega
        have ih := sumFin_kronecker i y n hlt
        have hne : (i == n) = false := beq_false_of_ne h
        have hterm : RatQ.Equiv (RatQ.mul (kronecker i n) (y n)) RatQ.zero := by
          simp only [kronecker, hne, Bool.false_eq_true, ↓reduceIte]
          exact RatQ.zero_mul (y n)
        exact RatQ.equiv_trans (RatQ.add_congr ih hterm) (RatQ.add_zero (y i))

/-- Dense vector and row-major matrix representation matching `Vec<CertRat>` / `Vec<Vec<CertRat>>`. -/
abbrev VecQ := List RatQ
abbrev MatQ := List VecQ

def vecAt (v : VecQ) (i : Nat) : RatQ :=
  v.getD i RatQ.zero

def matAt (m : MatQ) (i j : Nat) : RatQ :=
  vecAt (m.getD i []) j

def matVecEntry (n : Nat) (A : Nat → Nat → RatQ) (v : Nat → RatQ) (i : Nat) : RatQ :=
  sumFin n (fun j => RatQ.mul (A i j) (v j))

def matMulEntry (n : Nat) (B A : Nat → Nat → RatQ) (i k : Nat) : RatQ :=
  sumFin n (fun j => RatQ.mul (B i j) (A j k))

theorem matVec_assoc (n : Nat) (B A : Nat → Nat → RatQ) (y : Nat → RatQ) (i : Nat) :
    RatQ.Equiv
      (matVecEntry n (matMulEntry n B A) y i)
      (matVecEntry n B (matVecEntry n A y) i) := by
  unfold matVecEntry matMulEntry
  have h1 : RatQ.Equiv
      (sumFin n (fun k => RatQ.mul (sumFin n (fun j => RatQ.mul (B i j) (A j k))) (y k)))
      (sumFin n (fun k => sumFin n (fun j => RatQ.mul (RatQ.mul (B i j) (A j k)) (y k)))) :=
    sumFin_congr n _ _ (fun k _ => sumFin_mul_right (y k) n (fun j => RatQ.mul (B i j) (A j k)))
  have h2 := sumFin_swap n n (fun k j => RatQ.mul (RatQ.mul (B i j) (A j k)) (y k))
  have h3 : RatQ.Equiv
      (sumFin n (fun j => sumFin n (fun k => RatQ.mul (RatQ.mul (B i j) (A j k)) (y k))))
      (sumFin n (fun j => sumFin n (fun k => RatQ.mul (B i j) (RatQ.mul (A j k) (y k))))) :=
    sumFin_congr n _ _ (fun j _ => sumFin_congr n _ _ (fun k _ => RatQ.mul_assoc (B i j) (A j k) (y k)))
  have h4 : RatQ.Equiv
      (sumFin n (fun j => sumFin n (fun k => RatQ.mul (B i j) (RatQ.mul (A j k) (y k)))))
      (sumFin n (fun j => RatQ.mul (B i j) (sumFin n (fun k => RatQ.mul (A j k) (y k))))) :=
    sumFin_congr n _ _ (fun j _ => RatQ.equiv_symm (sumFin_mul_left (B i j) n (fun k => RatQ.mul (A j k) (y k))))
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 (RatQ.equiv_trans h3 h4))

def allFin : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n p && p n

theorem allFin_true {n : Nat} {p : Nat → Bool} (h : allFin n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
      unfold allFin at h
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      intro i hi
      by_cases heq : i = k
      · subst heq; exact h2
      · exact ih h1 i (by omega)

/-- Executable checker mirroring `math_cert_legacy::linear_q::check_linear_system_q`. -/
def checkLinearSystem (A : MatQ) (b x : VecQ) (B : MatQ) : Bool :=
  let n := b.length
  (n > 0) &&
  (x.length == n) &&
  (A.length == n) &&
  (B.length == n) &&
  A.all (fun row => row.length == n && row.all RatQ.isCanonical) &&
  B.all (fun row => row.length == n && row.all RatQ.isCanonical) &&
  b.all RatQ.isCanonical &&
  x.all RatQ.isCanonical &&
  allFin n (fun i => matVecEntry n (matAt A) (vecAt x) i == vecAt b i) &&
  allFin n (fun i => allFin n (fun k => matMulEntry n (matAt B) (matAt A) i k == kronecker i k))

/--
  Main Soundness AND Uniqueness (Completeness) Theorem for `LinearSystemQ`:
  If `checkLinearSystem A b x B = true`, then:
  1. `A * x = b` in `Q^n` (soundness), and
  2. For every `y : Nat -> RatQ`, if `A * y = b`, then `y = x` on all coordinates `i < b.length`
     (uniqueness / completeness).
-/
theorem checkLinearSystem_sound_and_unique
    (A B : MatQ) (b x : VecQ)
    (h_ok : checkLinearSystem A b x B = true) :
    (∀ i, i < b.length →
      RatQ.Equiv (matVecEntry b.length (matAt A) (vecAt x) i) (vecAt b i)) ∧
    (∀ y : Nat → RatQ,
      (∀ j, j < b.length → RatQ.Equiv (matVecEntry b.length (matAt A) y j) (vecAt b j)) →
      (∀ i, i < b.length → RatQ.Equiv (y i) (vecAt x i))) := by
  unfold checkLinearSystem at h_ok
  let n := b.length
  have hba_b : allFin n (fun i => allFin n (fun k =>
      matMulEntry n (matAt B) (matAt A) i k == kronecker i k)) = true :=
    (Bool.and_eq_true_iff.mp h_ok).2
  have hrest := (Bool.and_eq_true_iff.mp h_ok).1
  have hax_b : allFin n (fun i => matVecEntry n (matAt A) (vecAt x) i == vecAt b i) = true :=
    (Bool.and_eq_true_iff.mp hrest).2
  have hax : ∀ i, i < n → RatQ.Equiv (matVecEntry n (matAt A) (vecAt x) i) (vecAt b i) := by
    intro i hi
    have heq := eq_of_beq (allFin_true hax_b i hi)
    rw [heq]
    exact RatQ.equiv_refl _
  have hba : ∀ i, i < n → ∀ k, k < n →
      RatQ.Equiv (matMulEntry n (matAt B) (matAt A) i k) (kronecker i k) := by
    intro i hi k hk
    have hrow := allFin_true hba_b i hi
    have heq := eq_of_beq (allFin_true hrow k hk)
    rw [heq]
    exact RatQ.equiv_refl _
  refine ⟨hax, ?_⟩
  intro y hy i hi
  -- y_i == ((B*A)*y)_i == (B*(A*y))_i == (B*b)_i == (B*(A*x))_i == ((B*A)*x)_i == x_i
  have h_id_y : RatQ.Equiv (matVecEntry n (matMulEntry n (matAt B) (matAt A)) y i) (y i) :=
    RatQ.equiv_trans
      (sumFin_congr n _ _ (fun k hk => RatQ.mul_congr (hba i hi k hk) (RatQ.equiv_refl (y k))))
      (sumFin_kronecker i y n hi)
  have h_id_x : RatQ.Equiv (matVecEntry n (matMulEntry n (matAt B) (matAt A)) (vecAt x) i) (vecAt x i) :=
    RatQ.equiv_trans
      (sumFin_congr n _ _ (fun k hk => RatQ.mul_congr (hba i hi k hk) (RatQ.equiv_refl (vecAt x k))))
      (sumFin_kronecker i (vecAt x) n hi)
  have h_assoc_y := matVec_assoc n (matAt B) (matAt A) y i
  have h_assoc_x := matVec_assoc n (matAt B) (matAt A) (vecAt x) i
  have h_by_bb : RatQ.Equiv
      (matVecEntry n (matAt B) (matVecEntry n (matAt A) y) i)
      (matVecEntry n (matAt B) (vecAt b) i) :=
    sumFin_congr n _ _ (fun j hj => RatQ.mul_congr (RatQ.equiv_refl _) (hy j hj))
  have h_bx_bb : RatQ.Equiv
      (matVecEntry n (matAt B) (matVecEntry n (matAt A) (vecAt x)) i)
      (matVecEntry n (matAt B) (vecAt b) i) :=
    sumFin_congr n _ _ (fun j hj => RatQ.mul_congr (RatQ.equiv_refl _) (hax j hj))
  exact RatQ.equiv_trans (RatQ.equiv_symm h_id_y)
    (RatQ.equiv_trans h_assoc_y
      (RatQ.equiv_trans h_by_bb
        (RatQ.equiv_trans (RatQ.equiv_symm h_bx_bb)
          (RatQ.equiv_trans (RatQ.equiv_symm h_assoc_x) h_id_x))))

end RustMath.Cert
