/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Formal soundness proofs for imaginary-unit periodicity, 4th roots of unity,
  conjugate ring homomorphism, and the Complex Conjugate Root Theorem over Q(i):
    1. Imaginary unit `i = (0, 1)` satisfies `i^4 ~ 1` and `i^n ~ i^(n % 4)`.
    2. Every `i^k` is a 4th root of unity: `(i^k)^4 ~ 1`.
    3. Complex conjugation is an involutive ring automorphism of `Q(i)`:
         conj(conj(z)) = z
         conj(z + w) ~ conj(z) + conj(w)
         conj(z * w) ~ conj(z) * conj(w)
    4. Complex Conjugate Root Theorem for real (rational) polynomials:
         evalPolyC p (conj z) ~ conj(evalPolyC p z)
         evalPolyC p z ~ 0 -> evalPolyC p (conj z) ~ 0
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import ComplexArithCert

namespace RustMath.Cert

/-- Imaginary unit `i = 0 + 1*i` in `Q(i)`. -/
def imagI : ComplexQ := ⟨RatQ.zero, RatQ.one⟩

/-- Embed a rational `c : RatQ` into `Q(i)` as `c + 0*i`. -/
def ofRatC (c : RatQ) : ComplexQ := ⟨c, RatQ.zero⟩

/-- Evaluate a real-coefficient polynomial `p` (ascending degree) at `z : ComplexQ` via Horner. -/
def evalPolyC : List RatQ → ComplexQ → ComplexQ
  | [], _ => ComplexQ.zero
  | c :: rest, z => ComplexQ.add (ofRatC c) (ComplexQ.mul z (evalPolyC rest z))

private theorem rat_neg_add_c (x y : RatQ) :
    RatQ.Equiv (RatQ.neg (RatQ.add x y)) (RatQ.add (RatQ.neg x) (RatQ.neg y)) := by
  apply RatQ.equiv_trans (RatQ.neg_congr (RatQ.add_equiv_raw x y))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_equiv_raw (RatQ.neg x) (RatQ.neg y)))
  unfold RatQ.Equiv RatQ.neg; simp [Int.neg_add, Int.neg_mul]

private theorem rat_neg_neg_c (x : RatQ) : RatQ.Equiv (RatQ.neg (RatQ.neg x)) x := by
  unfold RatQ.Equiv RatQ.neg; simp

private theorem rat_mul_neg_right_c (x y : RatQ) :
    RatQ.Equiv (RatQ.mul x (RatQ.neg y)) (RatQ.neg (RatQ.mul x y)) := by
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw x (RatQ.neg y))
  apply RatQ.equiv_trans _ (RatQ.neg_congr (RatQ.equiv_symm (RatQ.mul_equiv_raw x y)))
  unfold RatQ.Equiv RatQ.neg; simp [Int.mul_neg, Int.neg_mul]

private theorem rat_mul_neg_left_c (x y : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.neg x) y) (RatQ.neg (RatQ.mul x y)) := by
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw (RatQ.neg x) y)
  apply RatQ.equiv_trans _ (RatQ.neg_congr (RatQ.equiv_symm (RatQ.mul_equiv_raw x y)))
  unfold RatQ.Equiv RatQ.neg; simp [Int.neg_mul]

private theorem rat_mul_neg_neg_c (x y : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.neg x) (RatQ.neg y)) (RatQ.mul x y) := by
  apply RatQ.equiv_trans (rat_mul_neg_left_c x (RatQ.neg y))
  apply RatQ.equiv_trans (RatQ.neg_congr (rat_mul_neg_right_c x y))
  exact rat_neg_neg_c (RatQ.mul x y)

private theorem complex_mul_congr {a b c d : ComplexQ}
    (h1 : ComplexQ.Equiv a b) (h2 : ComplexQ.Equiv c d) :
    ComplexQ.Equiv (ComplexQ.mul a c) (ComplexQ.mul b d) := by
  unfold ComplexQ.Equiv at h1 h2 ⊢
  unfold ComplexQ.mul
  dsimp only
  constructor
  · exact RatQ.add_congr (RatQ.mul_congr h1.1 h2.1) (RatQ.neg_congr (RatQ.mul_congr h1.2 h2.2))
  · exact RatQ.add_congr (RatQ.mul_congr h1.1 h2.2) (RatQ.mul_congr h1.2 h2.1)

private theorem complex_add_congr {a b c d : ComplexQ}
    (h1 : ComplexQ.Equiv a b) (h2 : ComplexQ.Equiv c d) :
    ComplexQ.Equiv (ComplexQ.add a c) (ComplexQ.add b d) :=
  ⟨RatQ.add_congr h1.1 h2.1, RatQ.add_congr h1.2 h2.2⟩

private theorem complex_conj_congr {a b : ComplexQ} (h : ComplexQ.Equiv a b) :
    ComplexQ.Equiv (ComplexQ.conj a) (ComplexQ.conj b) :=
  ⟨h.1, RatQ.neg_congr h.2⟩

/-- 1a. `i^4 = 1` in `Q(i)`. -/
theorem imagI_pow_four : ComplexQ.Equiv (ComplexQ.pow imagI 4) ComplexQ.one := by
  unfold ComplexQ.Equiv RatQ.Equiv
  decide

private theorem pow_add_four (n : Nat) :
    ComplexQ.Equiv (ComplexQ.pow imagI (n + 4)) (ComplexQ.pow imagI n) := by
  induction n with
  | zero => exact imagI_pow_four
  | succ k ih =>
    show ComplexQ.Equiv (ComplexQ.mul (ComplexQ.pow imagI (k + 4)) imagI)
      (ComplexQ.mul (ComplexQ.pow imagI k) imagI)
    exact complex_mul_congr ih (ComplexQ.equiv_refl imagI)

/-- 1b. Periodicity modulo 4: `i^n ~ i^(n % 4)` for every natural `n`. -/
theorem imagI_pow_mod_four (n : Nat) :
    ComplexQ.Equiv (ComplexQ.pow imagI n) (ComplexQ.pow imagI (n % 4)) := by
  by_cases hlt : n < 4
  · rw [Nat.mod_eq_of_lt hlt]
    exact ComplexQ.equiv_refl _
  · have hge : n ≥ 4 := by omega
    have heq : n = (n - 4) + 4 := by omega
    have hmod : n % 4 = (n - 4) % 4 := by omega
    rw [hmod]
    have hpow : ComplexQ.Equiv (ComplexQ.pow imagI n) (ComplexQ.pow imagI (n - 4)) := by
      have h1 : ComplexQ.pow imagI n = ComplexQ.pow imagI ((n - 4) + 4) := congrArg (ComplexQ.pow imagI) heq
      rw [h1]
      exact pow_add_four (n - 4)
    exact ComplexQ.equiv_trans hpow (imagI_pow_mod_four (n - 4))
termination_by n

/-- 2. Every power `i^k` is a 4th root of unity: `(i^k)^4 ~ 1`. -/
theorem imagI_pow_is_fourth_root_of_unity (k : Nat) :
    ComplexQ.Equiv (ComplexQ.pow (ComplexQ.pow imagI k) 4) ComplexQ.one := by
  have hmod := imagI_pow_mod_four k
  have hpow4 : ∀ a b : ComplexQ, ComplexQ.Equiv a b →
      ComplexQ.Equiv (ComplexQ.pow a 4) (ComplexQ.pow b 4) := by
    intro a b hab
    have h1 := complex_mul_congr (ComplexQ.equiv_refl ComplexQ.one) hab
    have h2 := complex_mul_congr h1 hab
    have h3 := complex_mul_congr h2 hab
    exact complex_mul_congr h3 hab
  apply ComplexQ.equiv_trans (hpow4 _ _ hmod)
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  match h : k % 4 with
  | 0 => unfold ComplexQ.Equiv RatQ.Equiv; decide
  | 1 => unfold ComplexQ.Equiv RatQ.Equiv; decide
  | 2 => unfold ComplexQ.Equiv RatQ.Equiv; decide
  | 3 => unfold ComplexQ.Equiv RatQ.Equiv; decide
  | m + 4 => omega

/-- 3a. Conjugation is an involution: `conj(conj(z)) ~ z`. -/
theorem conj_involutive (z : ComplexQ) :
    ComplexQ.Equiv (ComplexQ.conj (ComplexQ.conj z)) z := by
  unfold ComplexQ.Equiv ComplexQ.conj
  dsimp only
  exact ⟨RatQ.equiv_refl z.re, rat_neg_neg_c z.im⟩

/-- 3b. Conjugation preserves addition: `conj(z + w) ~ conj(z) + conj(w)`. -/
theorem conj_add (z w : ComplexQ) :
    ComplexQ.Equiv (ComplexQ.conj (ComplexQ.add z w))
      (ComplexQ.add (ComplexQ.conj z) (ComplexQ.conj w)) := by
  unfold ComplexQ.Equiv ComplexQ.conj ComplexQ.add
  dsimp only
  exact ⟨RatQ.equiv_refl _, rat_neg_add_c z.im w.im⟩

/-- 3c. Conjugation preserves multiplication: `conj(z * w) ~ conj(z) * conj(w)`. -/
theorem conj_mul (z w : ComplexQ) :
    ComplexQ.Equiv (ComplexQ.conj (ComplexQ.mul z w))
      (ComplexQ.mul (ComplexQ.conj z) (ComplexQ.conj w)) := by
  unfold ComplexQ.Equiv ComplexQ.conj ComplexQ.mul RatQ.sub
  dsimp only
  constructor
  · exact RatQ.add_congr (RatQ.equiv_refl _)
      (RatQ.neg_congr (RatQ.equiv_symm (rat_mul_neg_neg_c z.im w.im)))
  · apply RatQ.equiv_trans (rat_neg_add_c _ _)
    exact RatQ.add_congr
      (RatQ.equiv_symm (rat_mul_neg_right_c z.re w.im))
      (RatQ.equiv_symm (rat_mul_neg_left_c z.im w.re))

/-- 3d. Rational scalars are fixed by conjugation: `conj(ofRatC c) ~ ofRatC c`. -/
theorem conj_ofRatC (c : RatQ) :
    ComplexQ.Equiv (ComplexQ.conj (ofRatC c)) (ofRatC c) := by
  unfold ComplexQ.Equiv ComplexQ.conj ofRatC RatQ.zero RatQ.neg RatQ.Equiv
  dsimp only
  exact ⟨rfl, rfl⟩

/-- 4a. Real-polynomial evaluation commutes with complex conjugation. -/
theorem evalPolyC_conj (p : List RatQ) (z : ComplexQ) :
    ComplexQ.Equiv (evalPolyC p (ComplexQ.conj z)) (ComplexQ.conj (evalPolyC p z)) := by
  induction p with
  | nil =>
    unfold evalPolyC ComplexQ.conj ComplexQ.zero ComplexQ.Equiv RatQ.zero RatQ.neg RatQ.Equiv
    dsimp only
    exact ⟨rfl, rfl⟩
  | cons c rest ih =>
    unfold evalPolyC
    have hmul : ComplexQ.Equiv
        (ComplexQ.mul (ComplexQ.conj z) (evalPolyC rest (ComplexQ.conj z)))
        (ComplexQ.conj (ComplexQ.mul z (evalPolyC rest z))) := by
      apply ComplexQ.equiv_trans (complex_mul_congr (ComplexQ.equiv_refl _) ih)
      exact ComplexQ.equiv_symm (conj_mul z (evalPolyC rest z))
    have hadd := complex_add_congr (ComplexQ.equiv_symm (conj_ofRatC c)) hmul
    exact ComplexQ.equiv_trans hadd (ComplexQ.equiv_symm (conj_add (ofRatC c) _))

/-- 4b. Complex Conjugate Root Theorem: if `p(z) ~ 0` for real polynomial `p`, then `p(conj z) ~ 0`. -/
theorem real_poly_conj_root (p : List RatQ) (z : ComplexQ)
    (hroot : ComplexQ.Equiv (evalPolyC p z) ComplexQ.zero) :
    ComplexQ.Equiv (evalPolyC p (ComplexQ.conj z)) ComplexQ.zero := by
  apply ComplexQ.equiv_trans (evalPolyC_conj p z)
  apply ComplexQ.equiv_trans (complex_conj_congr hroot)
  unfold ComplexQ.conj ComplexQ.zero ComplexQ.Equiv RatQ.zero RatQ.neg RatQ.Equiv
  dsimp only
  exact ⟨rfl, rfl⟩

end RustMath.Cert
