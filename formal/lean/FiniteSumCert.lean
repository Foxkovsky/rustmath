/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for exact finite polynomial sum certificates (`FiniteSumQ`)
  via the Discrete Fundamental Theorem of Calculus (Telescoping Theorem):
    Given a polynomial term `f(k) ∈ Q[k]`, a discrete antiderivative (telescoping primitive)
    `G(k) ∈ Q[k]`, integer lower bound `a : Int`, count `n : Nat`, and claimed sum `S ∈ Q`:
      1. Exact finite-difference identity in `Q[k]`:
           G(k + 1) - G(k) = f(k)   for every k ∈ Q
      2. Exact boundary evaluation:
           G(a + n) - G(a) = S
      3. Machine-checked Discrete FTC (telescoping induction on `n`):
           sum_{j = 0}^{n - 1} f(a + j) = G(a + n) - G(a) = S
    This certifies Faulhaber power sums and arbitrary polynomial finite sums in O(deg)
    independent of the summation range length `n`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Shifts a polynomial `p(k)` to `p(k + 1)` by Horner expansion:
    `p(k + 1) = c_0 + (k + 1) * q(k + 1)`. -/
def polyShiftOne : Poly → Poly
  | [] => []
  | c :: rest =>
      let shiftedRest := polyShiftOne rest
      let mulKPlus1 := polyAdd shiftedRest (RatQ.zero :: shiftedRest)
      polyAdd [c] mulKPlus1

/-- Pointwise evaluation soundness of `polyShiftOne`:
    `polyEval (polyShiftOne p) x = polyEval p (x + 1)` for every `x ∈ Q`. -/
theorem eval_polyShiftOne (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyShiftOne p) x) (polyEval p (RatQ.add x RatQ.one)) := by
  induction p with
  | nil => exact RatQ.equiv_refl _
  | cons c rest ih =>
      simp only [polyShiftOne, polyEval]
      apply RatQ.equiv_trans (polyEval_add [c] _ x)
      have hc : RatQ.Equiv (polyEval [c] x) c := by
        simp only [polyEval]
        exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl c) (RatQ.mul_zero x))
          (RatQ.add_zero c)
      apply RatQ.add_congr hc
      apply RatQ.equiv_trans (polyEval_add (polyShiftOne rest) (RatQ.zero :: polyShiftOne rest) x)
      simp only [polyEval]
      let y := polyEval (polyShiftOne rest) x
      have h1 : RatQ.Equiv (RatQ.add y (RatQ.add RatQ.zero (RatQ.mul x y)))
          (RatQ.add y (RatQ.mul x y)) :=
        RatQ.add_congr (RatQ.equiv_refl y) (RatQ.zero_add (RatQ.mul x y))
      have h2 : RatQ.Equiv (RatQ.add y (RatQ.mul x y))
          (RatQ.add (RatQ.mul x y) (RatQ.mul RatQ.one y)) :=
        RatQ.equiv_trans (RatQ.add_comm y (RatQ.mul x y))
          (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.equiv_symm (RatQ.one_mul y)))
      have h3 : RatQ.Equiv (RatQ.add (RatQ.mul x y) (RatQ.mul RatQ.one y))
          (RatQ.mul (RatQ.add x RatQ.one) y) :=
        RatQ.equiv_symm (RatQ.right_distrib x RatQ.one y)
      apply RatQ.equiv_trans (RatQ.equiv_trans (RatQ.equiv_trans h1 h2) h3)
      exact RatQ.mul_congr (RatQ.equiv_refl _) ih

/-- Congruence of `polyEval` under rational-equivalent evaluation points. -/
theorem polyEval_arg_congr (p : Poly) {x y : RatQ} (hxy : RatQ.Equiv x y) :
    RatQ.Equiv (polyEval p x) (polyEval p y) := by
  induction p with
  | nil => exact RatQ.equiv_refl _
  | cons c rest ih =>
      simp only [polyEval]
      exact RatQ.add_congr (RatQ.equiv_refl c) (RatQ.mul_congr hxy ih)

/-- Exact finite sum `sum_{j = 0}^{n - 1} f(a + j)` evaluated recursively in `Q`. -/
def finitePolySum (f : Poly) (a : Int) : Nat → RatQ
  | 0 => RatQ.zero
  | n + 1 => RatQ.add (finitePolySum f a n) (polyEval f (RatQ.ofInt (a + n)))

private theorem ofInt_add_one (k : Int) :
    RatQ.Equiv (RatQ.add (RatQ.ofInt k) RatQ.one) (RatQ.ofInt (k + 1)) := by
  have hraw := RatQ.add_equiv_raw (RatQ.ofInt k) RatQ.one
  unfold RatQ.Equiv at hraw ⊢
  simp only [RatQ.ofInt, RatQ.one, Int.ofNat_one, Int.mul_one, Nat.mul_one] at hraw ⊢
  exact hraw

private theorem rat_add_neg_zero (a : RatQ) : RatQ.Equiv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  have hraw := RatQ.add_equiv_raw a (RatQ.neg a)
  unfold RatQ.Equiv at hraw ⊢
  simp only [RatQ.zero, RatQ.neg, Int.ofNat_one, Int.mul_one, Int.zero_mul,
             Int.neg_mul, Int.add_right_neg, Int.natCast_mul] at hraw ⊢
  have hd : ((a.den : Int) * (a.den : Int)) ≠ 0 := by
    have := a.den_pos; exact Int.mul_ne_zero (by omega) (by omega)
  cases Int.mul_eq_zero.mp hraw with
  | inl hz => exact hz
  | inr hdz => exact absurd hdz hd

private theorem rat_telescope_step (g0 g1 g2 : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.sub g1 g0) (RatQ.sub g2 g1)) (RatQ.sub g2 g0) := by
  unfold RatQ.sub
  -- `(g1 + (-g0)) + (g2 + (-g1))`
  -- `= (g2 + (-g1)) + (g1 + (-g0))`
  -- `= g2 + ((-g1) + (g1 + (-g0)))`
  -- `= g2 + (((-g1) + g1) + (-g0))`
  -- `= g2 + (0 + (-g0))`
  -- `= g2 + (-g0)`
  have h1 := RatQ.add_comm (RatQ.add g1 (RatQ.neg g0)) (RatQ.add g2 (RatQ.neg g1))
  have h2 := RatQ.add_assoc g2 (RatQ.neg g1) (RatQ.add g1 (RatQ.neg g0))
  have h3 := RatQ.add_congr (RatQ.equiv_refl g2)
    (RatQ.equiv_symm (RatQ.add_assoc (RatQ.neg g1) g1 (RatQ.neg g0)))
  have h4 := RatQ.add_congr (RatQ.equiv_refl g2)
    (RatQ.add_congr (RatQ.equiv_trans (RatQ.add_comm (RatQ.neg g1) g1) (rat_add_neg_zero g1))
      (RatQ.equiv_refl (RatQ.neg g0)))
  have h5 := RatQ.add_congr (RatQ.equiv_refl g2) (RatQ.zero_add (RatQ.neg g0))
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 (RatQ.equiv_trans h3 (RatQ.equiv_trans h4 h5)))

/-- Discrete Fundamental Theorem of Calculus (Telescoping Theorem):
    If `G(k + 1) - G(k) = f(k)` for every integer `k`, then
    `sum_{j = 0}^{n - 1} f(a + j) = G(a + n) - G(a)` for every `a : Int` and `n : Nat`. -/
theorem discrete_ftc (f g : Poly) (a : Int)
    (hstep : ∀ k : Int,
      RatQ.Equiv (RatQ.sub (polyEval g (RatQ.ofInt (k + 1))) (polyEval g (RatQ.ofInt k)))
        (polyEval f (RatQ.ofInt k))) :
    ∀ n : Nat,
      RatQ.Equiv (finitePolySum f a n)
        (RatQ.sub (polyEval g (RatQ.ofInt (a + n))) (polyEval g (RatQ.ofInt a)))
  | 0 => by
      simp only [finitePolySum, Int.ofNat_zero, Int.add_zero]
      exact RatQ.equiv_symm (rat_add_neg_zero _)
  | n + 1 => by
      simp only [finitePolySum]
      have ih := discrete_ftc f g a hstep n
      have hterm := RatQ.equiv_symm (hstep (a + n))
      have hcast : a + ((n + 1 : Nat) : Int) = a + (n : Int) + 1 := by omega
      rw [hcast]
      have hsum := RatQ.add_congr ih hterm
      exact RatQ.equiv_trans hsum (rat_telescope_step _ _ _)

/-- Checks a finite polynomial sum `sum_{k=a}^{a+n-1} f(k) = total` using telescoping witness `g`. -/
def checkFiniteSum (f g : Poly) (a : Int) (n : Nat) (total : RatQ) : Bool :=
  witnessCanonical f && witnessCanonical g && total.isCanonical &&
  (polyTrim (polyAdd (polyShiftOne g) (polyScale (RatQ.ofInt (-1)) g)) == f) &&
  (RatQ.sub (RatQ.sub (polyEval g (RatQ.ofInt (a + n))) (polyEval g (RatQ.ofInt a))) total).isZero

private theorem rat_sub_zero_equiv_sum {x y : RatQ} (h : (RatQ.sub x y).isZero = true) :
    RatQ.Equiv x y := by
  have hraw := RatQ.add_equiv_raw x (RatQ.neg y)
  unfold RatQ.sub RatQ.isZero at h
  have hnum : (RatQ.add x (RatQ.neg y)).num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv at hraw ⊢
  rw [hnum] at hraw
  unfold RatQ.neg at hraw
  simp only [Int.zero_mul, Int.neg_mul] at hraw
  have hd_pos : ((RatQ.add x (RatQ.neg y)).den : Int) ≠ 0 := by
    have := (RatQ.add x (RatQ.neg y)).den_pos; omega
  have hsum : x.num * (y.den : Int) + -(y.num * (x.den : Int)) = 0 := by
    cases Int.mul_eq_zero.mp hraw.symm with
    | inl hz => exact hz
    | inr hdn => exact absurd hdn hd_pos
  omega

private theorem scale_neg_one_equiv_neg (q : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.ofInt (-1)) q) (RatQ.neg q) := by
  have hraw := RatQ.mul_equiv_raw (RatQ.ofInt (-1)) q
  unfold RatQ.Equiv at hraw ⊢
  simp only [RatQ.ofInt, RatQ.neg, Nat.one_mul, Int.neg_mul, Int.one_mul] at hraw ⊢
  exact hraw

/-- Soundness of `checkFiniteSum`: any accepted certificate proves
    `sum_{j = 0}^{n - 1} f(a + j) = total` in `Q` for arbitrary `n : Nat`. -/
theorem checkFiniteSum_sound (f g : Poly) (a : Int) (n : Nat) (total : RatQ)
    (h : checkFiniteSum f g a n total = true) :
    RatQ.Equiv (finitePolySum f a n) total := by
  unfold checkFiniteSum at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨_, _⟩, _⟩, hdiff⟩, htot⟩
  have hstep : ∀ k : Int,
      RatQ.Equiv (RatQ.sub (polyEval g (RatQ.ofInt (k + 1))) (polyEval g (RatQ.ofInt k)))
        (polyEval f (RatQ.ofInt k)) := by
    intro k
    rw [← hdiff]
    have hshift := eval_polyShiftOne g (RatQ.ofInt k)
    have harg := polyEval_arg_congr g (ofInt_add_one k)
    have hg1 : RatQ.Equiv (polyEval g (RatQ.ofInt (k + 1))) (polyEval (polyShiftOne g) (RatQ.ofInt k)) :=
      RatQ.equiv_trans (RatQ.equiv_symm harg) (RatQ.equiv_symm hshift)
    have hg0 : RatQ.Equiv (RatQ.neg (polyEval g (RatQ.ofInt k)))
        (polyEval (polyScale (RatQ.ofInt (-1)) g) (RatQ.ofInt k)) :=
      RatQ.equiv_trans (RatQ.equiv_symm (scale_neg_one_equiv_neg _))
        (RatQ.equiv_symm (polyEval_scale (RatQ.ofInt (-1)) g (RatQ.ofInt k)))
    have hadd := RatQ.add_congr hg1 hg0
    exact RatQ.equiv_trans (RatQ.equiv_trans hadd (RatQ.equiv_symm (polyEval_add _ _ _)))
      (RatQ.equiv_symm (polyEval_trim _ _))
  exact RatQ.equiv_trans (discrete_ftc f g a hstep n) (rat_sub_zero_equiv_sum htot)

end RustMath.Cert

#print axioms RustMath.Cert.eval_polyShiftOne
#print axioms RustMath.Cert.discrete_ftc
#print axioms RustMath.Cert.checkFiniteSum_sound
