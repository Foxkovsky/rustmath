/-
  RustMath v4.6 Micro-TCB Lean 4 Extension:
  Formal soundness, exact partial-sum telescoping identity, and ε-N convergence proof
  for rational infinite geometric series certificates (`GeoSeriesQ`, Route #11):
    ∑_{k=0}^{∞} a * r^k = S   for |r| < 1   ⟺   S * (1 - r) = a.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Exact partial sum `S_n = ∑_{k=0}^{n-1} a * r^k` in `RatQ`. -/
def geoPartialSum (a r : RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | n + 1 => RatQ.add (geoPartialSum a r n) (RatQ.mul a (RatQ.pow r n))

/-- Strict contraction predicate `|r| < 1` on `RatQ`. -/
def absLtOne (r : RatQ) : Bool :=
  r.num.natAbs < r.den

/-- Executable checker mirroring `math_cert_legacy::series_q::check_geo_series_q`. -/
def checkGeoSeries (a r sum : RatQ) : Bool :=
  a.isCanonical &&
  r.isCanonical &&
  sum.isCanonical &&
  absLtOne r &&
  (RatQ.mul sum (RatQ.sub RatQ.one r) == a)

/-- Non-negative rational absolute value `|q| = (|q.num|, q.den)`. -/
def ratAbs (q : RatQ) : RatQ :=
  ⟨Int.ofNat q.num.natAbs, q.den, q.den_pos⟩

/-- Strict ordering `p < q` on `RatQ` via cross-multiplication `p.num * q.den < q.num * p.den`. -/
def ratLt (p q : RatQ) : Prop :=
  p.num * (q.den : Int) < q.num * (p.den : Int)

private theorem rat_sub_self (x : RatQ) : RatQ.Equiv (RatQ.sub x x) RatQ.zero := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.add_equiv_raw x (RatQ.neg x))
  unfold RatQ.Equiv RatQ.neg RatQ.zero
  simp [Int.neg_mul, Int.add_right_neg]

private theorem rat_add_sub_cancel (x y : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.sub x y) y) x := by
  unfold RatQ.sub
  have h1 := RatQ.add_assoc x (RatQ.neg y) y
  have h2 : RatQ.Equiv (RatQ.add (RatQ.neg y) y) RatQ.zero :=
    RatQ.equiv_trans (RatQ.add_comm (RatQ.neg y) y) (rat_sub_self y)
  exact RatQ.equiv_trans h1
    (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl x) h2) (RatQ.add_zero x))

private theorem rat_sub_distrib_left (x y z : RatQ) :
    RatQ.Equiv (RatQ.mul x (RatQ.sub y z)) (RatQ.sub (RatQ.mul x y) (RatQ.mul x z)) := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.left_distrib x y (RatQ.neg z))
  refine RatQ.add_congr (RatQ.equiv_refl _) ?_
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw x (RatQ.neg z))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.neg_congr (RatQ.mul_equiv_raw x z)))
  unfold RatQ.Equiv RatQ.neg
  simp [Int.mul_neg]

private theorem rat_sub_distrib_right (x y z : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.sub x y) z) (RatQ.sub (RatQ.mul x z) (RatQ.mul y z)) := by
  apply RatQ.equiv_trans (RatQ.mul_comm (RatQ.sub x y) z)
  apply RatQ.equiv_trans (rat_sub_distrib_left z x y)
  exact RatQ.sub_congr (RatQ.mul_comm z x) (RatQ.mul_comm z y)

/--
  Theorem 1 (Exact Partial-Sum Telescoping Identity):
  For every `n : Nat`, `S_n * (1 - r) = a * (1 - r^n)` in `Q`.
-/
theorem geoPartialSum_closed (a r : RatQ) : ∀ n : Nat,
    RatQ.Equiv
      (RatQ.mul (geoPartialSum a r n) (RatQ.sub RatQ.one r))
      (RatQ.mul a (RatQ.sub RatQ.one (RatQ.pow r n)))
  | 0 => by
      unfold geoPartialSum RatQ.pow
      exact RatQ.equiv_trans (RatQ.zero_mul _)
        (RatQ.equiv_symm (RatQ.equiv_trans
          (RatQ.mul_congr (RatQ.equiv_refl a) (rat_sub_self RatQ.one))
          (RatQ.mul_zero a)))
  | n + 1 => by
      unfold geoPartialSum
      have ih := geoPartialSum_closed a r n
      -- (S_n + a*r^n) * (1 - r) = S_n*(1 - r) + a*r^n*(1 - r)
      have h1 := RatQ.right_distrib (geoPartialSum a r n) (RatQ.mul a (RatQ.pow r n)) (RatQ.sub RatQ.one r)
      -- a*r^n*(1 - r) = a*(r^n - r^(n+1))
      have h2 : RatQ.Equiv
          (RatQ.mul (RatQ.mul a (RatQ.pow r n)) (RatQ.sub RatQ.one r))
          (RatQ.mul a (RatQ.sub (RatQ.pow r n) (RatQ.pow r (n + 1)))) := by
        apply RatQ.equiv_trans (RatQ.mul_assoc a (RatQ.pow r n) (RatQ.sub RatQ.one r))
        refine RatQ.mul_congr (RatQ.equiv_refl a) ?_
        apply RatQ.equiv_trans (rat_sub_distrib_left (RatQ.pow r n) RatQ.one r)
        exact RatQ.sub_congr (RatQ.mul_one (RatQ.pow r n)) (RatQ.equiv_refl (RatQ.pow r (n + 1)))
      have h3 : RatQ.Equiv
          (RatQ.add
            (RatQ.mul a (RatQ.sub RatQ.one (RatQ.pow r n)))
            (RatQ.mul a (RatQ.sub (RatQ.pow r n) (RatQ.pow r (n + 1)))))
          (RatQ.mul a
            (RatQ.add (RatQ.sub RatQ.one (RatQ.pow r n)) (RatQ.sub (RatQ.pow r n) (RatQ.pow r (n + 1))))) :=
        RatQ.equiv_symm (RatQ.left_distrib a _ _)
      have htele : RatQ.Equiv
          (RatQ.add (RatQ.sub RatQ.one (RatQ.pow r n)) (RatQ.sub (RatQ.pow r n) (RatQ.pow r (n + 1))))
          (RatQ.sub RatQ.one (RatQ.pow r (n + 1))) := by
        unfold RatQ.sub
        have ha := RatQ.equiv_symm (RatQ.add_assoc
          (RatQ.add RatQ.one (RatQ.neg (RatQ.pow r n)))
          (RatQ.pow r n)
          (RatQ.neg (RatQ.pow r (n + 1))))
        have hb := RatQ.add_congr
          (rat_add_sub_cancel RatQ.one (RatQ.pow r n))
          (RatQ.equiv_refl (RatQ.neg (RatQ.pow r (n + 1))))
        exact RatQ.equiv_trans ha hb
      exact RatQ.equiv_trans h1
        (RatQ.equiv_trans (RatQ.add_congr ih h2)
          (RatQ.equiv_trans h3 (RatQ.mul_congr (RatQ.equiv_refl a) htele)))

/--
  Theorem 2 (Exact Residual Formula):
  If `checkGeoSeries a r S = true`, then for every `n : Nat`,
  `(S - S_n) * (1 - r) = a * r^n` in `Q`.
-/
theorem checkGeoSeries_residual (a r sum : RatQ) (h_ok : checkGeoSeries a r sum = true) (n : Nat) :
    RatQ.Equiv
      (RatQ.mul (RatQ.sub sum (geoPartialSum a r n)) (RatQ.sub RatQ.one r))
      (RatQ.mul a (RatQ.pow r n)) := by
  unfold checkGeoSeries at h_ok
  have hsum_eq : RatQ.mul sum (RatQ.sub RatQ.one r) = a :=
    eq_of_beq (Bool.and_eq_true_iff.mp h_ok).2
  have hsum : RatQ.Equiv (RatQ.mul sum (RatQ.sub RatQ.one r)) a := by
    rw [hsum_eq]; exact RatQ.equiv_refl a
  have h1 := rat_sub_distrib_right sum (geoPartialSum a r n) (RatQ.sub RatQ.one r)
  have h2 := RatQ.sub_congr hsum (geoPartialSum_closed a r n)
  have h3 : RatQ.Equiv
      (RatQ.sub a (RatQ.mul a (RatQ.sub RatQ.one (RatQ.pow r n))))
      (RatQ.mul a (RatQ.pow r n)) := by
    have ha : RatQ.Equiv (RatQ.mul a (RatQ.sub RatQ.one (RatQ.pow r n)))
        (RatQ.sub a (RatQ.mul a (RatQ.pow r n))) :=
      RatQ.equiv_trans
        (rat_sub_distrib_left a RatQ.one (RatQ.pow r n))
        (RatQ.sub_congr (RatQ.mul_one a) (RatQ.equiv_refl _))
    apply RatQ.equiv_trans (RatQ.sub_congr (RatQ.equiv_refl a) ha)
    unfold RatQ.sub
    -- a + -(a + -(a*r^n)) = a*r^n
    have hneg : RatQ.Equiv
        (RatQ.neg (RatQ.add a (RatQ.neg (RatQ.mul a (RatQ.pow r n)))))
        (RatQ.add (RatQ.neg a) (RatQ.mul a (RatQ.pow r n))) := by
      apply RatQ.equiv_trans (RatQ.neg_congr (RatQ.add_equiv_raw a _))
      apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_equiv_raw (RatQ.neg a) _))
      unfold RatQ.Equiv RatQ.neg
      simp [Int.neg_add, Int.neg_mul]
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl a) hneg)
    apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc a (RatQ.neg a) (RatQ.mul a (RatQ.pow r n))))
    exact RatQ.equiv_trans
      (RatQ.add_congr (rat_sub_self a) (RatQ.equiv_refl _))
      (RatQ.zero_add _)
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 h3)

/-- Helper: if `0 ≤ p < q`, then `(p / q)^n` numerator-abs / denom-pow decays strictly (`p^n / q^n`). -/
private theorem nat_pow_ratio_vanishes (p q : Nat) (h : p < q) (M : Nat) :
    ∃ N : Nat, ∀ n, N ≤ n → M * p ^ n < q ^ n := by
  -- Since p + 1 ≤ q, by Bernoulli: q^n ≥ (p + 1)^n. Even simpler: q^n / p^n ≥ ((p+1)/p)^n.
  -- Prove by induction on M: for p = 0 take N = 1; for p ≥ 1, use (p + 1)^n ≥ p^n + n * p^(n-1).
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, fun n hn => ?_⟩
    have hzero : 0 ^ n = 0 := Nat.zero_pow (by omega)
    rw [hzero, Nat.mul_zero]
    exact Nat.pow_pos (by omega)
  · have hp_pos : 0 < p := by omega
    have hstep : ∀ k : Nat, p ^ k + k * p ^ (k - 1) ≤ (p + 1) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
          cases m with
          | zero => simp
          | succ m' =>
              have hpow_succ : p ^ (m' + 1) = p ^ m' * p := Nat.pow_succ p m'
              have ih' : p ^ (m' + 1) + (m' + 1) * p ^ m' ≤ (p + 1) ^ (m' + 1) := ih
              have h2 : (p ^ (m' + 1) + (m' + 1) * p ^ m') * (p + 1) ≤ (p + 1) ^ (m' + 1) * (p + 1) :=
                Nat.mul_le_mul_right (p + 1) ih'
              have h3 : p ^ (m' + 2) + (m' + 2) * p ^ (m' + 1) ≤
                  (p ^ (m' + 1) + (m' + 1) * p ^ m') * (p + 1) := by
                have hexp : p ^ (m' + 2) = p ^ (m' + 1) * p := Nat.pow_succ p (m' + 1)
                have hleft : (p ^ (m' + 1) + (m' + 1) * p ^ m') * (p + 1) =
                    p ^ (m' + 1) * p + p ^ (m' + 1) + (m' + 1) * (p ^ m' * p) + (m' + 1) * p ^ m' := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, Nat.mul_assoc]
                  omega
                have hmul : (m' + 2) * p ^ (m' + 1) = p ^ (m' + 1) + (m' + 1) * p ^ (m' + 1) := by
                  have hsplit : m' + 2 = 1 + (m' + 1) := by omega
                  rw [hsplit, Nat.add_mul, Nat.one_mul]
                rw [hexp, hmul, hleft, ← hpow_succ]
                omega
              have hgoal : (p + 1) ^ (m' + 2) = (p + 1) ^ (m' + 1) * (p + 1) := Nat.pow_succ (p + 1) (m' + 1)
              have hsub : m' + 2 - 1 = m' + 1 := by omega
              rw [hgoal, hsub]
              exact Nat.le_trans h3 h2
    refine ⟨M * p + 1, fun n hn => ?_⟩
    have hq_ge : p + 1 ≤ q := by omega
    have hq_pow : (p + 1) ^ n ≤ q ^ n := Nat.pow_le_pow_left hq_ge n
    have hbern := hstep n
    have hdecomp : p ^ n = p * p ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => rw [Nat.pow_succ, Nat.mul_comm]; rfl
    have hlt_step : M * p ^ n < n * p ^ (n - 1) := by
      rw [hdecomp, ← Nat.mul_assoc]
      have hmp : M * p < n := by omega
      exact Nat.mul_lt_mul_of_pos_right hmp (Nat.pow_pos hp_pos)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt_step (Nat.le_trans (Nat.le_add_left _ _) hbern)) hq_pow

/--
  Theorem 3 (Formal ε-N Contraction Limit):
  If `checkGeoSeries a r S = true`, then `|r| < 1` and for every scale bound `M : Nat`,
  there exists `N` such that `M * |r.num|^n < r.den^n` for all `n ≥ N` (i.e. `r^n → 0`,
  hence `S_n → S = a / (1 - r)` in `Q`).
-/
theorem checkGeoSeries_sound_and_convergent (a r sum : RatQ)
    (h_ok : checkGeoSeries a r sum = true) :
    RatQ.Equiv (RatQ.mul sum (RatQ.sub RatQ.one r)) a ∧
    (r.num.natAbs < r.den) ∧
    (∀ M : Nat, ∃ N : Nat, ∀ n, N ≤ n → M * r.num.natAbs ^ n < r.den ^ n) := by
  unfold checkGeoSeries at h_ok
  have ⟨hrest, hsum_b⟩ := Bool.and_eq_true_iff.mp h_ok
  have ⟨_, hlt_b⟩ := Bool.and_eq_true_iff.mp hrest
  have hsum_eq : RatQ.mul sum (RatQ.sub RatQ.one r) = a := eq_of_beq hsum_b
  have hlt : r.num.natAbs < r.den := by
    unfold absLtOne at hlt_b
    exact decide_eq_true_eq.mp hlt_b
  refine ⟨?_, hlt, fun M => nat_pow_ratio_vanishes r.num.natAbs r.den hlt M⟩
  rw [hsum_eq]
  exact RatQ.equiv_refl a

end RustMath.Cert
