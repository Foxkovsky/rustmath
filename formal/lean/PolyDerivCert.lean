/-
  RustMath v4.4 Micro-TCB Lean 4 Extension:
  Formal soundness proof for univariate polynomial differentiation and higher-order
  derivative certificates (`PolyDerivQ`) over `Q`, proving linearity, the Leibniz
  product rule, the power/chain rule, and arbitrary-order `d^n/dx^n` soundness.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Multiplies coefficient at index `k + i` by `k + i`. -/
def polyDerivAux (k : Nat) : Poly → Poly
  | [] => []
  | c :: cs => RatQ.mul (RatQ.ofInt k) c :: polyDerivAux (k + 1) cs

/-- Formal univariate polynomial derivative `d/dx` on canonical coefficient vectors. -/
def polyDeriv : Poly → Poly
  | [] => []
  | _ :: cs => polyTrim (polyDerivAux 1 cs)

/-- Iterated `n`-th formal derivative `d^n/dx^n` on coefficient vectors. -/
def polyDerivN : Nat → Poly → Poly
  | 0, p => polyTrim p
  | n + 1, p => polyDerivN n (polyDeriv p)

/-- Symbolic differentiation on `PolyExpr` using sum, difference, Leibniz product,
    and power/chain rules. -/
def exprDeriv : PolyExpr → PolyExpr
  | .const _ => .const RatQ.zero
  | .var => .const RatQ.one
  | .add l r => .add (exprDeriv l) (exprDeriv r)
  | .sub l r => .sub (exprDeriv l) (exprDeriv r)
  | .mul l r => .add (.mul (exprDeriv l) r) (.mul l (exprDeriv r))
  | .pow _ 0 => .const RatQ.zero
  | .pow b (n + 1) =>
      .mul (.mul (.const (RatQ.ofInt (n + 1))) (.pow b n)) (exprDeriv b)

/-- Iterated `n`-th symbolic derivative on `PolyExpr`. -/
def exprDerivN : Nat → PolyExpr → PolyExpr
  | 0, e => e
  | n + 1, e => exprDerivN n (exprDeriv e)

private theorem rat_ofInt_succ (k : Nat) :
    RatQ.Equiv (RatQ.ofInt ((k + 1 : Nat) : Int))
      (RatQ.add (RatQ.ofInt (k : Int)) RatQ.one) := by
  have hraw := RatQ.add_equiv_raw (RatQ.ofInt (k : Int)) RatQ.one
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hraw)
  unfold RatQ.Equiv RatQ.ofInt RatQ.one
  dsimp only
  omega

private theorem rat_add_interchange4 (a b c d : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.add a b) (RatQ.add c d))
      (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
  apply RatQ.equiv_trans (RatQ.add_assoc a b (RatQ.add c d))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_assoc a c (RatQ.add b d)))
  apply RatQ.add_congr (RatQ.equiv_refl a)
  apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc b c d))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_comm b c) (RatQ.equiv_refl d))
  exact RatQ.add_assoc c b d

private theorem polyEval_derivAux_add (k : Nat) (p q : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDerivAux k (polyAdd p q)) x)
      (RatQ.add (polyEval (polyDerivAux k p) x) (polyEval (polyDerivAux k q) x)) := by
  induction p generalizing k q with
  | nil =>
    simp only [polyAdd, polyDerivAux, polyEval]
    exact RatQ.equiv_symm (RatQ.zero_add _)
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [polyAdd, polyDerivAux, polyEval]
      exact RatQ.equiv_symm (RatQ.add_zero _)
    | cons b bs =>
      simp only [polyAdd, polyDerivAux, polyEval]
      have hhead := RatQ.left_distrib (RatQ.ofInt k) a b
      have htail := RatQ.equiv_trans
        (RatQ.mul_congr (RatQ.equiv_refl x) (ih (k + 1) bs))
        (RatQ.left_distrib x _ _)
      exact RatQ.equiv_trans (RatQ.add_congr hhead htail) (rat_add_interchange4 _ _ _ _)

private theorem polyEval_derivAux_neg (k : Nat) (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDerivAux k (polyNeg p)) x)
      (RatQ.neg (polyEval (polyDerivAux k p) x)) := by
  induction p generalizing k with
  | nil =>
    simp only [polyNeg, polyDerivAux, polyEval, RatQ.neg, RatQ.zero, RatQ.Equiv]
    rfl
  | cons a as ih =>
    simp only [polyNeg, polyDerivAux, polyEval]
    have hhead := RatQ.mul_neg (RatQ.ofInt k) a
    have htail := RatQ.equiv_trans
      (RatQ.mul_congr (RatQ.equiv_refl x) (ih (k + 1)))
      (RatQ.mul_neg x _)
    exact RatQ.equiv_trans (RatQ.add_congr hhead htail) (RatQ.equiv_symm (RatQ.neg_add _ _))

private theorem polyEval_derivAux_scale (k : Nat) (c : RatQ) (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDerivAux k (polyScale c p)) x)
      (RatQ.mul c (polyEval (polyDerivAux k p) x)) := by
  induction p generalizing k with
  | nil =>
    simp only [polyScale, polyDerivAux, polyEval]
    exact RatQ.equiv_symm (RatQ.mul_zero c)
  | cons a as ih =>
    simp only [polyScale, polyDerivAux, polyEval]
    have hhead : RatQ.Equiv (RatQ.mul (RatQ.ofInt k) (RatQ.mul c a))
        (RatQ.mul c (RatQ.mul (RatQ.ofInt k) a)) := by
      apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.mul_assoc (RatQ.ofInt k) c a))
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_comm (RatQ.ofInt k) c) (RatQ.equiv_refl a))
      exact RatQ.mul_assoc c (RatQ.ofInt k) a
    have htail : RatQ.Equiv (RatQ.mul x (polyEval (polyDerivAux (k + 1) (polyScale c as)) x))
        (RatQ.mul c (RatQ.mul x (polyEval (polyDerivAux (k + 1) as) x))) := by
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) (ih (k + 1)))
      apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.mul_assoc x c _))
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_comm x c) (RatQ.equiv_refl _))
      exact RatQ.mul_assoc c x _
    exact RatQ.equiv_trans (RatQ.add_congr hhead htail) (RatQ.equiv_symm (RatQ.left_distrib c _ _))

private theorem polyEval_derivAux_shift (k : Nat) (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDerivAux (k + 1) p) x)
      (RatQ.add (polyEval p x) (polyEval (polyDerivAux k p) x)) := by
  induction p generalizing k with
  | nil =>
    simp only [polyDerivAux, polyEval]
    exact RatQ.equiv_symm (RatQ.zero_add RatQ.zero)
  | cons a as ih =>
    simp only [polyDerivAux, polyEval]
    have hhead : RatQ.Equiv (RatQ.mul (RatQ.ofInt ((k + 1 : Nat) : Int)) a)
        (RatQ.add a (RatQ.mul (RatQ.ofInt (k : Int)) a)) := by
      apply RatQ.equiv_trans (RatQ.mul_congr (rat_ofInt_succ k) (RatQ.equiv_refl a))
      apply RatQ.equiv_trans (RatQ.right_distrib (RatQ.ofInt k) RatQ.one a)
      apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.one_mul a))
      exact RatQ.add_comm _ a
    have htail : RatQ.Equiv (RatQ.mul x (polyEval (polyDerivAux (k + 2) as) x))
        (RatQ.add (RatQ.mul x (polyEval as x)) (RatQ.mul x (polyEval (polyDerivAux (k + 1) as) x))) :=
      RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) (ih (k + 1)))
        (RatQ.left_distrib x _ _)
    exact RatQ.equiv_trans (RatQ.add_congr hhead htail) (rat_add_interchange4 _ _ _ _)

private theorem polyEval_derivAux_append_zero (k : Nat) (p : Poly) (c : RatQ) (hc : c.isZero = true) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDerivAux k (p ++ [c])) x) (polyEval (polyDerivAux k p) x) := by
  induction p generalizing k with
  | nil =>
    simp only [List.nil_append, polyDerivAux, polyEval]
    have h0 := RatQ.isZero_equiv_zero hc
    have h1 := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl (RatQ.ofInt k)) h0) (RatQ.mul_zero (RatQ.ofInt k))
    have h2 := RatQ.mul_zero x
    exact RatQ.equiv_trans (RatQ.add_congr h1 h2) (RatQ.add_zero RatQ.zero)
  | cons a as ih =>
    simp only [List.cons_append, polyDerivAux, polyEval]
    exact RatQ.add_congr (RatQ.equiv_refl _) (RatQ.mul_congr (RatQ.equiv_refl x) (ih (k + 1)))

private theorem polyEval_polyDeriv_append_zero (p : Poly) (c : RatQ) (hc : c.isZero = true) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (p ++ [c])) x) (polyEval (polyDeriv p) x) := by
  cases p with
  | nil =>
    simp only [List.nil_append, polyDeriv, polyDerivAux, polyTrim, List.reverse_nil,
      List.dropWhile, polyEval]
    exact RatQ.equiv_refl _
  | cons a as =>
    simp only [List.cons_append, polyDeriv]
    exact RatQ.equiv_trans (polyEval_trim _ x)
      (RatQ.equiv_trans (polyEval_derivAux_append_zero 1 as c hc x)
        (RatQ.equiv_symm (polyEval_trim _ x)))

private theorem polyEval_polyDeriv_dropWhile_rev (r : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (r.dropWhile RatQ.isZero).reverse) x)
      (polyEval (polyDeriv r.reverse) x) := by
  induction r with
  | nil => exact RatQ.equiv_refl _
  | cons c cs ih =>
    unfold List.dropWhile
    cases hc : c.isZero with
    | false => exact RatQ.equiv_refl _
    | true =>
      simp only [List.reverse_cons]
      exact RatQ.equiv_trans ih (RatQ.equiv_symm (polyEval_polyDeriv_append_zero cs.reverse c hc x))

/-- Formal derivative commutes with trimming trailing zeros. -/
theorem polyEval_polyDeriv_trim (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (polyTrim p)) x) (polyEval (polyDeriv p) x) := by
  unfold polyTrim
  have h := polyEval_polyDeriv_dropWhile_rev p.reverse x
  simpa only [List.reverse_reverse] using h

/-- Derivative of `x * p(x)` (represented as `0 :: p`) is `p(x) + x * p'(x)`. -/
theorem polyEval_polyDeriv_shift_x (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (RatQ.zero :: p)) x)
      (RatQ.add (polyEval p x) (RatQ.mul x (polyEval (polyDeriv p) x))) := by
  cases p with
  | nil =>
    simp only [polyDeriv, polyDerivAux, polyTrim, List.reverse_nil, List.dropWhile, polyEval]
    have h0 := RatQ.mul_zero x
    exact RatQ.equiv_symm (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) h0) (RatQ.add_zero _))
  | cons a as =>
    simp only [polyDeriv]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    simp only [polyDerivAux, polyEval]
    have h1 : RatQ.Equiv (RatQ.mul (RatQ.ofInt 1) a) a := RatQ.one_mul a
    have h2 : RatQ.Equiv (RatQ.mul x (polyEval (polyDerivAux 2 as) x))
        (RatQ.add (RatQ.mul x (polyEval as x)) (RatQ.mul x (polyEval (polyDerivAux 1 as) x))) :=
      RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) (polyEval_derivAux_shift 1 as x))
        (RatQ.left_distrib x _ _)
    have h3 : RatQ.Equiv (RatQ.mul x (polyEval (polyDerivAux 1 as) x))
        (RatQ.mul x (polyEval (polyTrim (polyDerivAux 1 as)) x)) :=
      RatQ.mul_congr (RatQ.equiv_refl x) (RatQ.equiv_symm (polyEval_trim _ x))
    apply RatQ.equiv_trans (RatQ.add_congr h1 h2)
    apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc a _ _))
    exact RatQ.add_congr (RatQ.equiv_refl _) h3

/-- Linearity of `polyDeriv` under addition. -/
theorem polyEval_polyDeriv_add (p q : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (polyAdd p q)) x)
      (RatQ.add (polyEval (polyDeriv p) x) (polyEval (polyDeriv q) x)) := by
  cases p with
  | nil =>
    simp only [polyAdd, polyDeriv, polyEval]
    exact RatQ.equiv_symm (RatQ.zero_add _)
  | cons a as =>
    cases q with
    | nil =>
      simp only [polyAdd, polyDeriv, polyEval]
      exact RatQ.equiv_symm (RatQ.add_zero _)
    | cons b bs =>
      simp only [polyAdd, polyDeriv]
      apply RatQ.equiv_trans (polyEval_trim _ x)
      apply RatQ.equiv_trans (polyEval_derivAux_add 1 as bs x)
      exact RatQ.add_congr (RatQ.equiv_symm (polyEval_trim _ x))
        (RatQ.equiv_symm (polyEval_trim _ x))

/-- Linearity of `polyDeriv` under negation. -/
theorem polyEval_polyDeriv_neg (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (polyNeg p)) x)
      (RatQ.neg (polyEval (polyDeriv p) x)) := by
  cases p with
  | nil =>
    simp only [polyNeg, polyDeriv, polyEval, RatQ.neg, RatQ.zero, RatQ.Equiv]
    rfl
  | cons a as =>
    simp only [polyNeg, polyDeriv]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    apply RatQ.equiv_trans (polyEval_derivAux_neg 1 as x)
    exact RatQ.neg_congr (RatQ.equiv_symm (polyEval_trim _ x))

/-- Linearity of `polyDeriv` under subtraction. -/
theorem polyEval_polyDeriv_sub (p q : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (polySub p q)) x)
      (RatQ.sub (polyEval (polyDeriv p) x) (polyEval (polyDeriv q) x)) := by
  unfold polySub RatQ.sub
  exact RatQ.equiv_trans (polyEval_polyDeriv_add p (polyNeg q) x)
    (RatQ.add_congr (RatQ.equiv_refl _) (polyEval_polyDeriv_neg q x))

/-- Scalar homogeneity of `polyDeriv`. -/
theorem polyEval_polyDeriv_scale (c : RatQ) (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (polyScale c p)) x)
      (RatQ.mul c (polyEval (polyDeriv p) x)) := by
  cases p with
  | nil =>
    simp only [polyScale, polyDeriv, polyEval]
    exact RatQ.equiv_symm (RatQ.mul_zero c)
  | cons a as =>
    simp only [polyScale, polyDeriv]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    apply RatQ.equiv_trans (polyEval_derivAux_scale 1 c as x)
    exact RatQ.mul_congr (RatQ.equiv_refl c) (RatQ.equiv_symm (polyEval_trim _ x))

/-- Leibniz Product Rule for `polyDeriv`: `(p * q)'(x) = p'(x)*q(x) + p(x)*q'(x)`. -/
theorem polyEval_polyDeriv_mul (p q : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (polyMul p q)) x)
      (RatQ.add (RatQ.mul (polyEval (polyDeriv p) x) (polyEval q x))
        (RatQ.mul (polyEval p x) (polyEval (polyDeriv q) x))) := by
  induction p with
  | nil =>
    simp only [polyMul, polyDeriv, polyEval]
    have h1 := RatQ.zero_mul (polyEval q x)
    have h2 := RatQ.zero_mul (polyEval (polyDeriv q) x)
    exact RatQ.equiv_symm (RatQ.equiv_trans (RatQ.add_congr h1 h2) (RatQ.zero_add _))
  | cons a as ih =>
    simp only [polyMul]
    have hadd := polyEval_polyDeriv_add (polyScale a q) (RatQ.zero :: polyMul as q) x
    have hscale := polyEval_polyDeriv_scale a q x
    have hshift := polyEval_polyDeriv_shift_x (polyMul as q) x
    have hmul_as_q := polyEval_mul as q x
    have htail : RatQ.Equiv (RatQ.mul x (polyEval (polyDeriv (polyMul as q)) x))
        (RatQ.add
          (RatQ.mul (RatQ.mul x (polyEval (polyDeriv as) x)) (polyEval q x))
          (RatQ.mul (RatQ.mul x (polyEval as x)) (polyEval (polyDeriv q) x))) := by
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) ih)
      apply RatQ.equiv_trans (RatQ.left_distrib x _ _)
      exact RatQ.add_congr
        (RatQ.equiv_symm (RatQ.mul_assoc x _ _))
        (RatQ.equiv_symm (RatQ.mul_assoc x _ _))
    have hright := RatQ.equiv_trans hshift (RatQ.add_congr hmul_as_q htail)
    have hcomb := RatQ.equiv_trans hadd (RatQ.add_congr hscale hright)
    -- Target: (a::as)' * q + (a::as) * q'
    -- Note: (a::as)' = polyEval (polyDeriv (0 :: as)) x = as(x) + x*as'(x)
    have hda : RatQ.Equiv (polyEval (polyDeriv (a :: as)) x)
        (RatQ.add (polyEval as x) (RatQ.mul x (polyEval (polyDeriv as) x))) := by
      have h0 : polyDeriv (a :: as) = polyDeriv (RatQ.zero :: as) := rfl
      rw [h0]
      exact polyEval_polyDeriv_shift_x as x
    have htarget_left : RatQ.Equiv (RatQ.mul (polyEval (polyDeriv (a :: as)) x) (polyEval q x))
        (RatQ.add (RatQ.mul (polyEval as x) (polyEval q x))
          (RatQ.mul (RatQ.mul x (polyEval (polyDeriv as) x)) (polyEval q x))) :=
      RatQ.equiv_trans (RatQ.mul_congr hda (RatQ.equiv_refl _)) (RatQ.right_distrib _ _ _)
    have htarget_right : RatQ.Equiv (RatQ.mul (polyEval (a :: as) x) (polyEval (polyDeriv q) x))
        (RatQ.add (RatQ.mul a (polyEval (polyDeriv q) x))
          (RatQ.mul (RatQ.mul x (polyEval as x)) (polyEval (polyDeriv q) x))) := by
      simp only [polyEval]
      exact RatQ.right_distrib a (RatQ.mul x (polyEval as x)) (polyEval (polyDeriv q) x)
    apply RatQ.equiv_trans hcomb
    apply RatQ.equiv_symm
    apply RatQ.equiv_trans (RatQ.add_congr htarget_left htarget_right)
    -- Reorder (t1 + t2) + (t3 + t4) == t3 + (t1 + (t2 + t4))
    let t1 := RatQ.mul (polyEval as x) (polyEval q x)
    let t2 := RatQ.mul (RatQ.mul x (polyEval (polyDeriv as) x)) (polyEval q x)
    let t3 := RatQ.mul a (polyEval (polyDeriv q) x)
    let t4 := RatQ.mul (RatQ.mul x (polyEval as x)) (polyEval (polyDeriv q) x)
    apply RatQ.equiv_trans (RatQ.add_comm (RatQ.add t1 t2) (RatQ.add t3 t4))
    apply RatQ.equiv_trans (RatQ.add_assoc t3 t4 (RatQ.add t1 t2))
    apply RatQ.add_congr (RatQ.equiv_refl t3)
    apply RatQ.equiv_trans (RatQ.add_comm t4 (RatQ.add t1 t2))
    apply RatQ.equiv_trans (RatQ.add_assoc t1 t2 t4)
    exact RatQ.equiv_refl _

/-- Power/Chain Rule for `polyDeriv`: `(p^(n+1))'(x) = (n+1) * p(x)^n * p'(x)`. -/
theorem polyEval_polyDeriv_pow (p : Poly) (n : Nat) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (polyPow p (n + 1))) x)
      (RatQ.mul (RatQ.mul (RatQ.ofInt ((n + 1 : Nat) : Int)) (RatQ.pow (polyEval p x) n))
        (polyEval (polyDeriv p) x)) := by
  induction n with
  | zero =>
    simp only [polyPow, RatQ.pow]
    have hmul := polyEval_polyDeriv_mul [RatQ.one] p x
    have hd1 : polyDeriv [RatQ.one] = [] := rfl
    have he1 : RatQ.Equiv (polyEval [RatQ.one] x) RatQ.one := by
      simp only [polyEval]
      exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.mul_zero x)) (RatQ.add_zero _)
    apply RatQ.equiv_trans hmul
    rw [hd1]
    simp only [polyEval]
    have h0 := RatQ.zero_mul (polyEval p x)
    have h1 := RatQ.equiv_trans (RatQ.mul_congr he1 (RatQ.equiv_refl (polyEval (polyDeriv p) x))) (RatQ.one_mul (polyEval (polyDeriv p) x))
    apply RatQ.equiv_trans (RatQ.add_congr h0 h1)
    apply RatQ.equiv_trans (RatQ.zero_add _)
    have hr : RatQ.Equiv (RatQ.mul (RatQ.mul (RatQ.ofInt 1) RatQ.one) (polyEval (polyDeriv p) x))
        (polyEval (polyDeriv p) x) :=
      RatQ.equiv_trans (RatQ.mul_congr (RatQ.one_mul RatQ.one) (RatQ.equiv_refl _)) (RatQ.one_mul _)
    exact RatQ.equiv_symm hr
  | succ k ih =>
    have hpow_step : polyPow p (k + 2) = polyMul (polyPow p (k + 1)) p := rfl
    rw [hpow_step]
    apply RatQ.equiv_trans (polyEval_polyDeriv_mul (polyPow p (k + 1)) p x)
    have hp_val := polyEval_pow p (k + 1) x
    have hleft : RatQ.Equiv
        (RatQ.mul (polyEval (polyDeriv (polyPow p (k + 1))) x) (polyEval p x))
        (RatQ.mul (RatQ.mul (RatQ.ofInt ((k + 1 : Nat) : Int)) (RatQ.pow (polyEval p x) (k + 1)))
          (polyEval (polyDeriv p) x)) := by
      apply RatQ.equiv_trans (RatQ.mul_congr ih (RatQ.equiv_refl _))
      -- ((k+1)*p^k * p') * p == (k+1)*(p^k * p) * p'
      let c := RatQ.ofInt ((k + 1 : Nat) : Int)
      let pk := RatQ.pow (polyEval p x) k
      let dp := polyEval (polyDeriv p) x
      let px := polyEval p x
      apply RatQ.equiv_trans (RatQ.mul_assoc (RatQ.mul c pk) dp px)
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (RatQ.mul_comm dp px))
      apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.mul_assoc (RatQ.mul c pk) px dp))
      exact RatQ.mul_congr (RatQ.mul_assoc c pk px) (RatQ.equiv_refl dp)
    have hright : RatQ.Equiv
        (RatQ.mul (polyEval (polyPow p (k + 1)) x) (polyEval (polyDeriv p) x))
        (RatQ.mul (RatQ.mul RatQ.one (RatQ.pow (polyEval p x) (k + 1)))
          (polyEval (polyDeriv p) x)) := by
      apply RatQ.mul_congr _ (RatQ.equiv_refl _)
      exact RatQ.equiv_trans hp_val (RatQ.equiv_symm (RatQ.one_mul _))
    apply RatQ.equiv_trans (RatQ.add_congr hleft hright)
    apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.right_distrib _ _ _))
    apply RatQ.mul_congr _ (RatQ.equiv_refl _)
    apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.right_distrib _ _ _))
    exact RatQ.mul_congr (RatQ.equiv_symm (rat_ofInt_succ (k + 1))) (RatQ.equiv_refl _)

/-- First-order equivalence: `polyDeriv (normalize e)` evaluates identically to `exprDeriv e`. -/
theorem polyDeriv_normalize_sound (e : PolyExpr) (x : RatQ) :
    RatQ.Equiv (polyEval (polyDeriv (normalize e)) x) (eval x (exprDeriv e)) := by
  induction e with
  | const r =>
    simp only [normalize, exprDeriv, eval]
    apply RatQ.equiv_trans (polyEval_polyDeriv_trim [r] x)
    rfl
  | var =>
    simp only [normalize, exprDeriv, eval, polyDeriv, polyDerivAux]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    simp only [polyEval]
    exact RatQ.equiv_trans (RatQ.add_congr (RatQ.one_mul RatQ.one) (RatQ.mul_zero x)) (RatQ.add_zero RatQ.one)
  | add l r ihl ihr =>
    simp only [normalize, exprDeriv, eval]
    apply RatQ.equiv_trans (polyEval_polyDeriv_trim _ x)
    exact RatQ.equiv_trans (polyEval_polyDeriv_add _ _ x) (RatQ.add_congr ihl ihr)
  | sub l r ihl ihr =>
    simp only [normalize, exprDeriv, eval]
    apply RatQ.equiv_trans (polyEval_polyDeriv_trim _ x)
    exact RatQ.equiv_trans (polyEval_polyDeriv_sub _ _ x) (RatQ.sub_congr ihl ihr)
  | mul l r ihl ihr =>
    simp only [normalize, exprDeriv, eval]
    apply RatQ.equiv_trans (polyEval_polyDeriv_trim _ x)
    apply RatQ.equiv_trans (polyEval_polyDeriv_mul _ _ x)
    exact RatQ.add_congr
      (RatQ.mul_congr ihl (normalize_sound r x))
      (RatQ.mul_congr (normalize_sound l x) ihr)
  | pow b n ihb =>
    cases n with
    | zero =>
      simp only [normalize, polyPow, exprDeriv, eval]
      apply RatQ.equiv_trans (polyEval_polyDeriv_trim [RatQ.one] x)
      rfl
    | succ k =>
      simp only [normalize, exprDeriv, eval]
      apply RatQ.equiv_trans (polyEval_polyDeriv_trim _ x)
      apply RatQ.equiv_trans (polyEval_polyDeriv_pow (normalize b) k x)
      exact RatQ.mul_congr
        (RatQ.mul_congr (RatQ.equiv_refl _) (RatQ.pow_congr (normalize_sound b x) k))
        ihb

/-- Executable checker mirroring `math_cert_legacy::deriv_q::check_poly_deriv_q`. -/
def checkPolyDeriv (order : Nat) (input deriv : PolyExpr) (inW outW : Poly) : Bool :=
  (order > 0) &&
  exprCanonical input &&
  exprCanonical deriv &&
  witnessCanonical inW &&
  witnessCanonical outW &&
  (normalize input == inW) &&
  (normalize deriv == outW) &&
  (polyDerivN order inW == outW)

/--
  First-order Soundness Theorem for `PolyDerivQ`:
  If `checkPolyDeriv 1 input deriv inW outW = true`, then for every `x ∈ Q`,
  `deriv(x) = (exprDeriv input)(x)`.
-/
theorem checkPolyDeriv_one_sound
    (input deriv : PolyExpr) (inW outW : Poly)
    (h_ok : checkPolyDeriv 1 input deriv inW outW = true) :
    ∀ x : RatQ, RatQ.Equiv (eval x deriv) (eval x (exprDeriv input)) := by
  unfold checkPolyDeriv at h_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h_ok
  rcases h_ok with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, h_in⟩, h_out⟩, h_deriv⟩
  simp only [polyDerivN] at h_deriv
  intro x
  have ed := normalize_sound deriv x
  rw [h_out] at ed
  have htrim := polyEval_trim (polyDeriv inW) x
  have h1 : RatQ.Equiv (eval x deriv) (polyEval (polyDeriv inW) x) :=
    RatQ.equiv_trans (RatQ.equiv_symm ed)
      (RatQ.equiv_trans (by rw [← h_deriv]; exact RatQ.equiv_refl _) htrim)
  rw [← h_in] at h1
  exact RatQ.equiv_trans h1 (polyDeriv_normalize_sound input x)

/--
  Arbitrary-order Soundness Theorem for `PolyDerivQ`:
  If `checkPolyDeriv n input deriv inW outW = true`, then for every `x ∈ Q`,
  `deriv(x) = polyEval (polyDerivN n (normalize input)) x`.
-/
theorem checkPolyDeriv_sound
    (order : Nat) (input deriv : PolyExpr) (inW outW : Poly)
    (h_ok : checkPolyDeriv order input deriv inW outW = true) :
    order > 0 ∧
    ∀ x : RatQ, RatQ.Equiv (eval x deriv) (polyEval (polyDerivN order (normalize input)) x) := by
  unfold checkPolyDeriv at h_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h_ok
  rcases h_ok with ⟨⟨⟨⟨⟨⟨⟨h_ord, _⟩, _⟩, _⟩, _⟩, h_in⟩, h_out⟩, h_deriv⟩
  refine ⟨h_ord, ?_⟩
  intro x
  have ed := normalize_sound deriv x
  rw [h_out, ← h_deriv, ← h_in] at ed
  exact RatQ.equiv_symm ed

end RustMath.Cert
