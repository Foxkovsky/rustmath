/-
  RustMath v4.2 Micro-TCB Lean 4 Pilot:
  Formal model and soundness proof for the univariate polynomial identity checker over Q.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/

namespace RustMath.Cert

/-- Exact rational pair `num / den` with positive denominator `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : den > 0
deriving DecidableEq, Repr

namespace RatQ

def zero : RatQ := ⟨0, 1, by omega⟩
def one : RatQ := ⟨1, 1, by omega⟩
def ofInt (n : Int) : RatQ := ⟨n, 1, by omega⟩

/-- Mathematical equality in Q via cross-multiplication. -/
def Equiv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Canonical reduced wire form: `den > 0`, `0` represented as `0/1`, `gcd(|num|, den) = 1`. -/
def isCanonical (r : RatQ) : Bool :=
  if r.num == 0 then r.den == 1 else Nat.gcd r.num.natAbs r.den == 1

def isZero (r : RatQ) : Bool :=
  r.num == 0

/-- Canonical reduction preserving `Equiv`. -/
def mkReduced (n : Int) (d : Nat) (hd : d > 0) : RatQ :=
  if n == 0 then zero
  else
    let g := Nat.gcd n.natAbs d
    have hg_pos : g > 0 := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hd_div_pos : d / g > 0 := by
      rcases hg_dvd_d with ⟨k, hk⟩
      have hk_pos : k > 0 := by
        cases k with
        | zero => simp at hk; omega
        | succ m => omega
      have hdiv : d / g = k := by
        rw [hk, Nat.mul_div_cancel_left _ hg_pos]
      omega
    ⟨n / (g : Int), d / g, hd_div_pos⟩

theorem equiv_refl (a : RatQ) : Equiv a a := rfl

theorem equiv_symm {a b : RatQ} (h : Equiv a b) : Equiv b a := h.symm

theorem equiv_trans {a b c : RatQ} (h1 : Equiv a b) (h2 : Equiv b c) : Equiv a c := by
  unfold Equiv at *
  have hb : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) =
      c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

private theorem int_ediv_mul_of_nat_dvd (n : Int) (g : Nat) (h : g ∣ n.natAbs) :
    (n / (g : Int)) * (g : Int) = n := by
  have hdvd : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr h
  exact Int.ediv_mul_cancel hdvd

theorem mkReduced_equiv (n : Int) (d : Nat) (hd : d > 0) :
    Equiv (mkReduced n d hd) ⟨n, d, hd⟩ := by
  unfold mkReduced Equiv
  by_cases hn : n = 0
  · subst hn
    simp [zero]
  · have hbeq : (n == 0) = false := beq_false_of_ne hn
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let g := Nat.gcd n.natAbs d
    have hg_pos : g > 0 := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hg_n : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
    have hg_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hg_ne : (g : Int) ≠ 0 := by omega
    have h1 : (n / (g : Int)) * (g : Int) = n := int_ediv_mul_of_nat_dvd n g hg_n
    have h2 : ((d / g : Nat) : Int) * (g : Int) = (d : Int) := by
      have hnat : (d / g) * g = d := Nat.div_mul_cancel hg_d
      rw [← Int.natCast_mul, hnat]
    apply Int.eq_of_mul_eq_mul_right hg_ne
    calc (n / (g : Int)) * (d : Int) * (g : Int)
        = (n / (g : Int)) * (g : Int) * (d : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (d : Int) (g : Int), ← Int.mul_assoc]
      _ = n * (d : Int) := by rw [h1]
      _ = n * (((d / g : Nat) : Int) * (g : Int)) := by rw [h2]
      _ = n * ((d / g : Nat) : Int) * (g : Int) := by rw [Int.mul_assoc]

def add (a b : RatQ) : RatQ :=
  mkReduced
    (a.num * (b.den : Int) + b.num * (a.den : Int))
    (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  add a (neg b)

def mul (a b : RatQ) : RatQ :=
  mkReduced
    (a.num * b.num)
    (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul (pow a n) a

theorem add_equiv_raw (a b : RatQ) :
    Equiv (add a b) ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
      a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
  mkReduced_equiv _ _ _

theorem mul_equiv_raw (a b : RatQ) :
    Equiv (mul a b) ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
  mkReduced_equiv _ _ _

theorem add_congr {a a' b b' : RatQ} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (add a b) (add a' b') := by
  apply equiv_trans (add_equiv_raw a b)
  apply equiv_trans _ (equiv_symm (add_equiv_raw a' b'))
  unfold Equiv at *
  simp only [Int.natCast_mul]
  calc (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [Int.add_mul]
          congr 1 <;> ac_rfl
    _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [ha, hb]
    _ = (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.add_mul]
          congr 1 <;> ac_rfl

theorem neg_congr {a a' : RatQ} (ha : Equiv a a') : Equiv (neg a) (neg a') := by
  unfold Equiv neg at *
  simp only [Int.neg_mul, ha]

theorem sub_congr {a a' b b' : RatQ} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (sub a b) (sub a' b') :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a a' b b' : RatQ} (ha : Equiv a a') (hb : Equiv b b') :
    Equiv (mul a b) (mul a' b') := by
  apply equiv_trans (mul_equiv_raw a b)
  apply equiv_trans _ (equiv_symm (mul_equiv_raw a' b'))
  unfold Equiv at *
  simp only [Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

theorem pow_congr {a a' : RatQ} (ha : Equiv a a') : ∀ n, Equiv (pow a n) (pow a' n)
  | 0 => equiv_refl one
  | n + 1 => mul_congr (pow_congr ha n) ha

theorem add_zero (a : RatQ) : Equiv (add a zero) a := by
  apply equiv_trans (add_equiv_raw a zero)
  unfold Equiv zero
  simp

theorem zero_add (a : RatQ) : Equiv (add zero a) a := by
  apply equiv_trans (add_equiv_raw zero a)
  unfold Equiv zero
  simp

theorem add_comm (a b : RatQ) : Equiv (add a b) (add b a) := by
  apply equiv_trans (add_equiv_raw a b)
  apply equiv_trans _ (equiv_symm (add_equiv_raw b a))
  unfold Equiv
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc (a b c : RatQ) : Equiv (add (add a b) c) (add a (add b c)) := by
  have h1 := add_congr (add_equiv_raw a b) (equiv_refl c)
  have h2 := add_congr (equiv_refl a) (add_equiv_raw b c)
  apply equiv_trans h1
  apply equiv_trans (add_equiv_raw _ c)
  apply equiv_trans _ (equiv_symm h2)
  apply equiv_trans _ (equiv_symm (add_equiv_raw a _))
  unfold Equiv
  simp only [Int.natCast_mul, Int.add_mul]
  rw [Int.add_assoc]
  congr 1
  · simp only [Int.mul_assoc, Int.mul_left_comm]
  · congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm]

theorem mul_zero (a : RatQ) : Equiv (mul a zero) zero := by
  apply equiv_trans (mul_equiv_raw a zero)
  unfold Equiv zero
  simp

theorem zero_mul (a : RatQ) : Equiv (mul zero a) zero := by
  apply equiv_trans (mul_equiv_raw zero a)
  unfold Equiv zero
  simp

theorem mul_one (a : RatQ) : Equiv (mul a one) a := by
  apply equiv_trans (mul_equiv_raw a one)
  unfold Equiv one
  simp

theorem one_mul (a : RatQ) : Equiv (mul one a) a := by
  apply equiv_trans (mul_equiv_raw one a)
  unfold Equiv one
  simp

theorem mul_comm (a b : RatQ) : Equiv (mul a b) (mul b a) := by
  apply equiv_trans (mul_equiv_raw a b)
  apply equiv_trans _ (equiv_symm (mul_equiv_raw b a))
  unfold Equiv
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (a b c : RatQ) : Equiv (mul (mul a b) c) (mul a (mul b c)) := by
  have h1 := mul_congr (mul_equiv_raw a b) (equiv_refl c)
  have h2 := mul_congr (equiv_refl a) (mul_equiv_raw b c)
  apply equiv_trans h1
  apply equiv_trans (mul_equiv_raw _ c)
  apply equiv_trans _ (equiv_symm h2)
  apply equiv_trans _ (equiv_symm (mul_equiv_raw a _))
  unfold Equiv
  simp only [Int.natCast_mul, Int.mul_assoc]

theorem left_distrib (a b c : RatQ) : Equiv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  have h1 := mul_congr (equiv_refl a) (add_equiv_raw b c)
  have h2 := add_congr (mul_equiv_raw a b) (mul_equiv_raw a c)
  apply equiv_trans h1
  apply equiv_trans (mul_equiv_raw a _)
  apply equiv_trans _ (equiv_symm h2)
  apply equiv_trans _ (equiv_symm (add_equiv_raw _ _))
  unfold Equiv
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm]

theorem right_distrib (a b c : RatQ) : Equiv (mul (add a b) c) (add (mul a c) (mul b c)) := by
  apply equiv_trans (mul_comm (add a b) c)
  apply equiv_trans (left_distrib c a b)
  exact add_congr (mul_comm c a) (mul_comm c b)

theorem mul_neg (a b : RatQ) : Equiv (mul a (neg b)) (neg (mul a b)) := by
  apply equiv_trans (mul_equiv_raw a (neg b))
  apply equiv_trans _ (neg_congr (equiv_symm (mul_equiv_raw a b)))
  unfold Equiv neg
  simp [Int.mul_neg, Int.neg_mul]

theorem neg_add (a b : RatQ) : Equiv (neg (add a b)) (add (neg a) (neg b)) := by
  apply equiv_trans (neg_congr (add_equiv_raw a b))
  apply equiv_trans _ (equiv_symm (add_equiv_raw (neg a) (neg b)))
  unfold Equiv neg
  simp [Int.neg_add, Int.neg_mul]

theorem isZero_equiv_zero {a : RatQ} (h : a.isZero = true) : Equiv a zero := by
  unfold isZero at h
  have hnum : a.num = 0 := beq_iff_eq.mp h
  unfold Equiv zero
  simp [hnum]

end RatQ

/-- Ascending-degree polynomial over `Q`. -/
abbrev Poly := List RatQ

/-- Horner evaluation of a polynomial at `x : RatQ`. -/
def polyEval : Poly → RatQ → RatQ
  | [], _ => RatQ.zero
  | c :: cs, x => RatQ.add c (RatQ.mul x (polyEval cs x))

/-- Removes trailing zero coefficients so zero is `[]`. -/
def polyTrim (p : Poly) : Poly :=
  p.reverse.dropWhile RatQ.isZero |>.reverse

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => RatQ.add a b :: polyAdd as bs

def polyNeg : Poly → Poly
  | [] => []
  | a :: as => RatQ.neg a :: polyNeg as

def polySub (p q : Poly) : Poly :=
  polyAdd p (polyNeg q)

def polyScale (c : RatQ) : Poly → Poly
  | [] => []
  | a :: as => RatQ.mul c a :: polyScale c as

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (RatQ.zero :: polyMul as q)

def polyPow (p : Poly) : Nat → Poly
  | 0 => [RatQ.one]
  | n + 1 => polyMul (polyPow p n) p

theorem polyEval_append_zero (p : Poly) (c : RatQ) (hc : c.isZero = true) (x : RatQ) :
    RatQ.Equiv (polyEval (p ++ [c]) x) (polyEval p x) := by
  induction p with
  | nil =>
    simp only [List.nil_append, polyEval]
    have hmul := RatQ.mul_zero x
    have h0 := RatQ.isZero_equiv_zero hc
    apply RatQ.equiv_trans (RatQ.add_congr h0 hmul)
    exact RatQ.add_zero RatQ.zero
  | cons a as ih =>
    simp only [List.cons_append, polyEval]
    exact RatQ.add_congr (RatQ.equiv_refl a) (RatQ.mul_congr (RatQ.equiv_refl x) ih)

private theorem polyEval_dropWhile_rev (r : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (r.dropWhile RatQ.isZero).reverse x) (polyEval r.reverse x) := by
  induction r with
  | nil => exact RatQ.equiv_refl _
  | cons c cs ih =>
    unfold List.dropWhile
    cases hc : c.isZero with
    | false => exact RatQ.equiv_refl _
    | true =>
      simp only [List.reverse_cons]
      exact RatQ.equiv_trans ih (RatQ.equiv_symm (polyEval_append_zero cs.reverse c hc x))

theorem polyEval_trim (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyTrim p) x) (polyEval p x) := by
  unfold polyTrim
  have h := polyEval_dropWhile_rev p.reverse x
  simpa only [List.reverse_reverse] using h

theorem polyEval_add (p q : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyAdd p q) x) (RatQ.add (polyEval p x) (polyEval q x)) := by
  induction p generalizing q with
  | nil =>
    simp only [polyAdd, polyEval]
    exact RatQ.equiv_symm (RatQ.zero_add _)
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [polyAdd, polyEval]
      exact RatQ.equiv_symm (RatQ.add_zero _)
    | cons b bs =>
      simp only [polyAdd, polyEval]
      have h1 := RatQ.add_congr (RatQ.equiv_refl (RatQ.add a b))
        (RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) (ih bs))
          (RatQ.left_distrib x (polyEval as x) (polyEval bs x)))
      apply RatQ.equiv_trans h1
      -- (a + b) + (x*as + x*bs) == (a + x*as) + (b + x*bs)
      let xa := RatQ.mul x (polyEval as x)
      let xb := RatQ.mul x (polyEval bs x)
      apply RatQ.equiv_trans (RatQ.add_assoc a b (RatQ.add xa xb))
      apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_assoc a xa (RatQ.add b xb)))
      apply RatQ.add_congr (RatQ.equiv_refl a)
      apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc b xa xb))
      apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_comm b xa) (RatQ.equiv_refl xb))
      exact RatQ.add_assoc xa b xb

theorem polyEval_neg (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyNeg p) x) (RatQ.neg (polyEval p x)) := by
  induction p with
  | nil =>
    simp only [polyNeg, polyEval, RatQ.neg, RatQ.zero, RatQ.Equiv]
    rfl
  | cons a as ih =>
    simp only [polyNeg, polyEval]
    have h1 := RatQ.mul_congr (RatQ.equiv_refl x) ih
    have h2 := RatQ.equiv_trans h1 (RatQ.mul_neg x (polyEval as x))
    have h3 := RatQ.add_congr (RatQ.equiv_refl (RatQ.neg a)) h2
    exact RatQ.equiv_trans h3 (RatQ.equiv_symm (RatQ.neg_add a _))

theorem polyEval_sub (p q : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polySub p q) x) (RatQ.sub (polyEval p x) (polyEval q x)) := by
  unfold polySub RatQ.sub
  exact RatQ.equiv_trans (polyEval_add p (polyNeg q) x)
    (RatQ.add_congr (RatQ.equiv_refl _) (polyEval_neg q x))

theorem polyEval_scale (c : RatQ) (p : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyScale c p) x) (RatQ.mul c (polyEval p x)) := by
  induction p with
  | nil =>
    simp only [polyScale, polyEval]
    exact RatQ.equiv_symm (RatQ.mul_zero c)
  | cons a as ih =>
    simp only [polyScale, polyEval]
    have h1 := RatQ.mul_congr (RatQ.equiv_refl x) ih
    have h2 := RatQ.equiv_trans h1 (RatQ.equiv_symm (RatQ.mul_assoc x c (polyEval as x)))
    have h3 := RatQ.equiv_trans h2 (RatQ.mul_congr (RatQ.mul_comm x c) (RatQ.equiv_refl _))
    have h4 := RatQ.equiv_trans h3 (RatQ.mul_assoc c x (polyEval as x))
    have h5 := RatQ.add_congr (RatQ.equiv_refl (RatQ.mul c a)) h4
    exact RatQ.equiv_trans h5 (RatQ.equiv_symm (RatQ.left_distrib c a _))

theorem polyEval_mul (p q : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyMul p q) x) (RatQ.mul (polyEval p x) (polyEval q x)) := by
  induction p with
  | nil =>
    simp only [polyMul, polyEval]
    exact RatQ.equiv_symm (RatQ.zero_mul _)
  | cons a as ih =>
    simp only [polyMul, polyEval]
    have hadd := polyEval_add (polyScale a q) (RatQ.zero :: polyMul as q) x
    have hleft := polyEval_scale a q x
    have hright : RatQ.Equiv (polyEval (RatQ.zero :: polyMul as q) x)
        (RatQ.mul (RatQ.mul x (polyEval as x)) (polyEval q x)) := by
      simp only [polyEval]
      apply RatQ.equiv_trans (RatQ.zero_add _)
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) ih)
      exact RatQ.equiv_symm (RatQ.mul_assoc x (polyEval as x) (polyEval q x))
    apply RatQ.equiv_trans hadd
    apply RatQ.equiv_trans (RatQ.add_congr hleft hright)
    exact RatQ.equiv_symm (RatQ.right_distrib a (RatQ.mul x (polyEval as x)) (polyEval q x))

theorem polyEval_pow (p : Poly) (n : Nat) (x : RatQ) :
    RatQ.Equiv (polyEval (polyPow p n) x) (RatQ.pow (polyEval p x) n) := by
  induction n with
  | zero =>
    simp only [polyPow, polyEval, RatQ.pow]
    have h1 := RatQ.mul_zero x
    exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) h1) (RatQ.add_zero RatQ.one)
  | succ k ih =>
    simp only [polyPow, RatQ.pow]
    exact RatQ.equiv_trans (polyEval_mul (polyPow p k) p x)
      (RatQ.mul_congr ih (RatQ.equiv_refl _))

/-- Univariate polynomial expression AST matching `math-cert-legacy::schema::CertExpr`. -/
inductive PolyExpr where
  | const (r : RatQ)
  | var
  | add (l r : PolyExpr)
  | sub (l r : PolyExpr)
  | mul (l r : PolyExpr)
  | pow (b : PolyExpr) (n : Nat)
deriving DecidableEq, Repr

/-- Mathematical evaluation of a `PolyExpr` at any `x : RatQ`. -/
def eval (x : RatQ) : PolyExpr → RatQ
  | .const r => r
  | .var => x
  | .add l r => RatQ.add (eval x l) (eval x r)
  | .sub l r => RatQ.sub (eval x l) (eval x r)
  | .mul l r => RatQ.mul (eval x l) (eval x r)
  | .pow b n => RatQ.pow (eval x b) n

/-- Checks that every rational literal in an expression is canonical (`gcd = 1`, `0/1`). -/
def exprCanonical : PolyExpr → Bool
  | .const r => r.isCanonical
  | .var => true
  | .add l r => exprCanonical l && exprCanonical r
  | .sub l r => exprCanonical l && exprCanonical r
  | .mul l r => exprCanonical l && exprCanonical r
  | .pow b _ => exprCanonical b

/-- Checks that a witness polynomial has canonical rationals and no trailing zeros. -/
def witnessCanonical (w : Poly) : Bool :=
  w.all RatQ.isCanonical && match w.getLast? with
    | none => true
    | some last => !last.isZero

/-- Independent polynomial normalizer computing canonical coefficient vectors over `Q`. -/
def normalize : PolyExpr → Poly
  | .const r => polyTrim [r]
  | .var => [RatQ.zero, RatQ.one]
  | .add l r => polyTrim (polyAdd (normalize l) (normalize r))
  | .sub l r => polyTrim (polySub (normalize l) (normalize r))
  | .mul l r => polyTrim (polyMul (normalize l) (normalize r))
  | .pow b n => polyTrim (polyPow (normalize b) n)

/-- Micro-TCB identity checker: verifies canonicality and compares both sides to `witness`. -/
def checkPolyIdentity (lhs rhs : PolyExpr) (witness : Poly) : Bool :=
  exprCanonical lhs &&
  exprCanonical rhs &&
  witnessCanonical witness &&
  (normalize lhs == witness) &&
  (normalize rhs == witness)

/-- Soundness of polynomial normalization: `polyEval (normalize e) x == eval x e` for all `x`. -/
theorem normalize_sound (e : PolyExpr) (x : RatQ) :
    RatQ.Equiv (polyEval (normalize e) x) (eval x e) := by
  induction e with
  | const r =>
    simp only [normalize, eval]
    apply RatQ.equiv_trans (polyEval_trim [r] x)
    simp only [polyEval]
    exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl r) (RatQ.mul_zero x)) (RatQ.add_zero r)
  | var =>
    simp only [normalize, eval, polyEval]
    apply RatQ.equiv_trans (RatQ.zero_add _)
    have h1 := RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) (RatQ.mul_zero x)) (RatQ.add_zero RatQ.one)
    exact RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) h1) (RatQ.mul_one x)
  | add l r ihl ihr =>
    simp only [normalize, eval]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    exact RatQ.equiv_trans (polyEval_add _ _ x) (RatQ.add_congr ihl ihr)
  | sub l r ihl ihr =>
    simp only [normalize, eval]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    exact RatQ.equiv_trans (polyEval_sub _ _ x) (RatQ.sub_congr ihl ihr)
  | mul l r ihl ihr =>
    simp only [normalize, eval]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    exact RatQ.equiv_trans (polyEval_mul _ _ x) (RatQ.mul_congr ihl ihr)
  | pow b n ihb =>
    simp only [normalize, eval]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    exact RatQ.equiv_trans (polyEval_pow _ n x) (RatQ.pow_congr ihb n)

/-- Main soundness theorem: any accepted certificate proves `lhs(x) = rhs(x)` for every `x ∈ Q`. -/
theorem checkPolyIdentity_sound (lhs rhs : PolyExpr) (witness : Poly)
    (h : checkPolyIdentity lhs rhs witness = true) :
    ∀ x : RatQ, RatQ.Equiv (eval x lhs) (eval x rhs) := by
  unfold checkPolyIdentity at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hl⟩, hr⟩ := h
  intro x
  have h1 : RatQ.Equiv (eval x lhs) (polyEval witness x) := by
    rw [← hl]
    exact RatQ.equiv_symm (normalize_sound lhs x)
  have h2 : RatQ.Equiv (polyEval witness x) (eval x rhs) := by
    rw [← hr]
    exact normalize_sound rhs x
  exact RatQ.equiv_trans h1 h2

end RustMath.Cert
