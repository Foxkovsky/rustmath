/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for exact Gaussian rational arithmetic over Q(i) (`ComplexArithQ`).
  Proves:
    1. Conjugate product law:
         z * conj(z) = (|z|^2, 0)
    2. Multiplicativity of squared modulus (Brahmagupta-Fibonacci identity):
         |z * w|^2 = |z|^2 * |w|^2
    3. Division inverse law:
         div? z w = some q -> q * w = z
    4. Checker soundness:
         checkComplexArith e claimed = true -> evalComplex e = some v ∧ v ~ claimed
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Exact Gaussian rational `re + im * i` over `Q(i)`. -/
structure ComplexQ where
  re : RatQ
  im : RatQ
deriving DecidableEq, Repr

namespace ComplexQ

def zero : ComplexQ := ⟨RatQ.zero, RatQ.zero⟩
def one : ComplexQ := ⟨RatQ.one, RatQ.zero⟩

/-- Wire canonicality: both components are reduced canonical rationals. -/
def isCanonical (z : ComplexQ) : Bool :=
  z.re.isCanonical && z.im.isCanonical

/-- Mathematical equivalence in `Q(i)`. -/
def Equiv (z w : ComplexQ) : Prop :=
  RatQ.Equiv z.re w.re ∧ RatQ.Equiv z.im w.im

theorem equiv_refl (z : ComplexQ) : Equiv z z :=
  ⟨RatQ.equiv_refl z.re, RatQ.equiv_refl z.im⟩

theorem equiv_symm {z w : ComplexQ} (h : Equiv z w) : Equiv w z :=
  ⟨RatQ.equiv_symm h.1, RatQ.equiv_symm h.2⟩

theorem equiv_trans {a b c : ComplexQ} (h1 : Equiv a b) (h2 : Equiv b c) : Equiv a c :=
  ⟨RatQ.equiv_trans h1.1 h2.1, RatQ.equiv_trans h1.2 h2.2⟩

def add (z w : ComplexQ) : ComplexQ :=
  ⟨RatQ.add z.re w.re, RatQ.add z.im w.im⟩

def neg (z : ComplexQ) : ComplexQ :=
  ⟨RatQ.neg z.re, RatQ.neg z.im⟩

def sub (z w : ComplexQ) : ComplexQ :=
  ⟨RatQ.sub z.re w.re, RatQ.sub z.im w.im⟩

def conj (z : ComplexQ) : ComplexQ :=
  ⟨z.re, RatQ.neg z.im⟩

def mul (z w : ComplexQ) : ComplexQ :=
  ⟨RatQ.sub (RatQ.mul z.re w.re) (RatQ.mul z.im w.im),
   RatQ.add (RatQ.mul z.re w.im) (RatQ.mul z.im w.re)⟩

def normSq (z : ComplexQ) : RatQ :=
  RatQ.add (RatQ.mul z.re z.re) (RatQ.mul z.im z.im)

def pow (z : ComplexQ) : Nat → ComplexQ
  | 0 => one
  | n + 1 => mul (pow z n) z

/-- Exact rational division by a strictly positive rational denominator (`d.num > 0`). -/
def ratDivPos (a d : RatQ) (hd : d.num > 0) : RatQ :=
  let n : Int := a.num * (d.den : Int)
  let den : Nat := a.den * d.num.natAbs
  have hden_pos : den > 0 := Nat.mul_pos a.den_pos (by omega)
  RatQ.mkReduced n den hden_pos

private theorem ratDivPos_mul_cancel (a d : RatQ) (hd : d.num > 0) :
    RatQ.Equiv (RatQ.mul (ratDivPos a d hd) d) a := by
  have hraw : RatQ.Equiv (ratDivPos a d hd)
      ⟨a.num * (d.den : Int), a.den * d.num.natAbs,
        Nat.mul_pos a.den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  apply RatQ.equiv_trans (RatQ.mul_congr hraw (RatQ.equiv_refl d))
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw _ d)
  unfold RatQ.Equiv
  have hnat : ((d.num.natAbs : Nat) : Int) = d.num := by omega
  simp only [Int.natCast_mul, hnat]
  ac_rfl

private theorem rat_sub_self (a : RatQ) : RatQ.Equiv (RatQ.sub a a) RatQ.zero := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.add_equiv_raw a (RatQ.neg a))
  unfold RatQ.Equiv RatQ.neg RatQ.zero
  simp [Int.neg_mul, Int.add_right_neg]

private theorem rat_mul_comm (a b : RatQ) : RatQ.Equiv (RatQ.mul a b) (RatQ.mul b a) := by
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw a b)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.mul_equiv_raw b a))
  unfold RatQ.Equiv
  simp only [Int.natCast_mul]
  ac_rfl

private theorem rat_mul_neg_right (a b : RatQ) :
    RatQ.Equiv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw a (RatQ.neg b))
  apply RatQ.equiv_trans _ (RatQ.neg_congr (RatQ.equiv_symm (RatQ.mul_equiv_raw a b)))
  unfold RatQ.Equiv RatQ.neg
  simp [Int.mul_neg, Int.neg_mul]

private theorem rat_mul_neg_left (a b : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  apply RatQ.equiv_trans (rat_mul_comm (RatQ.neg a) b)
  apply RatQ.equiv_trans (rat_mul_neg_right b a)
  exact RatQ.neg_congr (rat_mul_comm b a)

private theorem rat_neg_neg (a : RatQ) : RatQ.Equiv (RatQ.neg (RatQ.neg a)) a := by
  unfold RatQ.Equiv RatQ.neg
  simp

private theorem rat_neg_add (a b : RatQ) :
    RatQ.Equiv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  apply RatQ.equiv_trans (RatQ.neg_congr (RatQ.add_equiv_raw a b))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_equiv_raw (RatQ.neg a) (RatQ.neg b)))
  unfold RatQ.Equiv RatQ.neg
  simp [Int.neg_add, Int.neg_mul]

private theorem rat_mul_add_left (a b c : RatQ) :
    RatQ.Equiv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl a) (RatQ.add_equiv_raw b c))
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw a _)
  have hr := RatQ.add_congr (RatQ.mul_equiv_raw a b) (RatQ.mul_equiv_raw a c)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hr)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_equiv_raw _ _))
  unfold RatQ.Equiv
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

private theorem rat_mul_add_right (a b c : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  apply RatQ.equiv_trans (rat_mul_comm _ c)
  apply RatQ.equiv_trans (rat_mul_add_left c a b)
  exact RatQ.add_congr (rat_mul_comm c a) (rat_mul_comm c b)

private theorem rat_mul_assoc (a b c : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_equiv_raw a b) (RatQ.equiv_refl c))
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw _ c)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.mul_congr (RatQ.equiv_refl a) (RatQ.mul_equiv_raw b c)))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.mul_equiv_raw a _))
  unfold RatQ.Equiv
  simp only [Int.natCast_mul]
  ac_rfl

private theorem rat_add_four_swap (a b c d : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.add a b) (RatQ.add c d))
      (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
  apply RatQ.equiv_trans (RatQ.add_assoc a b (RatQ.add c d))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_assoc a c (RatQ.add b d)))
  apply RatQ.add_congr (RatQ.equiv_refl a)
  apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc b c d))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_comm b c) (RatQ.equiv_refl d))
  exact RatQ.add_assoc c b d

private theorem rat_add_cancel_mid (a b c : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.add a (RatQ.neg b)) (RatQ.add b c)) (RatQ.add a c) := by
  apply RatQ.equiv_trans (RatQ.add_assoc a (RatQ.neg b) (RatQ.add b c))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl a) (RatQ.equiv_symm (RatQ.add_assoc (RatQ.neg b) b c)))
  have hzero : RatQ.Equiv (RatQ.add (RatQ.neg b) b) RatQ.zero := by
    apply RatQ.equiv_trans (RatQ.add_comm (RatQ.neg b) b)
    exact rat_sub_self b
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl a) (RatQ.add_congr hzero (RatQ.equiv_refl c)))
  exact RatQ.add_congr (RatQ.equiv_refl a) (RatQ.zero_add c)

private theorem rat_sub_sq_expand (x y : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.sub x y) (RatQ.sub x y))
      (RatQ.add (RatQ.add (RatQ.mul x x) (RatQ.mul y y))
        (RatQ.neg (RatQ.add (RatQ.mul x y) (RatQ.mul x y)))) := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (rat_mul_add_right x (RatQ.neg y) (RatQ.add x (RatQ.neg y)))
  have hl := rat_mul_add_left x x (RatQ.neg y)
  have hr := rat_mul_add_left (RatQ.neg y) x (RatQ.neg y)
  apply RatQ.equiv_trans (RatQ.add_congr hl hr)
  have h1 := rat_mul_neg_right x y
  have h2 : RatQ.Equiv (RatQ.mul (RatQ.neg y) x) (RatQ.neg (RatQ.mul x y)) := by
    apply RatQ.equiv_trans (rat_mul_neg_left y x)
    exact RatQ.neg_congr (rat_mul_comm y x)
  have h3 : RatQ.Equiv (RatQ.mul (RatQ.neg y) (RatQ.neg y)) (RatQ.mul y y) := by
    apply RatQ.equiv_trans (rat_mul_neg_right (RatQ.neg y) y)
    apply RatQ.equiv_trans (RatQ.neg_congr (rat_mul_neg_left y y))
    exact rat_neg_neg (RatQ.mul y y)
  apply RatQ.equiv_trans
    (RatQ.add_congr (RatQ.add_congr (RatQ.equiv_refl _) h1) (RatQ.add_congr h2 h3))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_comm _ _))
  apply RatQ.equiv_trans (rat_add_four_swap _ _ _ _)
  exact RatQ.add_congr (RatQ.equiv_refl _) (RatQ.equiv_symm (rat_neg_add _ _))

private theorem rat_add_sq_expand (x y : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.add x y) (RatQ.add x y))
      (RatQ.add (RatQ.add (RatQ.mul x x) (RatQ.mul y y))
        (RatQ.add (RatQ.mul x y) (RatQ.mul x y))) := by
  apply RatQ.equiv_trans (rat_mul_add_right x y (RatQ.add x y))
  have hl := rat_mul_add_left x x y
  have hr := rat_mul_add_left y x y
  apply RatQ.equiv_trans (RatQ.add_congr hl hr)
  have hcomm := rat_mul_comm y x
  apply RatQ.equiv_trans
    (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_congr hcomm (RatQ.equiv_refl _)))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_comm _ _))
  exact rat_add_four_swap _ _ _ _

/-- Conjugate product law: `z * conj(z) = (|z|^2, 0)`. -/
theorem mul_conj (z : ComplexQ) : Equiv (mul z (conj z)) ⟨normSq z, RatQ.zero⟩ := by
  constructor
  · unfold mul conj normSq RatQ.sub
    have h1 := rat_mul_neg_right z.im z.im
    have h2 := RatQ.neg_congr h1
    have h3 := RatQ.equiv_trans h2 (rat_neg_neg (RatQ.mul z.im z.im))
    exact RatQ.add_congr (RatQ.equiv_refl _) h3
  · unfold mul conj
    have h1 := rat_mul_neg_right z.re z.im
    have h2 := rat_mul_comm z.im z.re
    apply RatQ.equiv_trans (RatQ.add_congr h1 h2)
    apply RatQ.equiv_trans (RatQ.add_comm _ _)
    exact rat_sub_self (RatQ.mul z.re z.im)

private theorem rat_mul_pair_sq (a b c d : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.mul a b) (RatQ.mul c d))
      (RatQ.mul (RatQ.mul a c) (RatQ.mul b d)) := by
  apply RatQ.equiv_trans (rat_mul_assoc a b (RatQ.mul c d))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (rat_mul_assoc a c (RatQ.mul b d)))
  apply RatQ.mul_congr (RatQ.equiv_refl a)
  apply RatQ.equiv_trans (RatQ.equiv_symm (rat_mul_assoc b c d))
  apply RatQ.equiv_trans (RatQ.mul_congr (rat_mul_comm b c) (RatQ.equiv_refl d))
  exact rat_mul_assoc c b d

/-- Brahmagupta-Fibonacci identity: `|z * w|^2 = |z|^2 * |w|^2`. -/
theorem normSq_mul (z w : ComplexQ) :
    RatQ.Equiv (normSq (mul z w)) (RatQ.mul (normSq z) (normSq w)) := by
  unfold normSq mul
  let ac := RatQ.mul z.re w.re
  let bd := RatQ.mul z.im w.im
  let ad := RatQ.mul z.re w.im
  let bc := RatQ.mul z.im w.re
  have h1 := rat_sub_sq_expand ac bd
  have h2 := rat_add_sq_expand ad bc
  have hcross : RatQ.Equiv (RatQ.mul ac bd) (RatQ.mul ad bc) := by
    apply RatQ.equiv_trans (rat_mul_pair_sq z.re w.re z.im w.im)
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (rat_mul_comm w.re w.im))
    exact RatQ.equiv_symm (rat_mul_pair_sq z.re w.im z.im w.re)
  have hcross2 : RatQ.Equiv (RatQ.add (RatQ.mul ac bd) (RatQ.mul ac bd))
      (RatQ.add (RatQ.mul ad bc) (RatQ.mul ad bc)) :=
    RatQ.add_congr hcross hcross
  have h1' : RatQ.Equiv (RatQ.mul (RatQ.sub ac bd) (RatQ.sub ac bd))
      (RatQ.add (RatQ.add (RatQ.mul ac ac) (RatQ.mul bd bd))
        (RatQ.neg (RatQ.add (RatQ.mul ad bc) (RatQ.mul ad bc)))) :=
    RatQ.equiv_trans h1 (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.neg_congr hcross2))
  apply RatQ.equiv_trans (RatQ.add_congr h1' h2)
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_comm _ _))
  apply RatQ.equiv_trans (rat_add_cancel_mid _ _ _)
  -- Now match (ac^2 + bd^2) + (ad^2 + bc^2) with (a^2 + b^2)(c^2 + d^2)
  have rhs_exp : RatQ.Equiv
      (RatQ.mul (RatQ.add (RatQ.mul z.re z.re) (RatQ.mul z.im z.im))
        (RatQ.add (RatQ.mul w.re w.re) (RatQ.mul w.im w.im)))
      (RatQ.add
        (RatQ.add (RatQ.mul ac ac) (RatQ.mul ad ad))
        (RatQ.add (RatQ.mul bc bc) (RatQ.mul bd bd))) := by
    apply RatQ.equiv_trans (rat_mul_add_right _ _ _)
    have hl := rat_mul_add_left (RatQ.mul z.re z.re) (RatQ.mul w.re w.re) (RatQ.mul w.im w.im)
    have hr := rat_mul_add_left (RatQ.mul z.im z.im) (RatQ.mul w.re w.re) (RatQ.mul w.im w.im)
    apply RatQ.equiv_trans (RatQ.add_congr hl hr)
    exact RatQ.add_congr
      (RatQ.add_congr (RatQ.equiv_symm (rat_mul_pair_sq z.re w.re z.re w.re))
                      (RatQ.equiv_symm (rat_mul_pair_sq z.re w.im z.re w.im)))
      (RatQ.add_congr (RatQ.equiv_symm (rat_mul_pair_sq z.im w.re z.im w.re))
                      (RatQ.equiv_symm (rat_mul_pair_sq z.im w.im z.im w.im)))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm rhs_exp)
  apply RatQ.equiv_trans (rat_add_four_swap _ _ _ _)
  exact RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_comm _ _)

/-- Checked division `z / w` over `Q(i)`; returns `none` iff `|w|^2 = 0` (`w = 0`). -/
def div? (z w : ComplexQ) : Option ComplexQ :=
  let d := w.normSq
  if h : d.num > 0 then
    let prod := mul z (conj w)
    some ⟨ratDivPos prod.re d h, ratDivPos prod.im d h⟩
  else
    none

private theorem rat_divPos_mul_comm (x y d : RatQ) (hd : d.num > 0) :
    RatQ.Equiv (RatQ.mul (ratDivPos x d hd) y) (ratDivPos (RatQ.mul x y) d hd) := by
  have hx : RatQ.Equiv (ratDivPos x d hd)
      ⟨x.num * (d.den : Int), x.den * d.num.natAbs, Nat.mul_pos x.den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  have hxy : RatQ.Equiv (ratDivPos (RatQ.mul x y) d hd)
      ⟨(RatQ.mul x y).num * (d.den : Int), (RatQ.mul x y).den * d.num.natAbs,
        Nat.mul_pos (RatQ.mul x y).den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  apply RatQ.equiv_trans (RatQ.mul_congr hx (RatQ.equiv_refl y))
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw _ y)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hxy)
  have hmul_raw := RatQ.mul_equiv_raw x y
  unfold RatQ.Equiv at hmul_raw ⊢
  simp only [Int.natCast_mul] at hmul_raw ⊢
  calc x.num * (d.den : Int) * y.num * ((RatQ.mul x y).den * (d.num.natAbs : Int))
      = (x.num * y.num * (RatQ.mul x y).den) * ((d.den : Int) * (d.num.natAbs : Int)) := by ac_rfl
    _ = ((RatQ.mul x y).num * ((x.den : Int) * (y.den : Int))) * ((d.den : Int) * (d.num.natAbs : Int)) := by
          rw [← hmul_raw]
    _ = (RatQ.mul x y).num * (d.den : Int) * ((x.den : Int) * (d.num.natAbs : Int) * (y.den : Int)) := by ac_rfl

private theorem rat_divPos_add (x y d : RatQ) (hd : d.num > 0) :
    RatQ.Equiv (RatQ.add (ratDivPos x d hd) (ratDivPos y d hd)) (ratDivPos (RatQ.add x y) d hd) := by
  have hx : RatQ.Equiv (ratDivPos x d hd)
      ⟨x.num * (d.den : Int), x.den * d.num.natAbs, Nat.mul_pos x.den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  have hy : RatQ.Equiv (ratDivPos y d hd)
      ⟨y.num * (d.den : Int), y.den * d.num.natAbs, Nat.mul_pos y.den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  have hxy : RatQ.Equiv (ratDivPos (RatQ.add x y) d hd)
      ⟨(RatQ.add x y).num * (d.den : Int), (RatQ.add x y).den * d.num.natAbs,
        Nat.mul_pos (RatQ.add x y).den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  apply RatQ.equiv_trans (RatQ.add_congr hx hy)
  apply RatQ.equiv_trans (RatQ.add_equiv_raw _ _)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hxy)
  have hadd_raw := RatQ.add_equiv_raw x y
  unfold RatQ.Equiv at hadd_raw ⊢
  simp only [Int.natCast_mul, Int.add_mul] at hadd_raw ⊢
  calc x.num * (d.den : Int) * ((y.den : Int) * (d.num.natAbs : Int)) * ((RatQ.add x y).den * (d.num.natAbs : Int))
      + y.num * (d.den : Int) * ((x.den : Int) * (d.num.natAbs : Int)) * ((RatQ.add x y).den * (d.num.natAbs : Int))
      = ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (RatQ.add x y).den) *
          ((d.den : Int) * (d.num.natAbs : Int) * (d.num.natAbs : Int)) := by
            rw [Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl
    _ = ((RatQ.add x y).num * ((x.den : Int) * (y.den : Int))) *
          ((d.den : Int) * (d.num.natAbs : Int) * (d.num.natAbs : Int)) := by
            rw [Int.add_mul, ← hadd_raw]
    _ = (RatQ.add x y).num * (d.den : Int) *
          ((x.den : Int) * (d.num.natAbs : Int) * ((y.den : Int) * (d.num.natAbs : Int))) := by ac_rfl

private theorem rat_divPos_sub (x y d : RatQ) (hd : d.num > 0) :
    RatQ.Equiv (RatQ.sub (ratDivPos x d hd) (ratDivPos y d hd)) (ratDivPos (RatQ.sub x y) d hd) := by
  unfold RatQ.sub
  have hneg : RatQ.Equiv (RatQ.neg (ratDivPos y d hd)) (ratDivPos (RatQ.neg y) d hd) := by
    have hy : RatQ.Equiv (ratDivPos y d hd)
        ⟨y.num * (d.den : Int), y.den * d.num.natAbs, Nat.mul_pos y.den_pos (by omega)⟩ :=
      RatQ.mkReduced_equiv _ _ _
    have hny : RatQ.Equiv (ratDivPos (RatQ.neg y) d hd)
        ⟨(-y.num) * (d.den : Int), y.den * d.num.natAbs, Nat.mul_pos y.den_pos (by omega)⟩ :=
      RatQ.mkReduced_equiv _ _ _
    apply RatQ.equiv_trans (RatQ.neg_congr hy)
    apply RatQ.equiv_trans _ (RatQ.equiv_symm hny)
    unfold RatQ.Equiv RatQ.neg
    simp [Int.neg_mul]
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) hneg)
  exact rat_divPos_add x (RatQ.neg y) d hd

private theorem ratDivPos_congr {a b d : RatQ} (h : RatQ.Equiv a b) (hd : d.num > 0) :
    RatQ.Equiv (ratDivPos a d hd) (ratDivPos b d hd) := by
  have ha : RatQ.Equiv (ratDivPos a d hd)
      ⟨a.num * (d.den : Int), a.den * d.num.natAbs, Nat.mul_pos a.den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  have hb : RatQ.Equiv (ratDivPos b d hd)
      ⟨b.num * (d.den : Int), b.den * d.num.natAbs, Nat.mul_pos b.den_pos (by omega)⟩ :=
    RatQ.mkReduced_equiv _ _ _
  apply RatQ.equiv_trans ha
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hb)
  unfold RatQ.Equiv at h ⊢
  simp only [Int.natCast_mul]
  calc a.num * (d.den : Int) * ((b.den : Int) * (d.num.natAbs : Int))
      = (a.num * (b.den : Int)) * ((d.den : Int) * (d.num.natAbs : Int)) := by ac_rfl
    _ = (b.num * (a.den : Int)) * ((d.den : Int) * (d.num.natAbs : Int)) := by rw [h]
    _ = b.num * (d.den : Int) * ((a.den : Int) * (d.num.natAbs : Int)) := by ac_rfl

private theorem ratDivPos_mul_right_cancel (a d : RatQ) (hd : d.num > 0) :
    RatQ.Equiv (ratDivPos (RatQ.mul a d) d hd) a := by
  apply RatQ.equiv_trans (RatQ.equiv_symm (rat_divPos_mul_comm a d d hd))
  exact ratDivPos_mul_cancel a d hd

private theorem mul_conj_right_factor (z w : ComplexQ) :
    Equiv (mul (mul z (conj w)) w) ⟨RatQ.mul z.re w.normSq, RatQ.mul z.im w.normSq⟩ := by
  constructor
  · -- Re((z * conj w) * w) = (ac + bd)c - (bc - ad)d = a(c^2 + d^2)
    unfold mul conj normSq RatQ.sub
    have hbn := rat_mul_neg_right z.im w.im
    have hnn := RatQ.equiv_trans (RatQ.neg_congr hbn) (rat_neg_neg (RatQ.mul z.im w.im))
    have han := rat_mul_neg_right z.re w.im
    have hre : RatQ.Equiv
        (RatQ.add (RatQ.mul z.re w.re) (RatQ.neg (RatQ.mul z.im (RatQ.neg w.im))))
        (RatQ.add (RatQ.mul z.re w.re) (RatQ.mul z.im w.im)) :=
      RatQ.add_congr (RatQ.equiv_refl _) hnn
    have him : RatQ.Equiv
        (RatQ.add (RatQ.mul z.re (RatQ.neg w.im)) (RatQ.mul z.im w.re))
        (RatQ.add (RatQ.neg (RatQ.mul z.re w.im)) (RatQ.mul z.im w.re)) :=
      RatQ.add_congr han (RatQ.equiv_refl _)
    apply RatQ.equiv_trans (RatQ.add_congr
      (RatQ.mul_congr hre (RatQ.equiv_refl w.re))
      (RatQ.neg_congr (RatQ.mul_congr him (RatQ.equiv_refl w.im))))
    have hleft := rat_mul_add_right (RatQ.mul z.re w.re) (RatQ.mul z.im w.im) w.re
    have hright : RatQ.Equiv
        (RatQ.neg (RatQ.mul (RatQ.add (RatQ.neg (RatQ.mul z.re w.im)) (RatQ.mul z.im w.re)) w.im))
        (RatQ.add (RatQ.mul (RatQ.mul z.re w.im) w.im) (RatQ.neg (RatQ.mul (RatQ.mul z.im w.re) w.im))) := by
      apply RatQ.equiv_trans (RatQ.neg_congr (rat_mul_add_right _ _ w.im))
      apply RatQ.equiv_trans (rat_neg_add _ _)
      apply RatQ.add_congr _ (RatQ.equiv_refl _)
      apply RatQ.equiv_trans (RatQ.neg_congr (rat_mul_neg_left _ w.im))
      exact rat_neg_neg _
    apply RatQ.equiv_trans (RatQ.add_congr hleft hright)
    have hmid : RatQ.Equiv (RatQ.mul (RatQ.mul z.im w.im) w.re) (RatQ.mul (RatQ.mul z.im w.re) w.im) := by
      apply RatQ.equiv_trans (rat_mul_assoc z.im w.im w.re)
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl z.im) (rat_mul_comm w.im w.re))
      exact RatQ.equiv_symm (rat_mul_assoc z.im w.re w.im)
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_congr (RatQ.equiv_refl _) hmid) (RatQ.equiv_refl _))
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_comm _ _))
    apply RatQ.equiv_trans (RatQ.add_comm _ _)
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_comm _ _) (RatQ.add_comm _ _))
    apply RatQ.equiv_trans (rat_add_cancel_mid _ _ _)
    apply RatQ.equiv_trans (RatQ.add_comm _ _)
    apply RatQ.equiv_trans _ (RatQ.equiv_symm (rat_mul_add_left z.re _ _))
    exact RatQ.add_congr (rat_mul_assoc z.re w.re w.re) (rat_mul_assoc z.re w.im w.im)
  · -- Im((z * conj w) * w) = (ac + bd)d + (bc - ad)c = b(c^2 + d^2)
    unfold mul conj normSq RatQ.sub
    have hbn := rat_mul_neg_right z.im w.im
    have hnn := RatQ.equiv_trans (RatQ.neg_congr hbn) (rat_neg_neg (RatQ.mul z.im w.im))
    have han := rat_mul_neg_right z.re w.im
    have hre : RatQ.Equiv
        (RatQ.add (RatQ.mul z.re w.re) (RatQ.neg (RatQ.mul z.im (RatQ.neg w.im))))
        (RatQ.add (RatQ.mul z.re w.re) (RatQ.mul z.im w.im)) :=
      RatQ.add_congr (RatQ.equiv_refl _) hnn
    have him : RatQ.Equiv
        (RatQ.add (RatQ.mul z.re (RatQ.neg w.im)) (RatQ.mul z.im w.re))
        (RatQ.add (RatQ.neg (RatQ.mul z.re w.im)) (RatQ.mul z.im w.re)) :=
      RatQ.add_congr han (RatQ.equiv_refl _)
    apply RatQ.equiv_trans (RatQ.add_congr
      (RatQ.mul_congr hre (RatQ.equiv_refl w.im))
      (RatQ.mul_congr him (RatQ.equiv_refl w.re)))
    have hleft := rat_mul_add_right (RatQ.mul z.re w.re) (RatQ.mul z.im w.im) w.im
    have hright : RatQ.Equiv
        (RatQ.mul (RatQ.add (RatQ.neg (RatQ.mul z.re w.im)) (RatQ.mul z.im w.re)) w.re)
        (RatQ.add (RatQ.neg (RatQ.mul (RatQ.mul z.re w.im) w.re)) (RatQ.mul (RatQ.mul z.im w.re) w.re)) := by
      apply RatQ.equiv_trans (rat_mul_add_right _ _ w.re)
      exact RatQ.add_congr (rat_mul_neg_left _ w.re) (RatQ.equiv_refl _)
    apply RatQ.equiv_trans (RatQ.add_congr hleft hright)
    have hmid : RatQ.Equiv (RatQ.mul (RatQ.mul z.re w.re) w.im) (RatQ.mul (RatQ.mul z.re w.im) w.re) := by
      apply RatQ.equiv_trans (rat_mul_assoc z.re w.re w.im)
      apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl z.re) (rat_mul_comm w.re w.im))
      exact RatQ.equiv_symm (rat_mul_assoc z.re w.im w.re)
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_congr hmid (RatQ.equiv_refl _)) (RatQ.equiv_refl _))
    apply RatQ.equiv_trans (RatQ.add_comm _ _)
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_comm _ _) (RatQ.equiv_refl _))
    have hcancel := rat_add_cancel_mid
      (RatQ.mul (RatQ.mul z.im w.re) w.re)
      (RatQ.mul (RatQ.mul z.re w.im) w.re)
      (RatQ.mul (RatQ.mul z.im w.im) w.im)
    apply RatQ.equiv_trans hcancel
    apply RatQ.equiv_trans _ (RatQ.equiv_symm (rat_mul_add_left z.im (RatQ.mul w.re w.re) (RatQ.mul w.im w.im)))
    exact RatQ.add_congr (rat_mul_assoc z.im w.re w.re) (rat_mul_assoc z.im w.im w.im)

/-- Division inverse soundness: whenever `div? z w = some q`, `q * w = z` in `Q(i)`. -/
theorem div_mul_cancel {z w q : ComplexQ} (h : div? z w = some q) :
    Equiv (mul q w) z := by
  unfold div? at h
  dsimp only at h
  split at h
  · rename_i hd
    injection h with hq
    subst hq
    have hfac := mul_conj_right_factor z w
    constructor
    · -- Re(q * w) = ratDivPos (Re((z * conj w) * w)) d = z.re
      unfold mul
      apply RatQ.equiv_trans (RatQ.sub_congr
        (rat_divPos_mul_comm (mul z (conj w)).re w.re w.normSq hd)
        (rat_divPos_mul_comm (mul z (conj w)).im w.im w.normSq hd))
      apply RatQ.equiv_trans (rat_divPos_sub _ _ w.normSq hd)
      apply RatQ.equiv_trans (ratDivPos_congr hfac.1 hd)
      exact ratDivPos_mul_right_cancel z.re w.normSq hd
    · -- Im(q * w) = ratDivPos (Im((z * conj w) * w)) d = z.im
      unfold mul
      apply RatQ.equiv_trans (RatQ.add_congr
        (rat_divPos_mul_comm (mul z (conj w)).re w.im w.normSq hd)
        (rat_divPos_mul_comm (mul z (conj w)).im w.re w.normSq hd))
      apply RatQ.equiv_trans (rat_divPos_add _ _ w.normSq hd)
      apply RatQ.equiv_trans (ratDivPos_congr hfac.2 hd)
      exact ratDivPos_mul_right_cancel z.im w.normSq hd
  · simp at h

end ComplexQ

/-- Gaussian rational arithmetic AST for `ComplexArithQ` certificates. -/
inductive ComplexExpr where
  | const (z : ComplexQ)
  | add (l r : ComplexExpr)
  | sub (l r : ComplexExpr)
  | mul (l r : ComplexExpr)
  | neg (x : ComplexExpr)
  | conj (x : ComplexExpr)
  | div (l r : ComplexExpr)
  | pow (base : ComplexExpr) (exp : Nat)
deriving DecidableEq, Repr

/-- Checks that every embedded constant in `ComplexExpr` is in canonical wire form. -/
def ComplexExpr.allCanonical : ComplexExpr → Bool
  | .const z => z.isCanonical
  | .add l r | .sub l r | .mul l r | .div l r => l.allCanonical && r.allCanonical
  | .neg x | .conj x | .pow x _ => x.allCanonical

/-- Exact checked evaluator in `Q(i)`; fails closed (`none`) on any division by `0`. -/
def evalComplex : ComplexExpr → Option ComplexQ
  | .const z => some z
  | .add l r => do return ComplexQ.add (← evalComplex l) (← evalComplex r)
  | .sub l r => do return ComplexQ.sub (← evalComplex l) (← evalComplex r)
  | .mul l r => do return ComplexQ.mul (← evalComplex l) (← evalComplex r)
  | .neg x => do return ComplexQ.neg (← evalComplex x)
  | .conj x => do return ComplexQ.conj (← evalComplex x)
  | .div l r => do ComplexQ.div? (← evalComplex l) (← evalComplex r)
  | .pow b n => do return ComplexQ.pow (← evalComplex b) n

/-- Executable Micro-TCB checker for exact Gaussian rational arithmetic (`ComplexArithQ`). -/
def checkComplexArith (expr : ComplexExpr) (claimed : ComplexQ) : Bool :=
  if !expr.allCanonical || !claimed.isCanonical then
    false
  else
    match evalComplex expr with
    | some val =>
        (RatQ.sub val.re claimed.re).isZero && (RatQ.sub val.im claimed.im).isZero
    | none => false

private theorem rat_equiv_of_sub_zero {a b : RatQ} (h : (RatQ.sub a b).isZero = true) :
    RatQ.Equiv a b := by
  have hraw := RatQ.add_equiv_raw a (RatQ.neg b)
  unfold RatQ.sub at h
  unfold RatQ.isZero at h
  have hnum : (RatQ.add a (RatQ.neg b)).num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv at hraw ⊢
  rw [hnum] at hraw
  unfold RatQ.neg at hraw
  simp only [Int.zero_mul, Int.neg_mul] at hraw
  have hd_pos : ((RatQ.add a (RatQ.neg b)).den : Int) ≠ 0 := by
    have := (RatQ.add a (RatQ.neg b)).den_pos
    omega
  have hsum_zero : a.num * (b.den : Int) + -(b.num * (a.den : Int)) = 0 := by
    have hmul : (a.num * (b.den : Int) + -(b.num * (a.den : Int))) *
        ((RatQ.add a (RatQ.neg b)).den : Int) = 0 := hraw.symm
    cases Int.mul_eq_zero.mp hmul with
    | inl hz => exact hz
    | inr hdn => exact absurd hdn hd_pos
  omega

/-- Main soundness theorem: accepted `ComplexArithQ` certificates evaluate without
    division-by-zero to a value mathematically equal to `claimed` in `Q(i)`. -/
theorem checkComplexArith_sound (expr : ComplexExpr) (claimed : ComplexQ)
    (h : checkComplexArith expr claimed = true) :
    expr.allCanonical = true ∧ claimed.isCanonical = true ∧
      ∃ val, evalComplex expr = some val ∧ ComplexQ.Equiv val claimed := by
  unfold checkComplexArith at h
  by_cases hcan : expr.allCanonical = true ∧ claimed.isCanonical = true
  · rcases hcan with ⟨he, hc⟩
    simp only [he, hc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    cases heval : evalComplex expr with
    | none => simp [heval] at h
    | some val =>
      simp only [heval, Bool.and_eq_true] at h
      exact ⟨he, hc, val, rfl, rat_equiv_of_sub_zero h.1, rat_equiv_of_sub_zero h.2⟩
  · have hbad : (!expr.allCanonical || !claimed.isCanonical) = true := by
      cases h1 : expr.allCanonical <;> cases h2 : claimed.isCanonical <;> simp_all
    simp [hbad] at h

end RustMath.Cert

#print axioms RustMath.Cert.ComplexQ.mul_conj
#print axioms RustMath.Cert.ComplexQ.normSq_mul
#print axioms RustMath.Cert.ComplexQ.div_mul_cancel
#print axioms RustMath.Cert.checkComplexArith_sound
