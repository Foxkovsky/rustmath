/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Formal soundness proofs for 2x2 matrix determinant & row-operation laws over Q:
    1. Multiplicativity (Cauchy-Binet for 2x2):
         det(A * B) ~ det(A) * det(B)
    2. Elementary row operations:
         - Row swap flips sign:       det(rowSwap A) ~ -det(A)
         - Row scaling multiplies:    det(rowScale1 c A) ~ c * det(A)
         - Row addition preserves:    det(rowAdd21 c A) ~ det(A)
    3. Classical adjugate identity (Cramer / inverse foundation):
         A * adj(A) ~ det(A) * I_2
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- 2x2 matrix over exact rationals `RatQ`. -/
structure Mat2Q where
  a11 : RatQ
  a12 : RatQ
  a21 : RatQ
  a22 : RatQ
deriving DecidableEq, Repr

namespace Mat2Q

/-- Componentwise rational equivalence on 2x2 matrices. -/
def Equiv (A B : Mat2Q) : Prop :=
  RatQ.Equiv A.a11 B.a11 ∧ RatQ.Equiv A.a12 B.a12 ∧
  RatQ.Equiv A.a21 B.a21 ∧ RatQ.Equiv A.a22 B.a22

/-- 2x2 determinant `a11 * a22 - a12 * a21`. -/
def det (A : Mat2Q) : RatQ :=
  RatQ.sub (RatQ.mul A.a11 A.a22) (RatQ.mul A.a12 A.a21)

/-- 2x2 matrix product `A * B`. -/
def mul (A B : Mat2Q) : Mat2Q :=
  ⟨ RatQ.add (RatQ.mul A.a11 B.a11) (RatQ.mul A.a12 B.a21),
    RatQ.add (RatQ.mul A.a11 B.a12) (RatQ.mul A.a12 B.a22),
    RatQ.add (RatQ.mul A.a21 B.a11) (RatQ.mul A.a22 B.a21),
    RatQ.add (RatQ.mul A.a21 B.a12) (RatQ.mul A.a22 B.a22) ⟩

/-- Classical adjugate `adj(A) = [[a22, -a12], [-a21, a11]]`. -/
def adj (A : Mat2Q) : Mat2Q :=
  ⟨A.a22, RatQ.neg A.a12, RatQ.neg A.a21, A.a11⟩

/-- Scalar multiple of the 2x2 identity `c * I_2`. -/
def scalarI (c : RatQ) : Mat2Q :=
  ⟨c, RatQ.zero, RatQ.zero, c⟩

/-- Elementary row swap `R1 <-> R2`. -/
def rowSwap (A : Mat2Q) : Mat2Q :=
  ⟨A.a21, A.a22, A.a11, A.a12⟩

/-- Elementary row scaling `R1 <- c * R1`. -/
def rowScale1 (c : RatQ) (A : Mat2Q) : Mat2Q :=
  ⟨RatQ.mul c A.a11, RatQ.mul c A.a12, A.a21, A.a22⟩

/-- Elementary row addition `R2 <- R2 + c * R1`. -/
def rowAdd21 (c : RatQ) (A : Mat2Q) : Mat2Q :=
  ⟨A.a11, A.a12,
   RatQ.add A.a21 (RatQ.mul c A.a11),
   RatQ.add A.a22 (RatQ.mul c A.a12)⟩

private theorem rat_mul_comm (x y : RatQ) : RatQ.Equiv (RatQ.mul x y) (RatQ.mul y x) := by
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw x y)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.mul_equiv_raw y x))
  unfold RatQ.Equiv; simp only [Int.natCast_mul]; ac_rfl

private theorem rat_mul_assoc (x y z : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.mul x y) z) (RatQ.mul x (RatQ.mul y z)) := by
  apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_equiv_raw x y) (RatQ.equiv_refl z))
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw _ z)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.mul_congr (RatQ.equiv_refl x) (RatQ.mul_equiv_raw y z)))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.mul_equiv_raw x _))
  unfold RatQ.Equiv; simp only [Int.natCast_mul]; ac_rfl

private theorem rat_neg_add (x y : RatQ) :
    RatQ.Equiv (RatQ.neg (RatQ.add x y)) (RatQ.add (RatQ.neg x) (RatQ.neg y)) := by
  apply RatQ.equiv_trans (RatQ.neg_congr (RatQ.add_equiv_raw x y))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_equiv_raw (RatQ.neg x) (RatQ.neg y)))
  unfold RatQ.Equiv RatQ.neg; simp [Int.neg_add, Int.neg_mul]

private theorem rat_neg_neg (x : RatQ) : RatQ.Equiv (RatQ.neg (RatQ.neg x)) x := by
  unfold RatQ.Equiv RatQ.neg; simp

private theorem rat_mul_neg_right (x y : RatQ) :
    RatQ.Equiv (RatQ.mul x (RatQ.neg y)) (RatQ.neg (RatQ.mul x y)) := by
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw x (RatQ.neg y))
  apply RatQ.equiv_trans _ (RatQ.neg_congr (RatQ.equiv_symm (RatQ.mul_equiv_raw x y)))
  unfold RatQ.Equiv RatQ.neg; simp [Int.mul_neg, Int.neg_mul]

private theorem rat_mul_neg_left (x y : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.neg x) y) (RatQ.neg (RatQ.mul x y)) := by
  apply RatQ.equiv_trans (rat_mul_comm (RatQ.neg x) y)
  apply RatQ.equiv_trans (rat_mul_neg_right y x)
  exact RatQ.neg_congr (rat_mul_comm y x)

private theorem rat_sub_self (x : RatQ) : RatQ.Equiv (RatQ.sub x x) RatQ.zero := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.add_equiv_raw x (RatQ.neg x))
  unfold RatQ.Equiv RatQ.neg RatQ.zero
  simp [Int.neg_mul, Int.add_right_neg]

private theorem rat_add_zero_right (x : RatQ) : RatQ.Equiv (RatQ.add x RatQ.zero) x := by
  apply RatQ.equiv_trans (RatQ.add_equiv_raw x RatQ.zero)
  unfold RatQ.Equiv RatQ.zero; simp

private theorem rat_mul_add_left (x y z : RatQ) :
    RatQ.Equiv (RatQ.mul x (RatQ.add y z)) (RatQ.add (RatQ.mul x y) (RatQ.mul x z)) := by
  apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl x) (RatQ.add_equiv_raw y z))
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw x _)
  have hr := RatQ.add_congr (RatQ.mul_equiv_raw x y) (RatQ.mul_equiv_raw x z)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hr)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_equiv_raw _ _))
  unfold RatQ.Equiv; simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

private theorem rat_mul_add_right (x y z : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.add x y) z) (RatQ.add (RatQ.mul x z) (RatQ.mul y z)) := by
  apply RatQ.equiv_trans (rat_mul_comm _ z)
  apply RatQ.equiv_trans (rat_mul_add_left z x y)
  exact RatQ.add_congr (rat_mul_comm z x) (rat_mul_comm z y)

private theorem rat_mul_sub_left (x y z : RatQ) :
    RatQ.Equiv (RatQ.mul x (RatQ.sub y z)) (RatQ.sub (RatQ.mul x y) (RatQ.mul x z)) := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (rat_mul_add_left x y (RatQ.neg z))
  exact RatQ.add_congr (RatQ.equiv_refl _) (rat_mul_neg_right x z)

private theorem rat_mul_sub_right (x y z : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.sub x y) z) (RatQ.sub (RatQ.mul x z) (RatQ.mul y z)) := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (rat_mul_add_right x (RatQ.neg y) z)
  exact RatQ.add_congr (RatQ.equiv_refl _) (rat_mul_neg_left y z)

private theorem rat_sub_congr {a b c d : RatQ} (h1 : RatQ.Equiv a b) (h2 : RatQ.Equiv c d) :
    RatQ.Equiv (RatQ.sub a c) (RatQ.sub b d) :=
  RatQ.add_congr h1 (RatQ.neg_congr h2)

/-- 1a. Elementary row swap flips determinant sign: `det(rowSwap A) ~ -det(A)`. -/
theorem det_rowSwap (A : Mat2Q) :
    RatQ.Equiv (det (rowSwap A)) (RatQ.neg (det A)) := by
  unfold det rowSwap RatQ.sub
  dsimp only
  have h1 : RatQ.Equiv (RatQ.mul A.a21 A.a12) (RatQ.mul A.a12 A.a21) := rat_mul_comm _ _
  have h2 : RatQ.Equiv (RatQ.mul A.a22 A.a11) (RatQ.mul A.a11 A.a22) := rat_mul_comm _ _
  apply RatQ.equiv_trans (RatQ.add_congr h1 (RatQ.neg_congr h2))
  apply RatQ.equiv_trans (RatQ.add_comm _ _)
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.equiv_symm (rat_neg_neg _)))
  exact RatQ.equiv_symm (rat_neg_add _ _)

/-- 1b. Elementary row scaling multiplies determinant: `det(rowScale1 c A) ~ c * det(A)`. -/
theorem det_rowScale1 (c : RatQ) (A : Mat2Q) :
    RatQ.Equiv (det (rowScale1 c A)) (RatQ.mul c (det A)) := by
  unfold det rowScale1
  dsimp only
  apply RatQ.equiv_trans (rat_sub_congr (rat_mul_assoc c A.a11 A.a22) (rat_mul_assoc c A.a12 A.a21))
  exact RatQ.equiv_symm (rat_mul_sub_left c (RatQ.mul A.a11 A.a22) (RatQ.mul A.a12 A.a21))

/-- 1c. Elementary row addition preserves determinant: `det(rowAdd21 c A) ~ det(A)`. -/
theorem det_rowAdd21 (c : RatQ) (A : Mat2Q) :
    RatQ.Equiv (det (rowAdd21 c A)) (det A) := by
  unfold det rowAdd21 RatQ.sub
  dsimp only
  have hl := rat_mul_add_left A.a11 A.a22 (RatQ.mul c A.a12)
  have hr := rat_mul_add_left A.a12 A.a21 (RatQ.mul c A.a11)
  apply RatQ.equiv_trans (RatQ.add_congr hl (RatQ.neg_congr hr))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (rat_neg_add _ _))
  -- Rearrange `(p + t) + (-q + -t')` into `(p + -q) + (t + -t')`
  have hswap : ∀ u v w z : RatQ,
      RatQ.Equiv (RatQ.add (RatQ.add u v) (RatQ.add w z))
        (RatQ.add (RatQ.add u w) (RatQ.add v z)) := by
    intro u v w z
    apply RatQ.equiv_trans (RatQ.add_assoc u v (RatQ.add w z))
    apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_assoc u w (RatQ.add v z)))
    apply RatQ.add_congr (RatQ.equiv_refl u)
    apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc v w z))
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_comm v w) (RatQ.equiv_refl z))
    exact RatQ.add_assoc w v z
  apply RatQ.equiv_trans (hswap _ _ _ _)
  have hcancel_eq : RatQ.Equiv (RatQ.mul A.a11 (RatQ.mul c A.a12))
      (RatQ.mul A.a12 (RatQ.mul c A.a11)) := by
    apply RatQ.equiv_trans (RatQ.equiv_symm (rat_mul_assoc A.a11 c A.a12))
    apply RatQ.equiv_trans (rat_mul_comm (RatQ.mul A.a11 c) A.a12)
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl A.a12) (rat_mul_comm A.a11 c))
    exact RatQ.equiv_refl _
  have hzero : RatQ.Equiv
      (RatQ.add (RatQ.mul A.a11 (RatQ.mul c A.a12))
        (RatQ.neg (RatQ.mul A.a12 (RatQ.mul c A.a11))))
      RatQ.zero := by
    apply RatQ.equiv_trans (RatQ.add_congr hcancel_eq (RatQ.equiv_refl _))
    exact rat_sub_self _
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) hzero)
  exact rat_add_zero_right _

/-- 2. Adjugate identity: `A * adj(A) ~ det(A) * I_2`. -/
theorem mul_adj_eq_det_I (A : Mat2Q) :
    Equiv (mul A (adj A)) (scalarI (det A)) := by
  unfold Equiv mul adj scalarI det RatQ.sub
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1,1): a11*a22 + a12*(-a21) ~ a11*a22 - a12*a21
    exact RatQ.add_congr (RatQ.equiv_refl _) (rat_mul_neg_right A.a12 A.a21)
  · -- (1,2): a11*(-a12) + a12*a11 ~ 0
    apply RatQ.equiv_trans (RatQ.add_congr (rat_mul_neg_right A.a11 A.a12) (rat_mul_comm A.a12 A.a11))
    apply RatQ.equiv_trans (RatQ.add_comm _ _)
    exact rat_sub_self (RatQ.mul A.a11 A.a12)
  · -- (2,1): a21*a22 + a22*(-a21) ~ 0
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (rat_mul_neg_right A.a22 A.a21))
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.neg_congr (rat_mul_comm A.a22 A.a21)))
    exact rat_sub_self (RatQ.mul A.a21 A.a22)
  · -- (2,2): a21*(-a12) + a22*a11 ~ a11*a22 - a12*a21
    apply RatQ.equiv_trans (RatQ.add_congr (rat_mul_neg_right A.a21 A.a12) (rat_mul_comm A.a22 A.a11))
    apply RatQ.equiv_trans (RatQ.add_comm _ _)
    exact RatQ.add_congr (RatQ.equiv_refl _) (RatQ.neg_congr (rat_mul_comm A.a21 A.a12))

/-- 3. Determinant multiplicativity (2x2 Cauchy-Binet): `det(A * B) ~ det(A) * det(B)`. -/
theorem det_mul (A B : Mat2Q) :
    RatQ.Equiv (det (mul A B)) (RatQ.mul (det A) (det B)) := by
  -- Use cross-multiplication via `RatQ.add_equiv_raw` and `RatQ.mul_equiv_raw` reduced to ring algebra.
  -- Prove algebraically in 4-term expansion matching the two sides directly.
  have h4 : ∀ a b c d : RatQ,
      RatQ.Equiv (RatQ.mul (RatQ.add a b) (RatQ.add c d))
        (RatQ.add (RatQ.add (RatQ.mul a c) (RatQ.mul a d))
          (RatQ.add (RatQ.mul b c) (RatQ.mul b d))) := by
    intro a b c d
    apply RatQ.equiv_trans (rat_mul_add_right a b (RatQ.add c d))
    exact RatQ.add_congr (rat_mul_add_left a c d) (rat_mul_add_left b c d)
  have h4sub : ∀ a b c d : RatQ,
      RatQ.Equiv (RatQ.mul (RatQ.sub a b) (RatQ.sub c d))
        (RatQ.add (RatQ.add (RatQ.mul a c) (RatQ.neg (RatQ.mul a d)))
          (RatQ.add (RatQ.neg (RatQ.mul b c)) (RatQ.mul b d))) := by
    intro a b c d
    apply RatQ.equiv_trans (rat_mul_sub_right a b (RatQ.sub c d))
    unfold RatQ.sub
    apply RatQ.equiv_trans (RatQ.add_congr (rat_mul_sub_left a c d) (RatQ.neg_congr (rat_mul_sub_left b c d)))
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (rat_neg_add _ _))
    exact RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_congr (RatQ.equiv_refl _) (rat_neg_neg _))
  have hprod4 : ∀ p q r s : RatQ,
      RatQ.Equiv (RatQ.mul (RatQ.mul p q) (RatQ.mul r s))
        (RatQ.mul (RatQ.mul p r) (RatQ.mul q s)) := by
    intro p q r s
    apply RatQ.equiv_trans (rat_mul_assoc p q (RatQ.mul r s))
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl p) (RatQ.equiv_symm (rat_mul_assoc q r s)))
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl p) (RatQ.mul_congr (rat_mul_comm q r) (RatQ.equiv_refl s)))
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl p) (rat_mul_assoc r q s))
    exact RatQ.equiv_symm (rat_mul_assoc p r (RatQ.mul q s))
  have hswap : ∀ u v w z : RatQ,
      RatQ.Equiv (RatQ.add (RatQ.add u v) (RatQ.add w z))
        (RatQ.add (RatQ.add u w) (RatQ.add v z)) := by
    intro u v w z
    apply RatQ.equiv_trans (RatQ.add_assoc u v (RatQ.add w z))
    apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_assoc u w (RatQ.add v z)))
    apply RatQ.add_congr (RatQ.equiv_refl u)
    apply RatQ.equiv_trans (RatQ.equiv_symm (RatQ.add_assoc v w z))
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_comm v w) (RatQ.equiv_refl z))
    exact RatQ.add_assoc w v z
  unfold det mul
  dsimp only
  -- Expand LHS = (t11 + t12) - (s11 + s12)
  have hl1 := h4 (RatQ.mul A.a11 B.a11) (RatQ.mul A.a12 B.a21)
      (RatQ.mul A.a21 B.a12) (RatQ.mul A.a22 B.a22)
  have hl2 := h4 (RatQ.mul A.a11 B.a12) (RatQ.mul A.a12 B.a22)
      (RatQ.mul A.a21 B.a11) (RatQ.mul A.a22 B.a21)
  have hr := h4sub (RatQ.mul A.a11 A.a22) (RatQ.mul A.a12 A.a21)
      (RatQ.mul B.a11 B.a22) (RatQ.mul B.a12 B.a21)
  apply RatQ.equiv_trans (rat_sub_congr hl1 hl2)
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hr)
  -- Four matching terms; two cancel:
  -- Cancel 1: (a11*b11)*(a21*b12) == (a11*b12)*(a21*b11)
  have hc1 : RatQ.Equiv
      (RatQ.mul (RatQ.mul A.a11 B.a11) (RatQ.mul A.a21 B.a12))
      (RatQ.mul (RatQ.mul A.a11 B.a12) (RatQ.mul A.a21 B.a11)) := by
    apply RatQ.equiv_trans (hprod4 A.a11 B.a11 A.a21 B.a12)
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (rat_mul_comm B.a11 B.a12))
    exact RatQ.equiv_symm (hprod4 A.a11 B.a12 A.a21 B.a11)
  -- Cancel 2: (a12*b21)*(a22*b22) == (a12*b22)*(a22*b21)
  have hc2 : RatQ.Equiv
      (RatQ.mul (RatQ.mul A.a12 B.a21) (RatQ.mul A.a22 B.a22))
      (RatQ.mul (RatQ.mul A.a12 B.a22) (RatQ.mul A.a22 B.a21)) := by
    apply RatQ.equiv_trans (hprod4 A.a12 B.a21 A.a22 B.a22)
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (rat_mul_comm B.a21 B.a22))
    exact RatQ.equiv_symm (hprod4 A.a12 B.a22 A.a22 B.a21)
  -- Surviving 4 terms:
  have hs1 : RatQ.Equiv
      (RatQ.mul (RatQ.mul A.a11 B.a11) (RatQ.mul A.a22 B.a22))
      (RatQ.mul (RatQ.mul A.a11 A.a22) (RatQ.mul B.a11 B.a22)) :=
    hprod4 A.a11 B.a11 A.a22 B.a22
  have hs2 : RatQ.Equiv
      (RatQ.mul (RatQ.mul A.a12 B.a21) (RatQ.mul A.a21 B.a12))
      (RatQ.mul (RatQ.mul A.a12 A.a21) (RatQ.mul B.a12 B.a21)) := by
    apply RatQ.equiv_trans (hprod4 A.a12 B.a21 A.a21 B.a12)
    exact RatQ.mul_congr (RatQ.equiv_refl _) (rat_mul_comm B.a21 B.a12)
  have hs3 : RatQ.Equiv
      (RatQ.mul (RatQ.mul A.a11 B.a12) (RatQ.mul A.a22 B.a21))
      (RatQ.mul (RatQ.mul A.a11 A.a22) (RatQ.mul B.a12 B.a21)) :=
    hprod4 A.a11 B.a12 A.a22 B.a21
  have hs4 : RatQ.Equiv
      (RatQ.mul (RatQ.mul A.a12 B.a22) (RatQ.mul A.a21 B.a11))
      (RatQ.mul (RatQ.mul A.a12 A.a21) (RatQ.mul B.a11 B.a22)) := by
    apply RatQ.equiv_trans (hprod4 A.a12 B.a22 A.a21 B.a11)
    exact RatQ.mul_congr (RatQ.equiv_refl _) (rat_mul_comm B.a22 B.a11)
  -- Rewrite LHS using hc1, hc2, hs1..hs4 and cancel the two pairs:
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.add_congr
    (RatQ.add_congr (RatQ.add_congr hc1 hs1) (RatQ.add_congr hs2 hc2))
    (RatQ.neg_congr (RatQ.add_congr (RatQ.add_congr (RatQ.equiv_refl _) hs3)
      (RatQ.add_congr hs4 (RatQ.equiv_refl _)))))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (rat_neg_add _ _))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _)
    (RatQ.add_congr (rat_neg_add _ _) (rat_neg_add _ _)))
  -- Pair block 1 with neg block 1, and block 2 with neg block 2 via `hswap`:
  apply RatQ.equiv_trans (hswap _ _ _ _)
  -- First group: (c1 + s1) + (-c1 + -s3) ~ (c1 + -c1) + (s1 + -s3) ~ s1 + -s3
  have hg1 : RatQ.Equiv
      (RatQ.add
        (RatQ.add (RatQ.mul (RatQ.mul A.a11 B.a12) (RatQ.mul A.a21 B.a11))
          (RatQ.mul (RatQ.mul A.a11 A.a22) (RatQ.mul B.a11 B.a22)))
        (RatQ.add (RatQ.neg (RatQ.mul (RatQ.mul A.a11 B.a12) (RatQ.mul A.a21 B.a11)))
          (RatQ.neg (RatQ.mul (RatQ.mul A.a11 A.a22) (RatQ.mul B.a12 B.a21)))))
      (RatQ.add (RatQ.mul (RatQ.mul A.a11 A.a22) (RatQ.mul B.a11 B.a22))
        (RatQ.neg (RatQ.mul (RatQ.mul A.a11 A.a22) (RatQ.mul B.a12 B.a21)))) := by
    apply RatQ.equiv_trans (hswap _ _ _ _)
    apply RatQ.equiv_trans (RatQ.add_congr (rat_sub_self _) (RatQ.equiv_refl _))
    apply RatQ.equiv_trans (RatQ.add_comm _ _)
    exact rat_add_zero_right _
  -- Second group: (s2 + c2) + (-s4 + -c2) ~ (s2 + -s4) + (c2 + -c2) ~ -s4 + s2
  have hg2 : RatQ.Equiv
      (RatQ.add
        (RatQ.add (RatQ.mul (RatQ.mul A.a12 A.a21) (RatQ.mul B.a12 B.a21))
          (RatQ.mul (RatQ.mul A.a12 B.a22) (RatQ.mul A.a22 B.a21)))
        (RatQ.add (RatQ.neg (RatQ.mul (RatQ.mul A.a12 A.a21) (RatQ.mul B.a11 B.a22)))
          (RatQ.neg (RatQ.mul (RatQ.mul A.a12 B.a22) (RatQ.mul A.a22 B.a21)))))
      (RatQ.add (RatQ.neg (RatQ.mul (RatQ.mul A.a12 A.a21) (RatQ.mul B.a11 B.a22)))
        (RatQ.mul (RatQ.mul A.a12 A.a21) (RatQ.mul B.a12 B.a21))) := by
    apply RatQ.equiv_trans (hswap _ _ _ _)
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (rat_sub_self _))
    apply RatQ.equiv_trans (rat_add_zero_right _)
    exact RatQ.add_comm _ _
  exact RatQ.add_congr hg1 hg2

end Mat2Q
end RustMath.Cert
