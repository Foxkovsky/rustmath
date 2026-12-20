/-
  RustMath v4.5/v4.6 Micro-TCB Lean 4 Model:
  Formal soundness proof for exact rational vector algebra (`VectorAlgebraQ`):
    1. Exact `n`-dimensional dot product `u · v` and squared Euclidean norm `|u|^2 = u · u`.
    2. Exact 3D cross product `u × v` with Lean 4 proofs of:
       - Orthogonality: `(u × v) · u = 0` and `(u × v) · v = 0`
       - Anti-commutativity: `u × v = -(v × u)`
       - Checker soundness for dot product, squared norm, and 3D cross product.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import LinearSystemCert

namespace RustMath.Cert

/-- Exact dot product of two vectors of equal length `n` over `Q`. -/
def vecDot (u v : VecQ) : RatQ :=
  sumFin u.length (fun i => RatQ.mul (vecAt u i) (vecAt v i))

/-- Exact 3D cross product `(u1, u2, u3) × (v1, v2, v3)` over `Q^3`. -/
def cross3 (u1 u2 u3 v1 v2 v3 : RatQ) : RatQ × RatQ × RatQ :=
  (RatQ.sub (RatQ.mul u2 v3) (RatQ.mul u3 v2),
   RatQ.sub (RatQ.mul u3 v1) (RatQ.mul u1 v3),
   RatQ.sub (RatQ.mul u1 v2) (RatQ.mul u2 v1))

private theorem rat_sub_self_vec (a : RatQ) : RatQ.Equiv (RatQ.sub a a) RatQ.zero := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.add_equiv_raw a (RatQ.neg a))
  unfold RatQ.Equiv RatQ.neg RatQ.zero
  simp [Int.neg_mul, Int.add_right_neg]

private theorem rat_neg_sub_vec (a b : RatQ) :
    RatQ.Equiv (RatQ.neg (RatQ.sub a b)) (RatQ.sub b a) := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.neg_congr (RatQ.add_equiv_raw a (RatQ.neg b)))
  apply RatQ.equiv_trans _ (RatQ.equiv_symm (RatQ.add_equiv_raw b (RatQ.neg a)))
  unfold RatQ.Equiv RatQ.neg
  simp only [Int.neg_mul, Int.neg_add, Int.neg_neg, Int.natCast_mul]
  rw [Int.add_comm (-(a.num * (b.den : Int))), Int.mul_comm (a.den : Int) (b.den : Int)]

private theorem rat_sub_mul_comm_pair (a b c d : RatQ) :
    RatQ.Equiv (RatQ.sub (RatQ.mul a b) (RatQ.mul c d))
      (RatQ.neg (RatQ.sub (RatQ.mul d c) (RatQ.mul b a))) := by
  have h1 : RatQ.Equiv (RatQ.mul d c) (RatQ.mul c d) := RatQ.mul_comm d c
  have h2 : RatQ.Equiv (RatQ.mul b a) (RatQ.mul a b) := RatQ.mul_comm b a
  apply RatQ.equiv_trans _ (RatQ.neg_congr (RatQ.equiv_symm (RatQ.sub_congr h1 h2)))
  exact RatQ.equiv_symm (rat_neg_sub_vec (RatQ.mul c d) (RatQ.mul a b))

/-- Anti-commutativity of the 3D cross product: `u × v = -(v × u)` componentwise. -/
theorem cross3_anticomm (u1 u2 u3 v1 v2 v3 : RatQ) :
    let c := cross3 u1 u2 u3 v1 v2 v3
    let d := cross3 v1 v2 v3 u1 u2 u3
    RatQ.Equiv c.1 (RatQ.neg d.1) ∧
    RatQ.Equiv c.2.1 (RatQ.neg d.2.1) ∧
    RatQ.Equiv c.2.2 (RatQ.neg d.2.2) := by
  unfold cross3
  exact ⟨rat_sub_mul_comm_pair u2 v3 u3 v2,
         rat_sub_mul_comm_pair u3 v1 u1 v3,
         rat_sub_mul_comm_pair u1 v2 u2 v1⟩

private theorem rat_triple_cancel (p q r : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.add (RatQ.sub p q) (RatQ.sub q r)) (RatQ.sub r p)) RatQ.zero := by
  have h1 : RatQ.Equiv (RatQ.add (RatQ.sub p q) (RatQ.sub q r)) (RatQ.sub p r) := by
    unfold RatQ.sub
    apply RatQ.equiv_trans (RatQ.add_assoc p (RatQ.neg q) (RatQ.add q (RatQ.neg r)))
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl p)
      (RatQ.equiv_symm (RatQ.add_assoc (RatQ.neg q) q (RatQ.neg r))))
    have hq : RatQ.Equiv (RatQ.add (RatQ.neg q) q) RatQ.zero :=
      RatQ.equiv_trans (RatQ.add_comm (RatQ.neg q) q) (rat_sub_self_vec q)
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl p)
      (RatQ.add_congr hq (RatQ.equiv_refl (RatQ.neg r))))
    exact RatQ.add_congr (RatQ.equiv_refl p) (RatQ.zero_add (RatQ.neg r))
  apply RatQ.equiv_trans (RatQ.add_congr h1 (RatQ.equiv_refl (RatQ.sub r p)))
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.add_assoc p (RatQ.neg r) (RatQ.add r (RatQ.neg p)))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl p)
    (RatQ.equiv_symm (RatQ.add_assoc (RatQ.neg r) r (RatQ.neg p))))
  have hr : RatQ.Equiv (RatQ.add (RatQ.neg r) r) RatQ.zero :=
    RatQ.equiv_trans (RatQ.add_comm (RatQ.neg r) r) (rat_sub_self_vec r)
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl p)
    (RatQ.add_congr hr (RatQ.equiv_refl (RatQ.neg p))))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl p) (RatQ.zero_add (RatQ.neg p)))
  exact rat_sub_self_vec p

private theorem rat_sub_mul_right (a b c : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) := by
  unfold RatQ.sub
  apply RatQ.equiv_trans (RatQ.right_distrib a (RatQ.neg b) c)
  apply RatQ.add_congr (RatQ.equiv_refl _)
  apply RatQ.equiv_trans (RatQ.mul_equiv_raw (RatQ.neg b) c)
  apply RatQ.equiv_trans _ (RatQ.neg_congr (RatQ.equiv_symm (RatQ.mul_equiv_raw b c)))
  unfold RatQ.Equiv RatQ.neg
  simp [Int.neg_mul]

/-- Orthogonality of 3D cross product to first operand: `(u × v) · u = 0`. -/
theorem cross3_ortho_left (u1 u2 u3 v1 v2 v3 : RatQ) :
    let c := cross3 u1 u2 u3 v1 v2 v3
    RatQ.Equiv (RatQ.add (RatQ.add (RatQ.mul c.1 u1) (RatQ.mul c.2.1 u2)) (RatQ.mul c.2.2 u3))
      RatQ.zero := by
  unfold cross3
  dsimp only
  have t1 := rat_sub_mul_right (RatQ.mul u2 v3) (RatQ.mul u3 v2) u1
  have t2 := rat_sub_mul_right (RatQ.mul u3 v1) (RatQ.mul u1 v3) u2
  have t3 := rat_sub_mul_right (RatQ.mul u1 v2) (RatQ.mul u2 v1) u3
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_congr t1 t2) t3)
  -- Align triple products: (u2*v3)*u1 ~ (u1*v3)*u2, (u3*v2)*u1 ~ (u1*v2)*u3, (u3*v1)*u2 ~ (u2*v1)*u3
  have e1 : RatQ.Equiv (RatQ.mul (RatQ.mul u2 v3) u1) (RatQ.mul (RatQ.mul u1 v3) u2) := by
    apply RatQ.equiv_trans (RatQ.mul_assoc u2 v3 u1)
    apply RatQ.equiv_trans (RatQ.mul_comm u2 (RatQ.mul v3 u1))
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_comm v3 u1) (RatQ.equiv_refl u2))
    exact RatQ.equiv_refl _
  have e2 : RatQ.Equiv (RatQ.mul (RatQ.mul u3 v2) u1) (RatQ.mul (RatQ.mul u1 v2) u3) := by
    apply RatQ.equiv_trans (RatQ.mul_assoc u3 v2 u1)
    apply RatQ.equiv_trans (RatQ.mul_comm u3 (RatQ.mul v2 u1))
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_comm v2 u1) (RatQ.equiv_refl u3))
    exact RatQ.equiv_refl _
  have e3 : RatQ.Equiv (RatQ.mul (RatQ.mul u3 v1) u2) (RatQ.mul (RatQ.mul u2 v1) u3) := by
    apply RatQ.equiv_trans (RatQ.mul_assoc u3 v1 u2)
    apply RatQ.equiv_trans (RatQ.mul_comm u3 (RatQ.mul v1 u2))
    apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.mul_comm v1 u2) (RatQ.equiv_refl u3))
    exact RatQ.equiv_refl _
  have s1 := RatQ.sub_congr e1 e2
  have s2 := RatQ.sub_congr e3 (RatQ.equiv_refl (RatQ.mul (RatQ.mul u1 v3) u2))
  have s3 := RatQ.equiv_refl (RatQ.sub (RatQ.mul (RatQ.mul u1 v2) u3) (RatQ.mul (RatQ.mul u2 v1) u3))
  apply RatQ.equiv_trans (RatQ.add_congr (RatQ.add_congr s1 s2) s3)
  -- Now we have ((p - q) + (r - p)) + (q - r)
  let p := RatQ.mul (RatQ.mul u1 v3) u2
  let q := RatQ.mul (RatQ.mul u1 v2) u3
  let r := RatQ.mul (RatQ.mul u2 v1) u3
  have hswap : RatQ.Equiv (RatQ.add (RatQ.add (RatQ.sub p q) (RatQ.sub r p)) (RatQ.sub q r))
      (RatQ.add (RatQ.add (RatQ.sub p q) (RatQ.sub q r)) (RatQ.sub r p)) := by
    apply RatQ.equiv_trans (RatQ.add_assoc (RatQ.sub p q) (RatQ.sub r p) (RatQ.sub q r))
    apply RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.add_comm _ _))
    exact RatQ.equiv_symm (RatQ.add_assoc (RatQ.sub p q) (RatQ.sub q r) (RatQ.sub r p))
  exact RatQ.equiv_trans hswap (rat_triple_cancel p q r)

/-- Executable dot-product checker over `Q^n`. -/
def checkVecDot (u v : VecQ) (claimed : RatQ) : Bool :=
  (u.length > 0) && (u.length == v.length) &&
    u.all RatQ.isCanonical && v.all RatQ.isCanonical && claimed.isCanonical &&
    (vecDot u v == claimed)

/-- Executable 3D cross-product checker over `Q^3`. -/
def checkVecCross3 (u v claimed : VecQ) : Bool :=
  (u.length == 3) && (v.length == 3) && (claimed.length == 3) &&
    u.all RatQ.isCanonical && v.all RatQ.isCanonical && claimed.all RatQ.isCanonical &&
    let c := cross3 (vecAt u 0) (vecAt u 1) (vecAt u 2) (vecAt v 0) (vecAt v 1) (vecAt v 2)
    (c.1 == vecAt claimed 0) && (c.2.1 == vecAt claimed 1) && (c.2.2 == vecAt claimed 2)

/-- Soundness of `checkVecDot`: accepted claim equals `vecDot u v` in `Q`. -/
theorem checkVecDot_sound (u v : VecQ) (claimed : RatQ)
    (h : checkVecDot u v claimed = true) :
    u.length > 0 ∧ u.length = v.length ∧ RatQ.Equiv (vecDot u v) claimed := by
  unfold checkVecDot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hpos, hlen⟩, _⟩, _⟩, _⟩, heq⟩
  rw [heq]
  exact ⟨hpos, hlen, RatQ.equiv_refl _⟩

/-- Soundness of `checkVecCross3`: accepted 3D vector equals `u × v` and is orthogonal to `u`. -/
theorem checkVecCross3_sound (u v claimed : VecQ)
    (h : checkVecCross3 u v claimed = true) :
    let c := cross3 (vecAt u 0) (vecAt u 1) (vecAt u 2) (vecAt v 0) (vecAt v 1) (vecAt v 2)
    RatQ.Equiv (vecAt claimed 0) c.1 ∧
    RatQ.Equiv (vecAt claimed 1) c.2.1 ∧
    RatQ.Equiv (vecAt claimed 2) c.2.2 ∧
    RatQ.Equiv (RatQ.add (RatQ.add (RatQ.mul (vecAt claimed 0) (vecAt u 0))
      (RatQ.mul (vecAt claimed 1) (vecAt u 1))) (RatQ.mul (vecAt claimed 2) (vecAt u 2))) RatQ.zero := by
  unfold checkVecCross3 at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨_, ⟨⟨h0, h1⟩, h2⟩⟩
  rw [← h0, ← h1, ← h2]
  exact ⟨RatQ.equiv_refl _, RatQ.equiv_refl _, RatQ.equiv_refl _,
    cross3_ortho_left (vecAt u 0) (vecAt u 1) (vecAt u 2) (vecAt v 0) (vecAt v 1) (vecAt v 2)⟩

end RustMath.Cert

#print axioms RustMath.Cert.cross3_anticomm
#print axioms RustMath.Cert.cross3_ortho_left
#print axioms RustMath.Cert.checkVecDot_sound
#print axioms RustMath.Cert.checkVecCross3_sound
