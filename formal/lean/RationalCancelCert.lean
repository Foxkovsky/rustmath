/-
  RustMath v4.3 Micro-TCB Lean 4 Extension:
  Formal soundness proof for rational cancellation certificates (`N(x)/D(x) = R(x)` on `D(x) != 0`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

namespace RatQ

/-- Totalized rational division in `Q`: exact quotient `a / b` when `b ≠ 0`, `0` otherwise. -/
def div (a b : RatQ) : RatQ :=
  if h : b.num = 0 then zero
  else if b.num > 0 then
    mkReduced (a.num * (b.den : Int)) (a.den * b.num.natAbs)
      (Nat.mul_pos a.den_pos (Int.natAbs_pos.mpr h))
  else
    mkReduced (-(a.num * (b.den : Int))) (a.den * b.num.natAbs)
      (Nat.mul_pos a.den_pos (Int.natAbs_pos.mpr h))

theorem div_equiv_of_mul {n d q : RatQ}
    (hd : ¬ Equiv d zero)
    (hmul : Equiv n (mul d q)) :
    Equiv (div n d) q := by
  have hd_num : d.num ≠ 0 := by
    intro h0
    apply hd
    unfold Equiv zero
    simp [h0]
  have hraw := mul_equiv_raw d q
  have hnq : Equiv n ⟨d.num * q.num, d.den * q.den, Nat.mul_pos d.den_pos q.den_pos⟩ :=
    equiv_trans hmul hraw
  unfold Equiv at hnq
  simp only [Int.natCast_mul] at hnq
  unfold div
  rw [dif_neg hd_num]
  by_cases hpos : d.num > 0
  · rw [if_pos hpos]
    apply equiv_trans (mkReduced_equiv _ _ _)
    unfold Equiv
    simp only [Int.natCast_mul]
    have habs : (d.num.natAbs : Int) = d.num := by omega
    rw [habs]
    calc n.num * (d.den : Int) * (q.den : Int)
        = n.num * ((d.den : Int) * (q.den : Int)) := by rw [Int.mul_assoc]
      _ = d.num * q.num * (n.den : Int) := hnq
      _ = q.num * ((n.den : Int) * d.num) := by ac_rfl
  · rw [if_neg hpos]
    apply equiv_trans (mkReduced_equiv _ _ _)
    unfold Equiv
    simp only [Int.natCast_mul]
    have habs : (d.num.natAbs : Int) = -d.num := by omega
    rw [habs]
    calc -(n.num * (d.den : Int)) * (q.den : Int)
        = -(n.num * ((d.den : Int) * (q.den : Int))) := by
            rw [Int.neg_mul, Int.mul_assoc]
      _ = -(d.num * q.num * (n.den : Int)) := by rw [hnq]
      _ = q.num * ((n.den : Int) * -d.num) := by
            have hstep : q.num * ((n.den : Int) * -d.num) = -(d.num * q.num * (n.den : Int)) := by
              rw [Int.mul_neg, Int.mul_neg]
              congr 1
              ac_rfl
            exact hstep.symm

end RatQ

/-- Executable checker mirroring `math_cert_legacy::poly_q::check_rational_cancel_q`. -/
def checkRationalCancel (num den rhs : PolyExpr) (dW qW : Poly) : Bool :=
  (!dW.isEmpty) &&
  witnessCanonical dW &&
  witnessCanonical qW &&
  exprCanonical num &&
  exprCanonical den &&
  exprCanonical rhs &&
  (normalize den == dW) &&
  (normalize rhs == qW) &&
  (normalize num == polyTrim (polyMul dW qW))

/--
  Main Soundness Theorem for `RationalCancelQ`:
  If `checkRationalCancel num den rhs dW qW = true`, then the denominator witness is nonzero
  and for every rational `x` outside the denominator's zeros (`den(x) != 0`),
  `num(x) / den(x) = rhs(x)` in `Q`.
-/
theorem checkRationalCancel_sound
    (num den rhs : PolyExpr) (dW qW : Poly)
    (h_ok : checkRationalCancel num den rhs dW qW = true) :
    dW ≠ [] ∧
    ∀ x : RatQ, ¬ RatQ.Equiv (eval x den) RatQ.zero →
      RatQ.Equiv (RatQ.div (eval x num) (eval x den)) (eval x rhs) := by
  unfold checkRationalCancel at h_ok
  have h9 := (Bool.and_eq_true_iff.mp h_ok).2
  have r8 := (Bool.and_eq_true_iff.mp h_ok).1
  have h8 := (Bool.and_eq_true_iff.mp r8).2
  have r7 := (Bool.and_eq_true_iff.mp r8).1
  have h7 := (Bool.and_eq_true_iff.mp r7).2
  have r6 := (Bool.and_eq_true_iff.mp r7).1
  have r5 := (Bool.and_eq_true_iff.mp r6).1
  have r4 := (Bool.and_eq_true_iff.mp r5).1
  have r3 := (Bool.and_eq_true_iff.mp r4).1
  have r2 := (Bool.and_eq_true_iff.mp r3).1
  have h1 := (Bool.and_eq_true_iff.mp r2).1
  have hd_ne : dW ≠ [] := by
    intro hnil
    simp [hnil] at h1
  have h_den : normalize den = dW := eq_of_beq h7
  have h_rhs : normalize rhs = qW := eq_of_beq h8
  have h_num : normalize num = polyTrim (polyMul dW qW) := eq_of_beq h9
  refine ⟨hd_ne, ?_⟩
  intro x hdx
  have e_num := normalize_sound num x
  have e_den := normalize_sound den x
  have e_rhs := normalize_sound rhs x
  rw [h_num] at e_num
  rw [h_den] at e_den
  rw [h_rhs] at e_rhs
  have h_mul : RatQ.Equiv (eval x num) (RatQ.mul (eval x den) (eval x rhs)) :=
    RatQ.equiv_trans (RatQ.equiv_symm e_num)
      (RatQ.equiv_trans (polyEval_trim (polyMul dW qW) x)
        (RatQ.equiv_trans (polyEval_mul dW qW x) (RatQ.mul_congr e_den e_rhs)))
  exact RatQ.div_equiv_of_mul hdx h_mul

end RustMath.Cert
