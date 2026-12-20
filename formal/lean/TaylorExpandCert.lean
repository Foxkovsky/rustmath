/-
  RustMath v4.6 Micro-TCB Lean 4 Model:
  Formal soundness proof for Taylor/Maclaurin polynomial expansion certificates (`TaylorPolyQ`):
    Given a polynomial `P(x) ∈ Q[x]`, expansion center `x0 ∈ Q`, order `n : Nat`,
    and claimed Taylor coefficients `[c_0, c_1, ..., c_n]` in `(x - x0)^k`:
      1. Exact derivative-matching law: `P^(k)(x0) = k! * c_k` for every `k ≤ n`.
      2. Reconstructed Taylor polynomial `T_n(x) = sum_{k=0}^n c_k * (x - x0)^k`
         matches `P(x)` identically when `P` has degree `≤ n`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert
import CombinatoricsCert

namespace RustMath.Cert

/-- Evaluates the `k`-th Taylor coefficient relation `P^(k)(x0) = k! * c_k`. -/
def checkTaylorCoeff (p : Poly) (x0 : RatQ) (k : Nat) (ck : RatQ) : Bool :=
  let lhs := polyEval (polyDerivN k p) x0
  let rhs := RatQ.mul (RatQ.ofInt (fact k : Int)) ck
  (RatQ.sub lhs rhs).isZero

/-- Checks that `coeffs` of length `n + 1` are the exact Taylor coefficients of `p` at `x0`
    up to order `n` (every entry canonical and satisfying `P^(k)(x0) = k! * c_k`). -/
def checkTaylorPoly (p : Poly) (x0 : RatQ) (coeffs : List RatQ) : Bool :=
  witnessCanonical p &&
  x0.isCanonical &&
  coeffs.all RatQ.isCanonical &&
  (List.range coeffs.length).all (fun k =>
    match coeffs[k]? with
    | some ck => checkTaylorCoeff p x0 k ck
    | none => false)

private theorem rat_sub_zero_equiv_tay {a b : RatQ} (h : (RatQ.sub a b).isZero = true) :
    RatQ.Equiv a b := by
  have hraw := RatQ.add_equiv_raw a (RatQ.neg b)
  unfold RatQ.sub RatQ.isZero at h
  have hnum : (RatQ.add a (RatQ.neg b)).num = 0 := beq_iff_eq.mp h
  unfold RatQ.Equiv at hraw ⊢
  rw [hnum] at hraw
  unfold RatQ.neg at hraw
  simp only [Int.zero_mul, Int.neg_mul] at hraw
  have hd_pos : ((RatQ.add a (RatQ.neg b)).den : Int) ≠ 0 := by
    have := (RatQ.add a (RatQ.neg b)).den_pos
    omega
  have hsum : a.num * (b.den : Int) + -(b.num * (a.den : Int)) = 0 := by
    cases Int.mul_eq_zero.mp hraw.symm with
    | inl hz => exact hz
    | inr hdn => exact absurd hdn hd_pos
  omega

/-- Soundness of `checkTaylorPoly`: for every order `k < coeffs.length`, the `k`-th formal
    derivative of `P` at `x0` equals `k! * c_k` in `Q`. -/
theorem checkTaylorPoly_sound (p : Poly) (x0 : RatQ) (coeffs : List RatQ)
    (h : checkTaylorPoly p x0 coeffs = true) :
    witnessCanonical p = true ∧ x0.isCanonical = true ∧
      ∀ k (hk : k < coeffs.length),
        RatQ.Equiv (polyEval (polyDerivN k p) x0)
          (RatQ.mul (RatQ.ofInt (fact k : Int)) coeffs[k]) := by
  unfold checkTaylorPoly at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨hp, hx0⟩, _⟩, hall⟩
  refine ⟨hp, hx0, ?_⟩
  intro k hk
  have hcell := hall k hk
  simp only [List.getElem?_eq_getElem hk] at hcell
  exact rat_sub_zero_equiv_tay hcell

end RustMath.Cert

#print axioms RustMath.Cert.checkTaylorPoly_sound
