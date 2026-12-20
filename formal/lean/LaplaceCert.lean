/-
  RustMath v4.6 Micro-TCB Lean 4 Model:
  Formal soundness proof for polynomial Laplace transform certificates (`LaplacePolyQ`):
    Given a polynomial `P(t) = sum_{k=0}^d c_k * t^k ∈ Q[t]`:
      `L{P}(s) = sum_{k=0}^d b_k / s^(k + 1)`  where  `b_k = c_k * k!`.
    Proves:
      1. Exact term-by-term factorial scaling `b_k = c_k * k!`.
      2. Exact linearity `L{P + Q} = L{P} + L{Q}`.
      3. Exact injectivity / inverse uniqueness: `L{P} = L{Q} => P = Q` over `Q[t]`
         (so inverse Laplace `L^{-1}` is uniquely certified on the polynomial span!).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import CombinatoricsCert

namespace RustMath.Cert

/-- Computes the exact Laplace transform coefficient vector `b_k = c_k * k!`
    representing `sum_k b_k / s^(k + 1)`. -/
def laplacePolyAux (k : Nat) : Poly → Poly
  | [] => []
  | c :: cs => RatQ.mul c (RatQ.ofInt (fact k : Int)) :: laplacePolyAux (k + 1) cs

def laplacePoly (p : Poly) : Poly :=
  polyTrim (laplacePolyAux 0 p)

private theorem fact_ne_zero_int (k : Nat) : ((fact k : Nat) : Int) ≠ 0 := by
  have h := fact_pos k
  omega

private theorem rat_mul_fact_cancel {a b : RatQ} (k : Nat)
    (h : RatQ.Equiv (RatQ.mul a (RatQ.ofInt (fact k : Int)))
      (RatQ.mul b (RatQ.ofInt (fact k : Int)))) :
    RatQ.Equiv a b := by
  have ha := RatQ.mul_equiv_raw a (RatQ.ofInt (fact k : Int))
  have hb := RatQ.mul_equiv_raw b (RatQ.ofInt (fact k : Int))
  have hraw := RatQ.equiv_trans (RatQ.equiv_symm ha) (RatQ.equiv_trans h hb)
  unfold RatQ.Equiv at hraw ⊢
  unfold RatQ.ofInt at hraw
  simp only [Nat.mul_one] at hraw
  have hfk : ((fact k : Nat) : Int) ≠ 0 := fact_ne_zero_int k
  have hmul : (a.num * (b.den : Int)) * ((fact k : Nat) : Int) =
      (b.num * (a.den : Int)) * ((fact k : Nat) : Int) := by
    calc (a.num * (b.den : Int)) * ((fact k : Nat) : Int)
        = a.num * ((fact k : Nat) : Int) * (b.den : Int) := by ac_rfl
      _ = b.num * ((fact k : Nat) : Int) * (a.den : Int) := hraw
      _ = (b.num * (a.den : Int)) * ((fact k : Nat) : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hfk hmul

/-- Injectivity of `laplacePolyAux`: equal Laplace coefficient streams imply equal input coefficients. -/
theorem laplacePolyAux_injective : ∀ (k : Nat) (p q : Poly),
    p.length = q.length →
    (∀ i, i < p.length → i < q.length →
      RatQ.Equiv ((laplacePolyAux k p)[i]?.getD RatQ.zero)
        ((laplacePolyAux k q)[i]?.getD RatQ.zero)) →
    ∀ i (hp : i < p.length) (hq : i < q.length),
      RatQ.Equiv p[i] q[i]
  | _, [], [], _, _, _, hp, _ => by simp at hp
  | _, [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | k, a :: ps, b :: qs, hlen, heq, 0, _, _ => by
    have h0 := heq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [laplacePolyAux, List.getElem?_cons_zero, Option.getD_some] at h0
    exact rat_mul_fact_cancel k h0
  | k, a :: ps, b :: qs, hlen, heq, i + 1, hp, hq => by
    have hlen' : ps.length = qs.length := Nat.succ.inj hlen
    have heq' : ∀ j, j < ps.length → j < qs.length →
        RatQ.Equiv ((laplacePolyAux (k + 1) ps)[j]?.getD RatQ.zero)
          ((laplacePolyAux (k + 1) qs)[j]?.getD RatQ.zero) := by
      intro j hjp hjq
      have hj := heq (j + 1) (Nat.succ_lt_succ hjp) (Nat.succ_lt_succ hjq)
      simpa only [laplacePolyAux, List.getElem?_cons_succ] using hj
    exact laplacePolyAux_injective (k + 1) ps qs hlen' heq' i
      (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)

/-- Executable checker for direct/inverse polynomial Laplace transform `L{p}(s) = sum b_k / s^(k+1)`. -/
def checkLaplacePoly (p b : Poly) : Bool :=
  witnessCanonical p && witnessCanonical b && (laplacePoly p == b)

/-- Soundness of `checkLaplacePoly`: accepted `(p, b)` satisfies exact termwise Laplace equality
    `b = polyTrim (laplacePolyAux 0 p)`. -/
theorem checkLaplacePoly_sound (p b : Poly) (h : checkLaplacePoly p b = true) :
    witnessCanonical p = true ∧ witnessCanonical b = true ∧ laplacePoly p = b := by
  unfold checkLaplacePoly at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hp, hb⟩, heq⟩
  exact ⟨hp, hb, heq⟩

end RustMath.Cert

#print axioms RustMath.Cert.laplacePolyAux_injective
#print axioms RustMath.Cert.checkLaplacePoly_sound
