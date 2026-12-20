/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for symbolic differentiation step certificates (`DerivStepQ`):
    Covers `Obligation::DerivStep` (sum, product, and chain rules over `Q[x]`):
      1. Sum rule:     `d/dx (f + g) = f' + g'`
      2. Product rule: `d/dx (f * g) = f' * g + f * g'`
      3. Chain rule:   `d/dx (f ∘ g) = (f' ∘ g) * g'`
    Proves algebraic identity of polynomial composition and exact formal derivative rules!
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert

namespace RustMath.Cert

/-- Polynomial composition `(f ∘ g)(x) = f(g(x))` via Horner's rule over `Q[x]`. -/
def polyCompose : Poly → Poly → Poly
  | [], _ => []
  | c :: rest, g => polyTrim (polyAdd [c] (polyMul g (polyCompose rest g)))

/-- Pointwise evaluation soundness of polynomial composition:
    `polyEval (polyCompose f g) x = polyEval f (polyEval g x)` for every `x ∈ Q`. -/
theorem eval_polyCompose (f g : Poly) (x : RatQ) :
    RatQ.Equiv (polyEval (polyCompose f g) x) (polyEval f (polyEval g x)) := by
  induction f with
  | nil => exact RatQ.equiv_refl _
  | cons c rest ih =>
      simp only [polyCompose, polyEval]
      apply RatQ.equiv_trans (polyEval_trim _ x)
      apply RatQ.equiv_trans (polyEval_add [c] _ x)
      have hc : RatQ.Equiv (polyEval [c] x) c := by
        simp only [polyEval]
        exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl c) (RatQ.mul_zero x)) (RatQ.add_zero c)
      apply RatQ.add_congr hc
      apply RatQ.equiv_trans (polyEval_mul g (polyCompose rest g) x)
      exact RatQ.mul_congr (RatQ.equiv_refl _) ih

/-- Symbolic differentiation step rule kind. -/
inductive DerivStepKind where
  | sumRule
  | productRule
  | chainRule
  deriving DecidableEq, Repr

/-- Checks a single symbolic differentiation rule step on polynomials `(f, g) ↦ out`. -/
def checkDerivStep (kind : DerivStepKind) (f g out : Poly) : Bool :=
  witnessCanonical f && witnessCanonical g && witnessCanonical out &&
  let df := polyDeriv f
  let dg := polyDeriv g
  match kind with
  | .sumRule =>
      let composed := polyTrim (polyAdd f g)
      (polyDeriv composed == out) && (polyTrim (polyAdd df dg) == out)
  | .productRule =>
      let prod := polyTrim (polyMul f g)
      let leibniz := polyTrim (polyAdd (polyMul df g) (polyMul f dg))
      (polyDeriv prod == out) && (leibniz == out)
  | .chainRule =>
      let comp := polyCompose f g
      let chain := polyTrim (polyMul (polyCompose df g) dg)
      (polyDeriv comp == out) && (chain == out)

/-- Soundness of `checkDerivStep`: accepted `out` equals both the formal derivative of the
    combined polynomial AND the pointwise algebraic rule expansion for every `x ∈ Q`. -/
theorem checkDerivStep_sound (kind : DerivStepKind) (f g out : Poly)
    (h : checkDerivStep kind f g out = true) :
    match kind with
    | .sumRule =>
        polyDeriv (polyTrim (polyAdd f g)) = out ∧
        ∀ x : RatQ, RatQ.Equiv (polyEval out x)
          (RatQ.add (polyEval (polyDeriv f) x) (polyEval (polyDeriv g) x))
    | .productRule =>
        polyDeriv (polyTrim (polyMul f g)) = out ∧
        ∀ x : RatQ, RatQ.Equiv (polyEval out x)
          (RatQ.add (RatQ.mul (polyEval (polyDeriv f) x) (polyEval g x))
            (RatQ.mul (polyEval f x) (polyEval (polyDeriv g) x)))
    | .chainRule =>
        polyDeriv (polyCompose f g) = out ∧
        ∀ x : RatQ, RatQ.Equiv (polyEval out x)
          (RatQ.mul (polyEval (polyDeriv f) (polyEval g x)) (polyEval (polyDeriv g) x)) := by
  unfold checkDerivStep at h
  dsimp only at h
  cases kind
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨_, hd, hrule⟩
    refine ⟨hd, ?_⟩
    intro x
    rw [← hrule]
    exact RatQ.equiv_trans (polyEval_trim _ x) (polyEval_add _ _ x)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨_, hd, hrule⟩
    refine ⟨hd, ?_⟩
    intro x
    rw [← hrule]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    apply RatQ.equiv_trans (polyEval_add _ _ x)
    exact RatQ.add_congr (polyEval_mul _ _ x) (polyEval_mul _ _ x)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨_, hd, hrule⟩
    refine ⟨hd, ?_⟩
    intro x
    rw [← hrule]
    apply RatQ.equiv_trans (polyEval_trim _ x)
    apply RatQ.equiv_trans (polyEval_mul _ _ x)
    exact RatQ.mul_congr (eval_polyCompose _ _ x) (RatQ.equiv_refl _)

end RustMath.Cert

#print axioms RustMath.Cert.eval_polyCompose
#print axioms RustMath.Cert.checkDerivStep_sound
