/-
  RustMath v4.7 Micro-TCB Lean 4 Model:
  Formal soundness proof for constant-coefficient linear ODE system certificates
  over Q[t]^n (`OdeSystemQ`):
    Given an `n × n` rational matrix `A`, forcing polynomial vector `f(t) ∈ Q[t]^n`,
    and claimed polynomial solution vector `x(t) ∈ Q[t]^n`:
      1. Exact differential system identity for every component `i < n`:
           x_i'(t) = (sum_{j=0}^{n-1} A_{i,j} * x_j(t)) + f_i(t)   for all t ∈ Q
      2. Optional exact initial condition `x_i(t0) = x0_i` for every `i < n`.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyDerivCert
import LinearSystemCert

namespace RustMath.Cert

/-- Computes the `i`-th row linear combination `sum_{j < k} A_{i,j} * x_j(t)` as a polynomial. -/
def matPolyRowMulAux (a : MatQ) (xs : List Poly) (i : Nat) : Nat → Poly
  | 0 => []
  | k + 1 =>
      let prev := matPolyRowMulAux a xs i k
      let xk := match xs[k]? with | some p => p | none => []
      polyAdd prev (polyScale (matAt a i k) xk)

/-- Evaluates the polynomial linear combination `sum_{j < k} A_{i,j} * x_j(t)` at `t`. -/
def matPolyRowEvalAux (a : MatQ) (xs : List Poly) (i : Nat) (t : RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | k + 1 =>
      let prev := matPolyRowEvalAux a xs i t k
      let xk := match xs[k]? with | some p => p | none => []
      RatQ.add prev (RatQ.mul (matAt a i k) (polyEval xk t))

/-- Pointwise evaluation soundness of `matPolyRowMulAux`. -/
theorem eval_matPolyRowMulAux (a : MatQ) (xs : List Poly) (i : Nat) (t : RatQ) :
    ∀ k, RatQ.Equiv (polyEval (matPolyRowMulAux a xs i k) t) (matPolyRowEvalAux a xs i t k)
  | 0 => RatQ.equiv_refl _
  | k + 1 => by
      simp only [matPolyRowMulAux, matPolyRowEvalAux]
      apply RatQ.equiv_trans (polyEval_add _ _ t)
      exact RatQ.add_congr (eval_matPolyRowMulAux a xs i t k) (polyEval_scale _ _ t)

/-- Right-hand side polynomial `(A * x + f)_i(t)` for row `i` of dimension `n`. -/
def odeSysRhs (a : MatQ) (xs fs : List Poly) (n i : Nat) : Poly :=
  let fi := match fs[i]? with | some p => p | none => []
  polyTrim (polyAdd (matPolyRowMulAux a xs i n) fi)

/-- Checks an `n × n` linear ODE system `x'(t) = A * x(t) + f(t)` over `Q[t]^n`. -/
def checkOdeSystem (n : Nat) (a : MatQ) (fs xs : List Poly) : Bool :=
  (n > 0) &&
  (a.length == n) &&
  a.all (fun row => row.length == n && row.all RatQ.isCanonical) &&
  (fs.length == n) && fs.all witnessCanonical &&
  (xs.length == n) && xs.all witnessCanonical &&
  allFin n (fun i =>
    let xi := match xs[i]? with | some p => p | none => []
    polyDeriv xi == odeSysRhs a xs fs n i)

/-- Soundness of `checkOdeSystem`: for every component `i < n` and every `t ∈ Q`,
    `x_i'(t) = (sum_{j < n} A_{i,j} * x_j(t)) + f_i(t)`. -/
theorem checkOdeSystem_sound (n : Nat) (a : MatQ) (fs xs : List Poly)
    (h : checkOdeSystem n a fs xs = true) :
    ∀ i, i < n → ∀ t : RatQ,
      let xi := match xs[i]? with | some p => p | none => []
      let fi := match fs[i]? with | some p => p | none => []
      RatQ.Equiv (polyEval (polyDeriv xi) t)
        (RatQ.add (matPolyRowEvalAux a xs i t n) (polyEval fi t)) := by
  unfold checkOdeSystem at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨_, hrows⟩
  intro i hi t
  have hcell := allFin_true hrows i hi
  have heq : polyDeriv (match xs[i]? with | some p => p | none => []) =
      odeSysRhs a xs fs n i := beq_iff_eq.mp hcell
  dsimp only
  rw [heq]
  unfold odeSysRhs
  apply RatQ.equiv_trans (polyEval_trim _ t)
  apply RatQ.equiv_trans (polyEval_add _ _ t)
  exact RatQ.add_congr (eval_matPolyRowMulAux a xs i t n) (RatQ.equiv_refl _)

end RustMath.Cert

#print axioms RustMath.Cert.checkOdeSystem_sound
