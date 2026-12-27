import Std

/-! Why the pivot minor and free coordinates suffice.
The translation from certificate bytes to these identities is external.
Here n is the rank, including n = 0. -/

namespace RustMath.AffineCert

abbrev V (n : Nat) (S : Type) := Fin n → S

variable {n : Nat} {S : Type}

/-- Recover one entry of the input from earlier entries and one output. -/
def Triangular (ord : Fin n → Nat) (M : V n S → V n S) : Prop :=
  ∀ (x y : V n S) (i : Fin n),
    (∀ j, ord j < ord i → x j = y j) →
    M x i = M y i → x i = y i

section Matrix

variable [Zero S] [Add S] [Mul S]

def offDiag (A : V n (V n S)) (x : V n S) (i j : Fin n) : S :=
  if j = i then 0 else A i j * x j

/-- A row dot product with its diagonal term taken first. -/
def matVec (A : V n (V n S)) (x : V n S) (i : Fin n) : S :=
  A i i * x i + (List.ofFn (offDiag A x i)).foldr (· + ·) 0

theorem matrixTriangular (ord : Fin n → Nat) (A : V n (V n S))
    (inj : ∀ i j, ord i = ord j → i = j)
    (upper : ∀ i j, ord i < ord j → A i j = 0)
    (diag : ∀ i, A i i ≠ 0)
    (zeroMul : ∀ a : S, 0 * a = 0)
    (cancelAdd : ∀ a b c : S, a + c = b + c → a = b)
    (cancelMul : ∀ a b c : S, a ≠ 0 → a * b = a * c → b = c) :
    Triangular ord (matVec A) := by
  intro x y i prev e
  have h : offDiag A x i = offDiag A y i := by
    funext j
    unfold offDiag
    by_cases hj : j = i
    · simp [hj]
    by_cases lt : ord j < ord i
    · rw [prev j lt]
    have ne : ord j ≠ ord i := fun he => hj (inj j i he)
    have gt : ord i < ord j := by omega
    rw [upper i j gt, zeroMul, zeroMul]
  unfold matVec at e
  rw [h] at e
  exact cancelMul _ _ _ (diag i) (cancelAdd _ _ _ e)

end Matrix

theorem triInj {ord : Fin n → Nat} {M : V n S → V n S}
    (h : Triangular ord M)
    {x y : V n S} (e : M x = M y) : x = y := by
  have aux (k : Nat) : ∀ i : Fin n, ord i < k → x i = y i := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      exact h x y i (fun j hj => ih j (by omega)) (congrFun e i)
  funext i
  exact aux (ord i + 1) i (Nat.lt_succ_self _)

/-- P and F extract the pivot and free variables. For given free values,
res subtracts their contribution from the selected right hand sides.
The checked affine map build is a bijection onto the full solution set. -/
theorem affine {X Y T : Type}
    (A : X → Y) (b : Y) (P : X → V n S) (F : X → T)
    (L U : V n S → V n S) (res : Y → T → V n S) (build : T → X)
    (hl : Triangular (fun i => i.val) L)
    (hu : Triangular (fun i => n - (i.val + 1)) U)
    (factor : ∀ x, L (U (P x)) = res (A x) (F x))
    (coords : ∀ x y, P x = P y → F x = F y → x = y)
    (valid : ∀ t, A (build t) = b)
    (unit : ∀ t, F (build t) = t) :
    (∀ x, A x = b ↔ x = build (F x)) ∧
    (∀ t u, build t = build u → t = u) := by
  have unique (x y : X) (ha : A x = A y) (hf : F x = F y) : x = y := by
    refine coords x y ?_ hf
    apply triInj hu
    apply triInj hl
    rw [factor x, factor y, ha, hf]
  constructor
  · intro x
    constructor
    · intro hx
      exact unique x (build (F x)) (hx.trans (valid (F x)).symm) (unit (F x)).symm
    · intro hx
      exact (congrArg A hx).trans (valid (F x))
  · intro t u e
    exact (unit t).symm.trans ((congrArg F e).trans (unit u))

/-- The separator maps every attainable result to zero and b elsewhere. -/
theorem incompatible {X Y Z : Type}
    (A : X → Y) (b : Y) (f : Y → Z) (zero : Z)
    (ann : ∀ x, f (A x) = zero) (nz : f b ≠ zero) :
    ¬ ∃ x, A x = b := by
  rintro ⟨x, e⟩
  exact nz ((congrArg f e).symm.trans (ann x))

#print axioms matrixTriangular
#print axioms triInj
#print axioms affine
#print axioms incompatible

end RustMath.AffineCert
