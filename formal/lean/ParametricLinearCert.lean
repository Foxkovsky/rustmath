/-
  RustMath v4.3 Micro-TCB Lean 4 Extension:
  Formal soundness, completeness, and covering-partition proof for parametric
  linear equation certificates (`ParametricLinearQ`):
    lhs(p, x) = rhs(p, x)  <=>  A(p) * x + B(p) = 0
  with complete split factorization of A(p), verified generic root N(p)/D(p)
  (proving D(p) | A(p) so A(p) != 0 => D(p) != 0), and exact degenerate branch
  classification (AllBaseSet vs NoSolution) at every zero of A(p).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import PolyRootCert
import PolyIneqCert

namespace RustMath.Cert

/-- Bivariate polynomial expression in parameter `p` and target variable `x`. -/
inductive BivarExpr where
  | const (q : RatQ)
  | varX
  | param
  | add (a b : BivarExpr)
  | sub (a b : BivarExpr)
  | mul (a b : BivarExpr)
  | pow (base : BivarExpr) (exp : Nat)
deriving DecidableEq, Repr

/-- Checks that every rational constant in a `BivarExpr` is canonical. -/
def bivarCanonical : BivarExpr → Bool
  | .const q => q.isCanonical
  | .varX | .param => true
  | .add a b | .sub a b | .mul a b => bivarCanonical a && bivarCanonical b
  | .pow b _ => bivarCanonical b

/-- Semantic evaluation of a `BivarExpr` at parameter `p` and target `x`. -/
def evalBivar (p x : RatQ) : BivarExpr → RatQ
  | .const q => q
  | .varX => x
  | .param => p
  | .add a b => RatQ.add (evalBivar p x a) (evalBivar p x b)
  | .sub a b => RatQ.sub (evalBivar p x a) (evalBivar p x b)
  | .mul a b => RatQ.mul (evalBivar p x a) (evalBivar p x b)
  | .pow b k => RatQ.pow (evalBivar p x b) k

/-- Normalizes a `BivarExpr` into trimmed `(A(p), B(p))` representing `A(p)*x + B(p)`.
    Returns `none` if the expression is nonlinear (degree >= 2) in `x`. -/
def normalizeAffine : BivarExpr → Option (Poly × Poly)
  | .const q => some ([], polyTrim [q])
  | .varX => some ([RatQ.one], [])
  | .param => some ([], [RatQ.zero, RatQ.one])
  | .add u v =>
      match normalizeAffine u, normalizeAffine v with
      | some (a1, b1), some (a2, b2) =>
          some (polyTrim (polyAdd a1 a2), polyTrim (polyAdd b1 b2))
      | _, _ => none
  | .sub u v =>
      match normalizeAffine u, normalizeAffine v with
      | some (a1, b1), some (a2, b2) =>
          some (polyTrim (polySub a1 a2), polyTrim (polySub b1 b2))
      | _, _ => none
  | .mul u v =>
      match normalizeAffine u, normalizeAffine v with
      | some (a1, b1), some (a2, b2) =>
          if a1.isEmpty then
            some (polyTrim (polyMul b1 a2), polyTrim (polyMul b1 b2))
          else if a2.isEmpty then
            some (polyTrim (polyMul a1 b2), polyTrim (polyMul b1 b2))
          else
            none
      | _, _ => none
  | .pow base k =>
      match k with
      | 0 => some ([], [RatQ.one])
      | 1 => normalizeAffine base
      | n + 2 =>
          match normalizeAffine base with
          | some (a, b) =>
              if a.isEmpty then
                some ([], polyTrim (polyPow b (n + 2)))
              else
                none
          | none => none

private theorem rat_add_interchange (a1 b1 a2 b2 : RatQ) :
    RatQ.Equiv
      (RatQ.add (RatQ.add a1 b1) (RatQ.add a2 b2))
      (RatQ.add (RatQ.add a1 a2) (RatQ.add b1 b2)) := by
  have h1 := RatQ.add_congr (RatQ.add_equiv_raw a1 b1) (RatQ.add_equiv_raw a2 b2)
  have hl := RatQ.equiv_trans h1 (RatQ.add_equiv_raw _ _)
  have h2 := RatQ.add_congr (RatQ.add_equiv_raw a1 a2) (RatQ.add_equiv_raw b1 b2)
  have hr := RatQ.equiv_trans h2 (RatQ.add_equiv_raw _ _)
  apply RatQ.equiv_trans hl
  apply RatQ.equiv_symm
  apply RatQ.equiv_trans hr
  unfold RatQ.Equiv
  dsimp only
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)))
      = a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int))) := by ac_rfl
  have e2 : a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)))
      = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int))) := by ac_rfl
  have e3 : b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)))
      = b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int))) := by ac_rfl
  have e4 : b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)))
      = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int))) := by ac_rfl
  omega

private theorem rat_sub_distrib_add (a1 b1 a2 b2 : RatQ) :
    RatQ.Equiv
      (RatQ.sub (RatQ.add a1 b1) (RatQ.add a2 b2))
      (RatQ.add (RatQ.sub a1 a2) (RatQ.sub b1 b2)) := by
  unfold RatQ.sub
  exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) (RatQ.neg_add a2 b2))
    (rat_add_interchange a1 b1 (RatQ.neg a2) (RatQ.neg b2))

private theorem rat_sub_mul_right (a b c : RatQ) :
    RatQ.Equiv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) := by
  unfold RatQ.sub
  have h1 := RatQ.right_distrib a (RatQ.neg b) c
  have hneg : RatQ.Equiv (RatQ.mul (RatQ.neg b) c) (RatQ.neg (RatQ.mul b c)) :=
    RatQ.equiv_trans (RatQ.mul_comm (RatQ.neg b) c)
      (RatQ.equiv_trans (RatQ.mul_neg c b) (RatQ.neg_congr (RatQ.mul_comm c b)))
  exact RatQ.equiv_trans h1 (RatQ.add_congr (RatQ.equiv_refl _) hneg)

theorem normalizeAffine_sound (e : BivarExpr) (a b : Poly)
    (h : normalizeAffine e = some (a, b)) (p x : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.mul (polyEval a p) x) (polyEval b p)) (evalBivar p x e) := by
  induction e generalizing a b with
  | const q =>
      simp only [normalizeAffine, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [evalBivar, polyEval]
      have h0 : RatQ.Equiv (RatQ.mul RatQ.zero x) RatQ.zero := RatQ.zero_mul x
      have hq : RatQ.Equiv (polyEval (polyTrim [q]) p) q := by
        apply RatQ.equiv_trans (polyEval_trim [q] p)
        simp only [polyEval]
        exact RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl q) (RatQ.mul_zero p)) (RatQ.add_zero q)
      exact RatQ.equiv_trans (RatQ.add_congr h0 hq) (RatQ.zero_add q)
  | varX =>
      simp only [normalizeAffine, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [evalBivar, polyEval]
      have h1 : RatQ.Equiv (RatQ.add RatQ.one (RatQ.mul p RatQ.zero)) RatQ.one :=
        RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) (RatQ.mul_zero p)) (RatQ.add_zero RatQ.one)
      have hx : RatQ.Equiv (RatQ.mul (RatQ.add RatQ.one (RatQ.mul p RatQ.zero)) x) x :=
        RatQ.equiv_trans (RatQ.mul_congr h1 (RatQ.equiv_refl x)) (RatQ.one_mul x)
      exact RatQ.equiv_trans (RatQ.add_congr hx (RatQ.equiv_refl RatQ.zero)) (RatQ.add_zero x)
  | param =>
      simp only [normalizeAffine, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [evalBivar, polyEval]
      have h0 := RatQ.zero_mul x
      have h1 : RatQ.Equiv (RatQ.add RatQ.one (RatQ.mul p RatQ.zero)) RatQ.one :=
        RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) (RatQ.mul_zero p)) (RatQ.add_zero RatQ.one)
      have hp : RatQ.Equiv (RatQ.add RatQ.zero (RatQ.mul p (RatQ.add RatQ.one (RatQ.mul p RatQ.zero)))) p := by
        apply RatQ.equiv_trans (RatQ.zero_add _)
        exact RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl p) h1) (RatQ.mul_one p)
      exact RatQ.equiv_trans (RatQ.add_congr h0 hp) (RatQ.zero_add p)
  | add u v ihu ihv =>
      unfold normalizeAffine at h
      cases hu : normalizeAffine u with
      | none => simp [hu] at h
      | some uv1 =>
        rcases uv1 with ⟨a1, b1⟩
        cases hv : normalizeAffine v with
        | none => simp [hu, hv] at h
        | some uv2 =>
          rcases uv2 with ⟨a2, b2⟩
          simp only [hu, hv, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [evalBivar]
          have ha := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_add a1 a2 p)
          have hb := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_add b1 b2 p)
          have hax := RatQ.equiv_trans (RatQ.mul_congr ha (RatQ.equiv_refl x))
            (RatQ.right_distrib (polyEval a1 p) (polyEval a2 p) x)
          have hsum := RatQ.equiv_trans (RatQ.add_congr hax hb)
            (RatQ.equiv_symm (rat_add_interchange _ _ _ _))
          exact RatQ.equiv_trans hsum (RatQ.add_congr (ihu a1 b1 hu) (ihv a2 b2 hv))
  | sub u v ihu ihv =>
      unfold normalizeAffine at h
      cases hu : normalizeAffine u with
      | none => simp [hu] at h
      | some uv1 =>
        rcases uv1 with ⟨a1, b1⟩
        cases hv : normalizeAffine v with
        | none => simp [hu, hv] at h
        | some uv2 =>
          rcases uv2 with ⟨a2, b2⟩
          simp only [hu, hv, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [evalBivar]
          have ha := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_sub a1 a2 p)
          have hb := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_sub b1 b2 p)
          have hax := RatQ.equiv_trans (RatQ.mul_congr ha (RatQ.equiv_refl x))
            (rat_sub_mul_right (polyEval a1 p) (polyEval a2 p) x)
          have hsum := RatQ.equiv_trans (RatQ.add_congr hax hb)
            (RatQ.equiv_symm (rat_sub_distrib_add _ _ _ _))
          exact RatQ.equiv_trans hsum (RatQ.sub_congr (ihu a1 b1 hu) (ihv a2 b2 hv))
  | mul u v ihu ihv =>
      unfold normalizeAffine at h
      cases hu : normalizeAffine u with
      | none => simp [hu] at h
      | some uv1 =>
        rcases uv1 with ⟨a1, b1⟩
        cases hv : normalizeAffine v with
        | none => simp [hu, hv] at h
        | some uv2 =>
          rcases uv2 with ⟨a2, b2⟩
          simp only [hu, hv] at h
          split at h
          · next ha1 =>
            have ha1_nil : a1 = [] := by cases a1 with | nil => rfl | cons _ _ => simp at ha1
            subst ha1_nil
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [evalBivar]
            have hu' := ihu [] b1 hu
            simp only [polyEval] at hu'
            have hu_b1 : RatQ.Equiv (polyEval b1 p) (evalBivar p x u) :=
              RatQ.equiv_trans (RatQ.equiv_symm (RatQ.zero_add _))
                (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_symm (RatQ.zero_mul x)) (RatQ.equiv_refl _)) hu')
            have hv' := ihv a2 b2 hv
            have hA := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_mul b1 a2 p)
            have hB := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_mul b1 b2 p)
            have hAx := RatQ.equiv_trans (RatQ.mul_congr hA (RatQ.equiv_refl x))
              (RatQ.mul_assoc (polyEval b1 p) (polyEval a2 p) x)
            have hdist := RatQ.equiv_trans (RatQ.add_congr hAx hB)
              (RatQ.equiv_symm (RatQ.left_distrib (polyEval b1 p) (RatQ.mul (polyEval a2 p) x) (polyEval b2 p)))
            exact RatQ.equiv_trans hdist (RatQ.mul_congr hu_b1 hv')
          · split at h
            · next ha2 =>
              have ha2_nil : a2 = [] := by cases a2 with | nil => rfl | cons _ _ => simp at ha2
              subst ha2_nil
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [evalBivar]
              have hv' := ihv [] b2 hv
              simp only [polyEval] at hv'
              have hv_b2 : RatQ.Equiv (polyEval b2 p) (evalBivar p x v) :=
                RatQ.equiv_trans (RatQ.equiv_symm (RatQ.zero_add _))
                  (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_symm (RatQ.zero_mul x)) (RatQ.equiv_refl _)) hv')
              have hu' := ihu a1 b1 hu
              have hA := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_mul a1 b2 p)
              have hB := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_mul b1 b2 p)
              have hAx : RatQ.Equiv (RatQ.mul (polyEval (polyTrim (polyMul a1 b2)) p) x)
                  (RatQ.mul (RatQ.mul (polyEval a1 p) x) (polyEval b2 p)) := by
                apply RatQ.equiv_trans (RatQ.mul_congr hA (RatQ.equiv_refl x))
                apply RatQ.equiv_trans (RatQ.mul_assoc (polyEval a1 p) (polyEval b2 p) x)
                apply RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (RatQ.mul_comm (polyEval b2 p) x))
                exact RatQ.equiv_symm (RatQ.mul_assoc (polyEval a1 p) x (polyEval b2 p))
              have hdist := RatQ.equiv_trans (RatQ.add_congr hAx hB)
                (RatQ.equiv_symm (RatQ.right_distrib (RatQ.mul (polyEval a1 p) x) (polyEval b1 p) (polyEval b2 p)))
              exact RatQ.equiv_trans hdist (RatQ.mul_congr hu' hv_b2)
            · cases h
  | pow base k ihb =>
      cases k with
      | zero =>
          simp only [normalizeAffine, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [evalBivar, RatQ.pow, polyEval]
          have h1 : RatQ.Equiv (RatQ.add RatQ.one (RatQ.mul p RatQ.zero)) RatQ.one :=
            RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl RatQ.one) (RatQ.mul_zero p)) (RatQ.add_zero RatQ.one)
          exact RatQ.equiv_trans (RatQ.add_congr (RatQ.zero_mul x) h1) (RatQ.zero_add RatQ.one)
      | succ k' =>
          cases k' with
          | zero =>
              simp only [normalizeAffine] at h
              simp only [evalBivar, RatQ.pow]
              exact RatQ.equiv_trans (ihb a b h) (RatQ.equiv_symm (RatQ.one_mul _))
          | succ n =>
              simp only [normalizeAffine] at h
              cases hb : normalizeAffine base with
              | none => simp [hb] at h
              | some uv =>
                rcases uv with ⟨a0, b0⟩
                simp only [hb] at h
                split at h
                · next ha0 =>
                  have ha0_nil : a0 = [] := by cases a0 with | nil => rfl | cons _ _ => simp at ha0
                  subst ha0_nil
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simp only [evalBivar]
                  have hb' := ihb [] b0 hb
                  simp only [polyEval] at hb'
                  have hb0 : RatQ.Equiv (polyEval b0 p) (evalBivar p x base) :=
                    RatQ.equiv_trans (RatQ.equiv_symm (RatQ.zero_add _))
                      (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_symm (RatQ.zero_mul x)) (RatQ.equiv_refl _)) hb')
                  have hpow := RatQ.equiv_trans (polyEval_trim _ p) (polyEval_pow b0 (n + 2) p)
                  have hfin := RatQ.equiv_trans hpow (RatQ.pow_congr hb0 (n + 2))
                  simp only [polyEval]
                  exact RatQ.equiv_trans (RatQ.add_congr (RatQ.zero_mul x) hfin) (RatQ.zero_add _)
                · cases h

/-- Outcome of a degenerate parameter branch `A(p) = 0`. -/
inductive DegenerateOutcome where
  | allBaseSet
  | noSolution
deriving DecidableEq, Repr

/-- One exceptional branch at `p = paramVal` where `A(paramVal) = 0`. -/
structure ExceptionalBranch where
  paramVal : RatQ
  outcome : DegenerateOutcome
deriving DecidableEq, Repr

def expectedExceptional (bPoly : Poly) : List RootFactor → List ExceptionalBranch
  | [] => []
  | f :: fs =>
      let out :=
        if (polyEval bPoly f.root).isZero then
          DegenerateOutcome.allBaseSet
        else
          DegenerateOutcome.noSolution
      ⟨f.root, out⟩ :: expectedExceptional bPoly fs

/-- Executable Micro-TCB checker mirroring `math_cert_legacy::param_q::check_parametric_linear_q`. -/
def checkParametricLinear
    (lhs rhs : BivarExpr)
    (genNum genDen : PolyExpr)
    (exceptional : List ExceptionalBranch)
    (aLead : RatQ)
    (aFactors : List RootFactor)
    (dCofactor : Poly) : Bool :=
  bivarCanonical lhs &&
  bivarCanonical rhs &&
  exprCanonical genNum &&
  exprCanonical genDen &&
  aLead.isCanonical &&
  (!aLead.isZero) &&
  factorsValid aFactors &&
  witnessCanonical dCofactor &&
  match normalizeAffine (.sub lhs rhs) with
  | none => false
  | some (aPoly, bPoly) =>
      let nPoly := normalize genNum
      let dPoly := normalize genDen
      (aPoly == polyFromFactors aLead aFactors) &&
      (polyTrim (polyMul dPoly dCofactor) == aPoly) &&
      (polyTrim (polyAdd (polyMul aPoly nPoly) (polyMul bPoly dPoly)) == []) &&
      (exceptional == expectedExceptional bPoly aFactors)

private theorem mem_expectedExceptional_iff (bPoly : Poly) (fs : List RootFactor) (p : RatQ) :
    (∃ b ∈ expectedExceptional bPoly fs, RatQ.Equiv p b.paramVal) ↔
    (∃ f ∈ fs, RatQ.Equiv p f.root) := by
  induction fs with
  | nil => simp [expectedExceptional]
  | cons f rest ih =>
      simp only [expectedExceptional, List.mem_cons, exists_eq_or_imp]
      constructor
      · intro h; rcases h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (ih.mp h2)
      · intro h; rcases h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (ih.mpr h2)

private theorem mem_expectedExceptional_outcome (bPoly : Poly) :
    ∀ (fs : List RootFactor) (b : ExceptionalBranch),
      b ∈ expectedExceptional bPoly fs →
      (b.outcome = .allBaseSet → RatQ.Equiv (polyEval bPoly b.paramVal) RatQ.zero) ∧
      (b.outcome = .noSolution → ¬ RatQ.Equiv (polyEval bPoly b.paramVal) RatQ.zero)
  | [], _, h => by cases h
  | f :: rest, b, h => by
      simp only [expectedExceptional, List.mem_cons] at h
      rcases h with rfl | hr
      · constructor
        · intro hall
          split at hall
          · next hz =>
            rw [RatQ.equiv_zero_iff]
            unfold RatQ.isZero at hz
            exact eq_of_beq hz
          · cases hall
        · intro hno
          split at hno
          · cases hno
          · next hnz =>
            have hf : (polyEval bPoly f.root).isZero = false := Bool.eq_false_iff.mpr hnz
            exact RatQ.not_isZero_not_equiv_zero hf
      · exact mem_expectedExceptional_outcome bPoly rest b hr

private theorem polyEval_congr_arg (poly : Poly) {p1 p2 : RatQ} (h : RatQ.Equiv p1 p2) :
    RatQ.Equiv (polyEval poly p1) (polyEval poly p2) := by
  induction poly with
  | nil => exact RatQ.equiv_refl RatQ.zero
  | cons c rest ih =>
      simp only [polyEval]
      exact RatQ.add_congr (RatQ.equiv_refl c) (RatQ.mul_congr h ih)

private theorem rat_eq_iff_sub_zero (u v : RatQ) :
    RatQ.Equiv u v ↔ RatQ.Equiv (RatQ.sub u v) RatQ.zero :=
  (RatQ.sub_equiv_zero_iff u v).symm

private theorem rat_cancel_nonzero_mul {a u v : RatQ} (ha : ¬ RatQ.Equiv a RatQ.zero)
    (h : RatQ.Equiv (RatQ.mul a u) (RatQ.mul a v)) :
    RatQ.Equiv u v := by
  have hsub := (RatQ.sub_equiv_zero_iff _ _).mpr h
  have hdist : RatQ.Equiv (RatQ.mul a (RatQ.sub u v)) (RatQ.sub (RatQ.mul a u) (RatQ.mul a v)) := by
    have h1 := RatQ.mul_comm a (RatQ.sub u v)
    have h2 := rat_sub_mul_right u v a
    have h3 := RatQ.sub_congr (RatQ.mul_comm u a) (RatQ.mul_comm v a)
    exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 h3)
  have hprod := RatQ.equiv_trans hdist hsub
  have hor := (RatQ.mul_equiv_zero_iff a (RatQ.sub u v)).mp hprod
  rcases hor with hzero | huv
  · exact False.elim (ha hzero)
  · exact (RatQ.sub_equiv_zero_iff u v).mp huv

private theorem rat_linear_unique_solution {A B N D x : RatQ}
    (hA : ¬ RatQ.Equiv A RatQ.zero)
    (hD : ¬ RatQ.Equiv D RatQ.zero)
    (hrel : RatQ.Equiv (RatQ.add (RatQ.mul A N) (RatQ.mul B D)) RatQ.zero) :
    RatQ.Equiv (RatQ.add (RatQ.mul A x) B) RatQ.zero ↔
    RatQ.Equiv (RatQ.mul x D) N := by
  constructor
  · intro hsol
    -- Multiply (A*x + B = 0) by D => A*(x*D) + B*D = 0 = A*N + B*D => A*(x*D) = A*N => x*D = N
    have h1 : RatQ.Equiv (RatQ.mul (RatQ.add (RatQ.mul A x) B) D) RatQ.zero :=
      RatQ.equiv_trans (RatQ.mul_congr hsol (RatQ.equiv_refl D)) (RatQ.zero_mul D)
    have h2 := RatQ.equiv_trans (RatQ.equiv_symm (RatQ.right_distrib (RatQ.mul A x) B D)) h1
    have h3 : RatQ.Equiv (RatQ.add (RatQ.mul A (RatQ.mul x D)) (RatQ.mul B D))
        (RatQ.add (RatQ.mul A N) (RatQ.mul B D)) := by
      have ha1 := RatQ.add_congr (RatQ.equiv_symm (RatQ.mul_assoc A x D)) (RatQ.equiv_refl (RatQ.mul B D))
      exact RatQ.equiv_trans ha1 (RatQ.equiv_trans h2 (RatQ.equiv_symm hrel))
    have hsub := (RatQ.sub_equiv_zero_iff _ _).mpr h3
    have hcan : RatQ.Equiv
        (RatQ.sub (RatQ.add (RatQ.mul A (RatQ.mul x D)) (RatQ.mul B D))
                  (RatQ.add (RatQ.mul A N) (RatQ.mul B D)))
        (RatQ.sub (RatQ.mul A (RatQ.mul x D)) (RatQ.mul A N)) := by
      have hd := rat_sub_distrib_add (RatQ.mul A (RatQ.mul x D)) (RatQ.mul B D) (RatQ.mul A N) (RatQ.mul B D)
      have hz := (RatQ.sub_equiv_zero_iff (RatQ.mul B D) (RatQ.mul B D)).mpr (RatQ.equiv_refl _)
      exact RatQ.equiv_trans hd (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_refl _) hz) (RatQ.add_zero _))
    have heqA : RatQ.Equiv (RatQ.mul A (RatQ.mul x D)) (RatQ.mul A N) :=
      (RatQ.sub_equiv_zero_iff _ _).mp (RatQ.equiv_trans (RatQ.equiv_symm hcan) hsub)
    exact rat_cancel_nonzero_mul hA heqA
  · intro hxd
    -- Multiply (A*x + B) by D = A*(x*D) + B*D = A*N + B*D = 0; since D != 0, A*x + B = 0.
    have h1 : RatQ.Equiv (RatQ.mul (RatQ.add (RatQ.mul A x) B) D) RatQ.zero := by
      apply RatQ.equiv_trans (RatQ.right_distrib (RatQ.mul A x) B D)
      have ha1 := RatQ.equiv_trans (RatQ.mul_assoc A x D) (RatQ.mul_congr (RatQ.equiv_refl A) hxd)
      exact RatQ.equiv_trans (RatQ.add_congr ha1 (RatQ.equiv_refl (RatQ.mul B D))) hrel
    rcases (RatQ.mul_equiv_zero_iff _ D).mp h1 with hzero | hD0
    · exact hzero
    · exact False.elim (hD hD0)

/--
  Main Soundness, Completeness, AND Covering Partition Theorem for `ParametricLinearQ`:
  If `checkParametricLinear` returns `true`, then for EVERY rational parameter `p`:
  1. Either `p` is in the generic branch (`∀ b ∈ exceptional, ¬ p == b.paramVal`), in which
     case `genDen(p) ≠ 0` and for every `x : RatQ`, `lhs(p, x) == rhs(p, x)` iff
     `x * genDen(p) == genNum(p)` (unique solution `x = genNum(p) / genDen(p)`).
  2. Or `p` hits an exceptional branch `b ∈ exceptional` (`p == b.paramVal`), in which
     case `b.outcome = .allBaseSet` guarantees `∀ x, lhs(p, x) == rhs(p, x)` and
     `b.outcome = .noSolution` guarantees `∀ x, ¬ lhs(p, x) == rhs(p, x)`.
-/
theorem checkParametricLinear_sound_complete_and_covering
    (lhs rhs : BivarExpr)
    (genNum genDen : PolyExpr)
    (exceptional : List ExceptionalBranch)
    (aLead : RatQ) (aFactors : List RootFactor) (dCofactor : Poly)
    (h_ok : checkParametricLinear lhs rhs genNum genDen exceptional aLead aFactors dCofactor = true) :
    ∀ p : RatQ,
      ((∀ b ∈ exceptional, ¬ RatQ.Equiv p b.paramVal) ∧
        ¬ RatQ.Equiv (eval p genDen) RatQ.zero ∧
        ∀ x : RatQ,
          RatQ.Equiv (evalBivar p x lhs) (evalBivar p x rhs) ↔
          RatQ.Equiv (RatQ.mul x (eval p genDen)) (eval p genNum)) ∨
      (∃ b ∈ exceptional, RatQ.Equiv p b.paramVal ∧
        (b.outcome = .allBaseSet → ∀ x : RatQ, RatQ.Equiv (evalBivar p x lhs) (evalBivar p x rhs)) ∧
        (b.outcome = .noSolution → ∀ x : RatQ, ¬ RatQ.Equiv (evalBivar p x lhs) (evalBivar p x rhs))) := by
  unfold checkParametricLinear at h_ok
  have h_top := Bool.and_eq_true_iff.mp h_ok
  have h_match := h_top.2
  have r7 := Bool.and_eq_true_iff.mp h_top.1
  have r6 := Bool.and_eq_true_iff.mp r7.1
  have h_fv : factorsValid aFactors = true := r6.2
  have r5 := Bool.and_eq_true_iff.mp r6.1
  have h_lead_nz : aLead.isZero = false := by
    have := r5.2
    cases hz : aLead.isZero <;> simp [hz] at this ⊢
  cases h_norm : normalizeAffine (.sub lhs rhs) with
  | none => simp [h_norm] at h_match
  | some ab =>
    rcases ab with ⟨aPoly, bPoly⟩
    simp only [h_norm] at h_match
    have c4 := Bool.and_eq_true_iff.mp h_match
    have h_exc : exceptional = expectedExceptional bPoly aFactors := eq_of_beq c4.2
    have c3 := Bool.and_eq_true_iff.mp c4.1
    have h_rel : polyTrim (polyAdd (polyMul aPoly (normalize genNum)) (polyMul bPoly (normalize genDen))) = [] :=
      eq_of_beq c3.2
    have c2 := Bool.and_eq_true_iff.mp c3.1
    have h_div : polyTrim (polyMul (normalize genDen) dCofactor) = aPoly := eq_of_beq c2.2
    have h_fac : aPoly = polyFromFactors aLead aFactors := eq_of_beq c2.1
    have h_lead_ne0 : ¬ RatQ.Equiv aLead RatQ.zero := RatQ.not_isZero_not_equiv_zero h_lead_nz
    have h_pos_all : ∀ f ∈ aFactors, f.mult > 0 := factorsValid_pos h_fv
    intro p
    have h_eq_affine : ∀ x : RatQ,
        RatQ.Equiv (evalBivar p x lhs) (evalBivar p x rhs) ↔
        RatQ.Equiv (RatQ.add (RatQ.mul (polyEval aPoly p) x) (polyEval bPoly p)) RatQ.zero := by
      intro x
      have hs := normalizeAffine_sound (.sub lhs rhs) aPoly bPoly h_norm p x
      simp only [evalBivar] at hs
      rw [rat_eq_iff_sub_zero]
      exact ⟨fun h => RatQ.equiv_trans hs h, fun h => RatQ.equiv_trans (RatQ.equiv_symm hs) h⟩
    have h_a_zero_iff : RatQ.Equiv (polyEval aPoly p) RatQ.zero ↔
        ∃ f ∈ aFactors, RatQ.Equiv p f.root := by
      rw [h_fac]
      exact polyEval_fromFactors_zero_iff aLead h_lead_ne0 aFactors h_pos_all p
    by_cases hex : ∃ f ∈ aFactors, RatQ.Equiv p f.root
    · -- Exceptional branch
      right
      have hA0 : RatQ.Equiv (polyEval aPoly p) RatQ.zero := h_a_zero_iff.mpr hex
      rw [← mem_expectedExceptional_iff bPoly aFactors p, ← h_exc] at hex
      rcases hex with ⟨b, hb_mem, hp_eq⟩
      refine ⟨b, hb_mem, hp_eq, ?_, ?_⟩
      · intro hall x
        rw [h_eq_affine x]
        rw [h_exc] at hb_mem
        have hb0 := (mem_expectedExceptional_outcome bPoly aFactors b hb_mem).1 hall
        have hbp0 := RatQ.equiv_trans (polyEval_congr_arg bPoly hp_eq) hb0
        have hAx0 := RatQ.equiv_trans (RatQ.mul_congr hA0 (RatQ.equiv_refl x)) (RatQ.zero_mul x)
        exact RatQ.equiv_trans (RatQ.add_congr hAx0 hbp0) (RatQ.add_zero RatQ.zero)
      · intro hno x hsol
        rw [h_eq_affine x] at hsol
        rw [h_exc] at hb_mem
        have hbn0 := (mem_expectedExceptional_outcome bPoly aFactors b hb_mem).2 hno
        have hAx0 := RatQ.equiv_trans (RatQ.mul_congr hA0 (RatQ.equiv_refl x)) (RatQ.zero_mul x)
        have hbp0 : RatQ.Equiv (polyEval bPoly p) RatQ.zero :=
          RatQ.equiv_trans (RatQ.equiv_symm (RatQ.zero_add _))
            (RatQ.equiv_trans (RatQ.add_congr (RatQ.equiv_symm hAx0) (RatQ.equiv_refl _)) hsol)
        exact hbn0 (RatQ.equiv_trans (polyEval_congr_arg bPoly (RatQ.equiv_symm hp_eq)) hbp0)
    · -- Generic branch: A(p) != 0 and D(p) != 0
      left
      have hA_nz : ¬ RatQ.Equiv (polyEval aPoly p) RatQ.zero := fun hz => hex (h_a_zero_iff.mp hz)
      have h_no_exc : ∀ b ∈ exceptional, ¬ RatQ.Equiv p b.paramVal := by
        intro b hb heq
        rw [h_exc] at hb
        exact hex ((mem_expectedExceptional_iff bPoly aFactors p).mp ⟨b, hb, heq⟩)
      have hD_nz : ¬ RatQ.Equiv (eval p genDen) RatQ.zero := by
        intro hD0
        have hd_eval := RatQ.equiv_trans (normalize_sound genDen p) hD0
        have hmul : RatQ.Equiv (polyEval aPoly p) RatQ.zero := by
          rw [← h_div]
          apply RatQ.equiv_trans (polyEval_trim _ p)
          apply RatQ.equiv_trans (polyEval_mul (normalize genDen) dCofactor p)
          exact RatQ.equiv_trans (RatQ.mul_congr hd_eval (RatQ.equiv_refl _)) (RatQ.zero_mul _)
        exact hA_nz hmul
      have h_rel_eval : RatQ.Equiv
          (RatQ.add (RatQ.mul (polyEval aPoly p) (eval p genNum))
                    (RatQ.mul (polyEval bPoly p) (eval p genDen)))
          RatQ.zero := by
        have h1 : RatQ.Equiv (polyEval (polyTrim (polyAdd (polyMul aPoly (normalize genNum)) (polyMul bPoly (normalize genDen)))) p) RatQ.zero := by
          rw [h_rel]; exact RatQ.equiv_refl RatQ.zero
        have h2 := RatQ.equiv_trans (RatQ.equiv_symm (polyEval_trim _ p)) h1
        have h3 := RatQ.equiv_trans (RatQ.equiv_symm (polyEval_add _ _ p)) h2
        have hN := normalize_sound genNum p
        have hD := normalize_sound genDen p
        have hm1 := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (RatQ.equiv_symm hN))
          (RatQ.equiv_symm (polyEval_mul aPoly (normalize genNum) p))
        have hm2 := RatQ.equiv_trans (RatQ.mul_congr (RatQ.equiv_refl _) (RatQ.equiv_symm hD))
          (RatQ.equiv_symm (polyEval_mul bPoly (normalize genDen) p))
        exact RatQ.equiv_trans (RatQ.add_congr hm1 hm2) h3
      refine ⟨h_no_exc, hD_nz, fun x => ?_⟩
      rw [h_eq_affine x]
      exact rat_linear_unique_solution hA_nz hD_nz h_rel_eval

end RustMath.Cert
