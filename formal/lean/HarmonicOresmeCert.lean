/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive Harmonic Numbers and Nicole Oresme's (c. 1350) Harmonic Series
  Divergence Proof over exact `RatQ`:
    1. Exact harmonic partial sums `H_n = sum_{j=1}^{n} 1/j` in `RatQ`
    2. Strict monotonicity `H_n < H_{n+1}` and `m <= n -> H_m <= H_n`
    3. Exact block-splitting identity `H_{a + b} ≈ H_a + sum_{j=1}^{b} 1/(a + j)`
    4. Exact lower bound on any harmonic block:
         `b / (a + b) <= sum_{j=1}^{b} 1/(a + j)` (for `a + b > 0`)
    5. Oresme's dyadic block theorem:
         `1/2 <= H_{2^{k+1}} - H_{2^k}`  and  `1 + k/2 <= H_{2^k}` for ALL `k : Nat`
    6. Constructive divergence / unboundedness of the harmonic series:
         `∀ M : Nat, ∃ N : Nat, M <= H_N` (witnessed explicitly by `N = 2^(2 * M)`).
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity
import RatIntervalCert

namespace RustMath.Cert

/-- Unit fraction `1 / (k + 1)` in `RatQ`. -/
def invNat (k : Nat) : RatQ := ⟨1, k + 1, Nat.succ_pos k⟩

/-- Exact `n`-th harmonic number `H_n = sum_{j=1}^{n} 1/j` in `RatQ`. -/
def harmonic : Nat → RatQ
  | 0 => RatQ.ofInt 0
  | n + 1 => RatQ.add (harmonic n) (invNat n)

/-- Harmonic block `sum_{j=0}^{len-1} 1 / (start + j + 1)` (i.e. `H_{start + len} - H_{start}`). -/
def harmonicBlock (start : Nat) : Nat → RatQ
  | 0 => RatQ.ofInt 0
  | len + 1 => RatQ.add (harmonicBlock start len) (invNat (start + len))

/-- Strict rational inequality `a < b` via cross-multiplication. -/
def harmLt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem harmLt_of_equiv_right {a b b' : RatQ} (heq : RatQ.Equiv b b') (h : harmLt a b) :
    harmLt a b' := by
  unfold harmLt RatQ.Equiv at *
  have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
  have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
  have hb' : (b'.den : Int) > 0 := Int.natCast_pos.mpr b'.den_pos
  have h1 : a.num * (b.den : Int) * (b'.den : Int) < b.num * (a.den : Int) * (b'.den : Int) :=
    Int.mul_lt_mul_of_pos_right h hb'
  have eqL : a.num * (b.den : Int) * (b'.den : Int) = a.num * (b'.den : Int) * (b.den : Int) := by ac_rfl
  have eqR : b.num * (a.den : Int) * (b'.den : Int) = b.num * (b'.den : Int) * (a.den : Int) := by ac_rfl
  have eqR2 : b'.num * (b.den : Int) * (a.den : Int) = b'.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [eqL, eqR, heq, eqR2] at h1
  if hlt : a.num * (b'.den : Int) < b'.num * (a.den : Int) then
    exact hlt
  else
    have hge : b'.num * (a.den : Int) * (b.den : Int) ≤ a.num * (b'.den : Int) * (b.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private theorem invNat_pos_add_gt (x : RatQ) (k : Nat) :
    harmLt x (RatQ.add x (invNat k)) := by
  apply harmLt_of_equiv_right (RatQ.equiv_symm (RatQ.add_equiv_raw x (invNat k)))
  unfold harmLt invNat
  simp only [Int.natCast_mul]
  have hdx : (x.den : Int) > 0 := Int.natCast_pos.mpr x.den_pos
  have hsq : (x.den : Int) * (x.den : Int) > 0 := Int.mul_pos hdx hdx
  have eq1 : x.num * ((x.den : Int) * ((k + 1 : Nat) : Int)) =
      x.num * ((k + 1 : Nat) : Int) * (x.den : Int) := by ac_rfl
  have eq2 : (x.num * ((k + 1 : Nat) : Int) + 1 * (x.den : Int)) * (x.den : Int) =
      x.num * ((k + 1 : Nat) : Int) * (x.den : Int) + (x.den : Int) * (x.den : Int) := by
    rw [Int.add_mul, Int.one_mul]
  rw [eq1, eq2]
  omega

/-- 1. Strict monotonicity of harmonic numbers: `H_n < H_{n+1}` for all `n`. -/
theorem harmonic_strict_mono_step (n : Nat) :
    harmLt (harmonic n) (harmonic (n + 1)) :=
  invNat_pos_add_gt (harmonic n) n

/-- 1b. Non-strict monotonicity: `m <= n -> H_m <= H_n`. -/
theorem harmonic_mono {m n : Nat} (hle : m ≤ n) :
    ratLe (harmonic m) (harmonic n) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
    exact ratLe_refl _
  | succ k ih =>
    by_cases hEq : m = k + 1
    · rw [hEq]; exact ratLe_refl _
    · have h1 := ih (by omega)
      have h2 : ratLe (harmonic k) (harmonic (k + 1)) := by
        have hlt := harmonic_strict_mono_step k
        unfold harmLt at hlt
        unfold ratLe
        omega
      exact ratLe_trans h1 h2

private theorem ratQ_add_zero_right_equiv (a : RatQ) :
    RatQ.Equiv (RatQ.add a (RatQ.ofInt 0)) a := by
  apply RatQ.equiv_trans (RatQ.add_equiv_raw a (RatQ.ofInt 0))
  unfold RatQ.Equiv RatQ.ofInt
  simp

private theorem ratQ_add_assoc_equiv (a b c : RatQ) :
    RatQ.Equiv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  have h1 := RatQ.add_equiv_raw (RatQ.add a b) c
  have h2 := RatQ.add_equiv_raw a b
  have h3 := RatQ.add_equiv_raw a (RatQ.add b c)
  have h4 := RatQ.add_equiv_raw b c
  have hL : RatQ.Equiv (RatQ.add (RatQ.add a b) c)
      ⟨(a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
          c.num * ((a.den * b.den : Nat) : Int),
        a.den * b.den * c.den,
        Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos⟩ := by
    apply RatQ.equiv_trans h1
    unfold RatQ.Equiv at h2 ⊢
    simp only [Int.natCast_mul] at h2 ⊢
    have eq1 : (RatQ.add a b).num * (c.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
        ((RatQ.add a b).num * ((a.den : Int) * (b.den : Int))) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
    have eq2 : c.num * ((RatQ.add a b).den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
        c.num * ((a.den : Int) * (b.den : Int)) * ((RatQ.add a b).den : Int) * (c.den : Int) := by ac_rfl
    have eq3 : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) *
          (((RatQ.add a b).den : Int) * (c.den : Int)) =
        ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((RatQ.add a b).den : Int)) *
          ((c.den : Int) * (c.den : Int)) := by ac_rfl
    have eq4 : c.num * ((a.den : Int) * (b.den : Int)) * (((RatQ.add a b).den : Int) * (c.den : Int)) =
        c.num * ((a.den : Int) * (b.den : Int)) * ((RatQ.add a b).den : Int) * (c.den : Int) := by ac_rfl
    rw [Int.add_mul, Int.add_mul, eq1, eq2, eq3, eq4, h2]
  have hR : RatQ.Equiv (RatQ.add a (RatQ.add b c))
      ⟨a.num * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int),
        a.den * (b.den * c.den),
        Nat.mul_pos a.den_pos (Nat.mul_pos b.den_pos c.den_pos)⟩ := by
    apply RatQ.equiv_trans h3
    unfold RatQ.Equiv at h4 ⊢
    simp only [Int.natCast_mul] at h4 ⊢
    have eq1 : a.num * ((RatQ.add b c).den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * ((RatQ.add b c).den : Int)) := by ac_rfl
    have eq2 : (RatQ.add b c).num * (a.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
        ((RatQ.add b c).num * ((b.den : Int) * (c.den : Int))) * ((a.den : Int) * (a.den : Int)) := by ac_rfl
    have eq3 : (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) *
          ((a.den : Int) * ((RatQ.add b c).den : Int)) =
        ((b.num * (c.den : Int) + c.num * (b.den : Int)) * ((RatQ.add b c).den : Int)) *
          ((a.den : Int) * (a.den : Int)) := by ac_rfl
    rw [Int.add_mul, Int.add_mul, eq1, eq2, eq3, h4]
  apply RatQ.equiv_trans hL
  apply RatQ.equiv_trans _ (RatQ.equiv_symm hR)
  unfold RatQ.Equiv
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3]
  omega

private theorem ratQ_add_equiv_left {a a' : RatQ} (h : RatQ.Equiv a a') (b : RatQ) :
    RatQ.Equiv (RatQ.add a b) (RatQ.add a' b) := by
  have h1 : ratLe (RatQ.add a b) (RatQ.add a' b) :=
    ratLe_add (by unfold RatQ.Equiv at h; unfold ratLe; omega) (ratLe_refl b)
  have h2 : ratLe (RatQ.add a' b) (RatQ.add a b) :=
    ratLe_add (by unfold RatQ.Equiv at h; unfold ratLe; omega) (ratLe_refl b)
  unfold ratLe at h1 h2
  unfold RatQ.Equiv
  omega

/-- 2. Exact block-splitting identity: `H_{a + b} ≈ H_a + harmonicBlock a b`. -/
theorem harmonic_add_split (a b : Nat) :
    RatQ.Equiv (harmonic (a + b)) (RatQ.add (harmonic a) (harmonicBlock a b)) := by
  induction b with
  | zero =>
    change RatQ.Equiv (harmonic a) (RatQ.add (harmonic a) (RatQ.ofInt 0))
    exact RatQ.equiv_symm (ratQ_add_zero_right_equiv (harmonic a))
  | succ k ih =>
    have hstep : harmonic (a + (k + 1)) = RatQ.add (harmonic (a + k)) (invNat (a + k)) := rfl
    rw [hstep]
    have hcong : RatQ.Equiv (RatQ.add (harmonic (a + k)) (invNat (a + k)))
        (RatQ.add (RatQ.add (harmonic a) (harmonicBlock a k)) (invNat (a + k))) :=
      ratQ_add_equiv_left ih (invNat (a + k))
    exact RatQ.equiv_trans hcong (ratQ_add_assoc_equiv (harmonic a) (harmonicBlock a k) (invNat (a + k)))

private theorem frac_step_add (n m d : Nat) (hd : d > 0) :
    RatQ.Equiv (RatQ.add ⟨n, d, hd⟩ ⟨m, d, hd⟩) ⟨((n + m : Nat) : Int), d, hd⟩ := by
  apply RatQ.equiv_trans (RatQ.add_equiv_raw ⟨n, d, hd⟩ ⟨m, d, hd⟩)
  unfold RatQ.Equiv
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_add]
  rw [Int.add_mul, Int.add_mul]
  have e1 : (n : Int) * (d : Int) * (d : Int) = (n : Int) * ((d : Int) * (d : Int)) := by ac_rfl
  have e2 : (m : Int) * (d : Int) * (d : Int) = (m : Int) * ((d : Int) * (d : Int)) := by ac_rfl
  rw [e1, e2]

/-- 3. Lower bound on any harmonic block by its smallest term:
       for every `bound >= start + len`, `len / bound <= harmonicBlock start len`. -/
theorem harmonicBlock_ge_scaled (start len bound : Nat) (hbound : start + len ≤ bound) (hb : bound > 0) :
    ratLe ⟨len, bound, hb⟩ (harmonicBlock start len) := by
  induction len with
  | zero =>
    unfold harmonicBlock RatQ.ofInt ratLe
    simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hterm : ratLe ⟨1, bound, hb⟩ (invNat (start + k)) := by
      unfold ratLe invNat
      dsimp only
      omega
    have hsum := ratLe_add ih' hterm
    have heq := frac_step_add k 1 bound hb
    exact ratLe_of_equiv_left (RatQ.equiv_symm heq) hsum

/-- 4. Oresme's dyadic block theorem:
       every dyadic block `sum_{j = 2^k + 1}^{2^{k+1}} 1/j` is at least `1/2`. -/
theorem harmonicBlock_dyadic_ge_half (k : Nat) :
    ratLe ⟨1, 2, by omega⟩ (harmonicBlock (2 ^ k) (2 ^ k)) := by
  have hpow : 2 ^ k > 0 := Nat.pow_pos (by omega : 0 < 2)
  have hpos : 2 ^ k + 2 ^ k > 0 := by omega
  have hblk := harmonicBlock_ge_scaled (2 ^ k) (2 ^ k) (2 ^ k + 2 ^ k) (Nat.le_refl _) hpos
  have hhalf : RatQ.Equiv ⟨1, 2, by omega⟩ ⟨(2 ^ k : Nat), 2 ^ k + 2 ^ k, hpos⟩ := by
    unfold RatQ.Equiv
    dsimp only
    omega
  exact ratLe_of_equiv_left hhalf hblk

/-- 5. Oresme's Divergence Bound:
       for EVERY `k : Nat`, `1 + k/2 <= H_{2^k}` (written `(2 + k) / 2 <= H_{2^k}`). -/
theorem harmonic_oresme_bound (k : Nat) :
    ratLe ⟨(2 + k : Nat), 2, by omega⟩ (harmonic (2 ^ k)) := by
  induction k with
  | zero =>
    have h1 : harmonic (2 ^ 0) = RatQ.add (RatQ.ofInt 0) (invNat 0) := rfl
    rw [h1]
    have hval : RatQ.Equiv (RatQ.add (RatQ.ofInt 0) (invNat 0)) ⟨1, 1, by omega⟩ := by
      apply RatQ.equiv_trans (RatQ.add_equiv_raw (RatQ.ofInt 0) (invNat 0))
      unfold RatQ.Equiv RatQ.ofInt invNat
      dsimp only
      omega
    apply ratLe_of_equiv_right (RatQ.equiv_symm hval)
    unfold ratLe
    dsimp only
    omega
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    have hsplit := harmonic_add_split (2 ^ m) (2 ^ m)
    have hblk := harmonicBlock_dyadic_ge_half m
    have hadd := ratLe_add ih hblk
    have hfrac := frac_step_add (2 + m) 1 2 (by omega)
    have h1 := ratLe_of_equiv_left (RatQ.equiv_symm hfrac) hadd
    exact ratLe_of_equiv_right (RatQ.equiv_symm hsplit) h1

/-- 6. Constructive unboundedness of the harmonic series:
       for every natural bound `M`, `H_{2^(2 * M)} >= M`. -/
theorem harmonic_unbounded (M : Nat) :
    ∃ N : Nat, ratLe (RatQ.ofInt M) (harmonic N) := by
  refine ⟨2 ^ (2 * M), ?_⟩
  have h := harmonic_oresme_bound (2 * M)
  have hle : ratLe (RatQ.ofInt M) ⟨(2 + 2 * M : Nat), 2, by omega⟩ := by
    unfold ratLe RatQ.ofInt
    dsimp only
    omega
  exact ratLe_trans hle h

end RustMath.Cert
