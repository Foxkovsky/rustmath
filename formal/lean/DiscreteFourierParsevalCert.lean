/-
  RustMath v5.3 Formal TCB Axiomatization (Lean 4):
  Constructive 4-Point Discrete Fourier Transform (DFT-4) over Gaussian Integers Z[i]
  and 4-Point Walsh-Hadamard Transform over Z:
    1. Exact DFT-4 and unscaled inverse IDFT-4 on `Vec4G` (`Z[i]^4`)
    2. Exact Fourier Inversion Theorem:
         `idft4 (dft4 x) = 4 • x`  and  `dft4 (idft4 x) = 4 • x`
    3. Exact Time-Reversal & Order-4 Periodicity:
         `dft4 (dft4 x) = 4 • rev4 x`  and  `dft4^4 x = 16 • x`
    4. Exact Parseval Energy Conservation Theorem for ALL `x ∈ Z[i]^4`:
         `sum_{k=0}^3 |X_k|^2 = 4 * sum_{n=0}^3 |x_n|^2`
    5. Exact Circular Convolution Theorem for ALL `x, y ∈ Z[i]^4`:
         `dft4 (conv4 x y) = pointMul4 (dft4 x) (dft4 y)`
    6. Exact 4-Point Walsh-Hadamard Involution (`H_4^2 = 4 I_4`) & Parseval Identity.
  Uses only Lean 4 core (zero external dependencies, zero `sorry`, zero custom axioms).
-/
import PolyIdentity

namespace RustMath.Cert

/-- Gaussian integer `re + im * i` (`Z[i]`). -/
structure DftGauss where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def DftGauss.add (z w : DftGauss) : DftGauss := ⟨z.re + w.re, z.im + w.im⟩
def DftGauss.sub (z w : DftGauss) : DftGauss := ⟨z.re - w.re, z.im - w.im⟩
def DftGauss.neg (z : DftGauss) : DftGauss := ⟨-z.re, -z.im⟩
def DftGauss.mul (z w : DftGauss) : DftGauss := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def DftGauss.mulI (z : DftGauss) : DftGauss := ⟨-z.im, z.re⟩
def DftGauss.mulNegI (z : DftGauss) : DftGauss := ⟨z.im, -z.re⟩
def DftGauss.scale (k : Int) (z : DftGauss) : DftGauss := ⟨k * z.re, k * z.im⟩
def DftGauss.normSq (z : DftGauss) : Int := z.re * z.re + z.im * z.im

/-- 4-point signal vector over `Z[i]`. -/
structure Vec4G where
  x0 : DftGauss
  x1 : DftGauss
  x2 : DftGauss
  x3 : DftGauss
  deriving DecidableEq, Repr

/-- Exact 4-point Discrete Fourier Transform (`ω = -i`):
    `X_k = sum_{n=0}^3 x_n * (-i)^{n*k}`. -/
def dft4 (v : Vec4G) : Vec4G :=
  ⟨DftGauss.add (DftGauss.add v.x0 v.x1) (DftGauss.add v.x2 v.x3),
   DftGauss.add (DftGauss.sub v.x0 v.x2) (DftGauss.sub (DftGauss.mulI v.x3) (DftGauss.mulI v.x1)),
   DftGauss.add (DftGauss.sub v.x0 v.x1) (DftGauss.sub v.x2 v.x3),
   DftGauss.add (DftGauss.sub v.x0 v.x2) (DftGauss.sub (DftGauss.mulI v.x1) (DftGauss.mulI v.x3))⟩

/-- Unscaled inverse 4-point DFT (`ω^{-1} = +i`). -/
def idft4 (v : Vec4G) : Vec4G :=
  ⟨DftGauss.add (DftGauss.add v.x0 v.x1) (DftGauss.add v.x2 v.x3),
   DftGauss.add (DftGauss.sub v.x0 v.x2) (DftGauss.sub (DftGauss.mulI v.x1) (DftGauss.mulI v.x3)),
   DftGauss.add (DftGauss.sub v.x0 v.x1) (DftGauss.sub v.x2 v.x3),
   DftGauss.add (DftGauss.sub v.x0 v.x2) (DftGauss.sub (DftGauss.mulI v.x3) (DftGauss.mulI v.x1))⟩

/-- Scalar multiplication on `Vec4G`. -/
def Vec4G.scale (k : Int) (v : Vec4G) : Vec4G :=
  ⟨DftGauss.scale k v.x0, DftGauss.scale k v.x1, DftGauss.scale k v.x2, DftGauss.scale k v.x3⟩

/-- Cyclic time reversal `[x0, x3, x2, x1]`. -/
def Vec4G.rev (v : Vec4G) : Vec4G := ⟨v.x0, v.x3, v.x2, v.x1⟩

/-- Total squared energy `sum_{n=0}^3 |x_n|^2`. -/
def Vec4G.energy (v : Vec4G) : Int :=
  v.x0.normSq + v.x1.normSq + v.x2.normSq + v.x3.normSq

/-- Exact 4-point cyclic convolution `(x * y)_n = sum_{m=0}^3 x_m * y_{(n-m) mod 4}`. -/
def conv4 (x y : Vec4G) : Vec4G :=
  ⟨DftGauss.add (DftGauss.add (DftGauss.mul x.x0 y.x0) (DftGauss.mul x.x1 y.x3))
              (DftGauss.add (DftGauss.mul x.x2 y.x2) (DftGauss.mul x.x3 y.x1)),
   DftGauss.add (DftGauss.add (DftGauss.mul x.x0 y.x1) (DftGauss.mul x.x1 y.x0))
              (DftGauss.add (DftGauss.mul x.x2 y.x3) (DftGauss.mul x.x3 y.x2)),
   DftGauss.add (DftGauss.add (DftGauss.mul x.x0 y.x2) (DftGauss.mul x.x1 y.x1))
              (DftGauss.add (DftGauss.mul x.x2 y.x0) (DftGauss.mul x.x3 y.x3)),
   DftGauss.add (DftGauss.add (DftGauss.mul x.x0 y.x3) (DftGauss.mul x.x1 y.x2))
              (DftGauss.add (DftGauss.mul x.x2 y.x1) (DftGauss.mul x.x3 y.x0))⟩

/-- Componentwise product on `Vec4G`. -/
def pointMul4 (x y : Vec4G) : Vec4G :=
  ⟨DftGauss.mul x.x0 y.x0, DftGauss.mul x.x1 y.x1, DftGauss.mul x.x2 y.x2, DftGauss.mul x.x3 y.x3⟩

/-- 1a. Exact Fourier Inversion Theorem: `idft4 (dft4 x) = 4 • x`. -/
theorem idft4_dft4 (v : Vec4G) : idft4 (dft4 v) = Vec4G.scale 4 v := by
  cases v with | mk x0 x1 x2 x3 =>
  cases x0; cases x1; cases x2; cases x3
  simp only [idft4, dft4, Vec4G.scale, DftGauss.add, DftGauss.sub, DftGauss.mulI, DftGauss.scale]
  congr 1 <;> (congr 1 <;> omega)

/-- 1b. Exact Forward-Inverse Theorem: `dft4 (idft4 x) = 4 • x`. -/
theorem dft4_idft4 (v : Vec4G) : dft4 (idft4 v) = Vec4G.scale 4 v := by
  cases v with | mk x0 x1 x2 x3 =>
  cases x0; cases x1; cases x2; cases x3
  simp only [idft4, dft4, Vec4G.scale, DftGauss.add, DftGauss.sub, DftGauss.mulI, DftGauss.scale]
  congr 1 <;> (congr 1 <;> omega)

/-- 2a. Exact Time-Reversal Duality: `dft4 (dft4 x) = 4 • rev x`. -/
theorem dft4_twice (v : Vec4G) : dft4 (dft4 v) = Vec4G.scale 4 (Vec4G.rev v) := by
  cases v with | mk x0 x1 x2 x3 =>
  cases x0; cases x1; cases x2; cases x3
  simp only [dft4, Vec4G.scale, Vec4G.rev, DftGauss.add, DftGauss.sub, DftGauss.mulI, DftGauss.scale]
  congr 1 <;> (congr 1 <;> omega)

/-- 2b. Exact Order-4 Periodicity: `dft4 (dft4 (dft4 (dft4 x))) = 16 • x`. -/
theorem dft4_pow4 (v : Vec4G) :
    dft4 (dft4 (dft4 (dft4 v))) = Vec4G.scale 16 v := by
  cases v with | mk x0 x1 x2 x3 =>
  cases x0; cases x1; cases x2; cases x3
  simp only [dft4, Vec4G.scale, DftGauss.add, DftGauss.sub, DftGauss.mulI, DftGauss.scale]
  congr 1 <;> (congr 1 <;> omega)

private theorem parseval_int_4 (a0 a1 a2 a3 b0 b1 b2 b3 : Int) :
    (a0 + a1 + (a2 + a3)) * (a0 + a1 + (a2 + a3)) +
    (b0 + b1 + (b2 + b3)) * (b0 + b1 + (b2 + b3)) +
    (a0 - a2 + (-b3 - -b1)) * (a0 - a2 + (-b3 - -b1)) +
    (b0 - b2 + (a3 - a1)) * (b0 - b2 + (a3 - a1)) +
    (a0 - a1 + (a2 - a3)) * (a0 - a1 + (a2 - a3)) +
    (b0 - b1 + (b2 - b3)) * (b0 - b1 + (b2 - b3)) +
    (a0 - a2 + (-b1 - -b3)) * (a0 - a2 + (-b1 - -b3)) +
    (b0 - b2 + (a1 - a3)) * (b0 - b2 + (a1 - a3)) =
    4 * (a0 * a0 + b0 * b0 + (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) + (a3 * a3 + b3 * b3)) := by
  have p : ∀ u v : Int, (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) := by
    intro u v
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c : u * v = v * u := Int.mul_comm u v
    rw [c]; omega
  have h1 := p (a0 + a2) (a1 + a3)
  have h2 := p (b0 + b2) (b1 + b3)
  have h3 := p (a0 - a2) (b1 - b3)
  have h4 := p (b0 - b2) (a3 - a1)
  have h5 := p a0 a2
  have h6 := p a1 a3
  have h7 := p b0 b2
  have h8 := p b1 b3
  have eq1 : a0 + a1 + (a2 + a3) = (a0 + a2) + (a1 + a3) := by omega
  have eq2 : a0 - a1 + (a2 - a3) = (a0 + a2) - (a1 + a3) := by omega
  have eq3 : b0 + b1 + (b2 + b3) = (b0 + b2) + (b1 + b3) := by omega
  have eq4 : b0 - b1 + (b2 - b3) = (b0 + b2) - (b1 + b3) := by omega
  have eq5 : a0 - a2 + (-b3 - -b1) = (a0 - a2) + (b1 - b3) := by omega
  have eq6 : a0 - a2 + (-b1 - -b3) = (a0 - a2) - (b1 - b3) := by omega
  have eq7 : b0 - b2 + (a3 - a1) = (b0 - b2) + (a3 - a1) := by omega
  have eq8 : b0 - b2 + (a1 - a3) = (b0 - b2) - (a3 - a1) := by omega
  have eq9 : (a3 - a1) * (a3 - a1) = (a1 - a3) * (a1 - a3) := by
    have : a3 - a1 = -(a1 - a3) := by omega
    rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8]
  omega

/-- 3. Exact Parseval Energy Conservation Theorem for ALL `v ∈ Z[i]^4`:
       `energy (dft4 v) = 4 * energy v`. -/
theorem dft4_parseval (v : Vec4G) :
    (dft4 v).energy = 4 * v.energy := by
  cases v with | mk x0 x1 x2 x3 =>
  cases x0 with | mk r0 i0 =>
  cases x1 with | mk r1 i1 =>
  cases x2 with | mk r2 i2 =>
  cases x3 with | mk r3 i3 =>
  simp only [Vec4G.energy, dft4, DftGauss.normSq, DftGauss.add, DftGauss.sub, DftGauss.mulI]
  have h := parseval_int_4 r0 r1 r2 r3 i0 i1 i2 i3
  omega

/-- 4. Exact Circular Convolution Theorem for ALL `x, y ∈ Z[i]^4`:
       `dft4 (conv4 x y) = pointMul4 (dft4 x) (dft4 y)`. -/
theorem dft4_conv_eq_mul (x y : Vec4G) :
    dft4 (conv4 x y) = pointMul4 (dft4 x) (dft4 y) := by
  cases x with | mk x0 x1 x2 x3 =>
  cases y with | mk y0 y1 y2 y3 =>
  cases x0; cases x1; cases x2; cases x3
  cases y0; cases y1; cases y2; cases y3
  simp only [dft4, conv4, pointMul4, DftGauss.add, DftGauss.sub, DftGauss.mul, DftGauss.mulI]
  congr 1 <;> (congr 1 <;> (
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    omega))

/-- 4-point Walsh-Hadamard transform over `Int^4`:
    `H_4 = [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]`. -/
def wht4 (a0 a1 a2 a3 : Int) : Int × Int × Int × Int :=
  (a0 + a1 + a2 + a3,
   a0 - a1 + a2 - a3,
   a0 + a1 - a2 - a3,
   a0 - a1 - a2 + a3)

/-- 5a. Exact 4-point Walsh-Hadamard Involution: `H_4 (H_4 x) = 4 • x`. -/
theorem wht4_invol (a0 a1 a2 a3 : Int) :
    let (b0, b1, b2, b3) := wht4 a0 a1 a2 a3
    wht4 b0 b1 b2 b3 = (4 * a0, 4 * a1, 4 * a2, 4 * a3) := by
  unfold wht4
  dsimp only
  congr 1 <;> try omega
  congr 1 <;> try omega
  congr 1 <;> omega

/-- 5b. Exact 4-point Walsh-Hadamard Parseval Identity:
       `sum (H_4 x)_k^2 = 4 * sum x_n^2`. -/
theorem wht4_parseval (a0 a1 a2 a3 : Int) :
    let (b0, b1, b2, b3) := wht4 a0 a1 a2 a3
    b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 =
      4 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) := by
  unfold wht4
  dsimp only
  have p : ∀ u v : Int, (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) := by
    intro u v
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c : u * v = v * u := Int.mul_comm u v
    rw [c]; omega
  have h1 := p (a0 + a2) (a1 + a3)
  have h2 := p (a0 - a2) (a1 - a3)
  have h3 := p a0 a2
  have h4 := p a1 a3
  have e1 : a0 + a1 + a2 + a3 = (a0 + a2) + (a1 + a3) := by omega
  have e2 : a0 - a1 + a2 - a3 = (a0 + a2) - (a1 + a3) := by omega
  have e3 : a0 + a1 - a2 - a3 = (a0 - a2) + (a1 - a3) := by omega
  have e4 : a0 - a1 - a2 + a3 = (a0 - a2) - (a1 - a3) := by omega
  rw [e1, e2, e3, e4]
  omega

end RustMath.Cert
