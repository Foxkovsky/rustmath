/-
  Shared positive and mutation conformance suite mirroring `crates/math-cert-legacy/tests/conformance.rs`.
  Every case is checked by kernel reduction (`decide`) with zero `sorry`.
-/
import PolyIdentity
import PolyRootCert
import LinearSystemCert
import RationalCancelCert
import PolyIneqCert
import ParametricLinearCert
import PolyDivCert
import PolyDerivCert
import PolyIntegralCert
import MatrixEigenCert
import GeoSeriesCert
import ComplexArithCert
import CombinatoricsCert
import ModularArithCert
import ConicSectionCert
import MatrixDecompCert
import OdePolyCert
import TaylorExpandCert
import VectorAlgebraCert
import LaplaceCert
import MultivarDerivCert
import ImplicitDerivCert
import TrigCircleCert
import OdeSystemCert
import FiniteSumCert
import NonlinearSystemCert
import AreaSplitCert
import MatrixRowStepCert
import FuncAnalysisCert
import RatLimitCert
import EqEquivCert
import IneqStepCert
import DomainFilterCert
import DerivStepCert
import IntegralStepCert
import PolyOutcomeCert
import InjectiveCert
import SystemEquivCert
import FtcBarCert
import OdeStepCert
import ImplicationCert
import TrigEqBoundCert
import LimitStepCert
import SubstCert
import DomainLatticeCert
import RatIntervalCert
import AlgRadLogCert
import SturmRootCert
import AbsExpIneqCert
import Det2LawsCert
import ComplexRootsUnityCert
import VectorCauchyCert
import BinomialPascalCert
import ModularCongruenceCert
import PolyVietaCert
import InequalityMeansCert
import MatrixOrthogonalCert
import LinearSystemCramerCert
import ConicFocusDirectrixCert
import LinearIndependenceCert
import TaylorRemainderCert
import EigenTraceDetCert
import ComplexDeMoivreCert
import RecurrenceFibCert
import LeibnizProductRuleCert
import PolyRemainderFactorCert
import WeierstrassTrigCert
import IntegrationPartsCert
import ProbabilityDiscreteCert
import AlternatingSeriesCert
import PartialFractionCert
import LinearOdeSuperpositionCert
import QuadraticFormDefiniteCert
import Matrix3x3DetCert
import Vector3DGeometryCert
import ModularArithmeticRingCert
import LagrangeInterpCert
import EuclidGcdBezoutCert
import CauchySchwarzChebyshevCert
import ChebyshevPolyCert
import RisingFactSumCert
import PellEquationCert
import ComplexPolarExpCert
import ContinuedFractionCert
import Matrix3x3InverseCert
import HarmonicOresmeCert
import BernoulliPowerBoundCert
import QuarticRationalRootCert
import DiscreteFourierParsevalCert
import ChineseRemainderCert

open RustMath.Cert

private def r (n : Int) (d : Nat) (h : d > 0 := by omega) : RatQ := ⟨n, d, h⟩
private def i (n : Int) : RatQ := RatQ.ofInt n

-- (x + 1)^2 = x^2 + 2x + 1
private def sqLhs : PolyExpr := .pow (.add .var (.const (i 1))) 2
private def sqRhs : PolyExpr := .add (.add (.pow .var 2) (.mul (.const (i 2)) .var)) (.const (i 1))
private def sqRhsBad : PolyExpr := .add (.add (.pow .var 2) (.mul (.const (i 2)) .var)) (.const (i 2))

theorem accept_binomial_square :
    checkPolyIdentity sqLhs sqRhs [i 1, i 2, i 1] = true := by decide

theorem accept_zero_identity :
    checkPolyIdentity (.sub .var .var) (.const (i 0)) [] = true := by decide

theorem reject_trailing_zero_witness :
    checkPolyIdentity (.sub .var .var) (.const (i 0)) [i 0] = false := by decide

theorem reject_altered_conclusion :
    checkPolyIdentity sqLhs sqRhsBad [i 1, i 2, i 1] = false := by decide

theorem reject_mutated_witness_coeff :
    checkPolyIdentity sqLhs sqRhs [i 1, i 3, i 1] = false := by decide

theorem reject_noncanonical_rational_witness :
    checkPolyIdentity sqLhs sqRhs [r 2 2, i 2, i 1] = false := by decide

theorem reject_noncanonical_zero_rational :
    checkPolyIdentity (.sub .var .var) (.const (r 0 5)) [] = false := by decide

-- (1/2 * x - 1/3)^3 = 1/8 * x^3 - 1/4 * x^2 + 1/6 * x - 1/27
private def cubeLhs : PolyExpr :=
  .pow (.sub (.mul (.const (r 1 2)) .var) (.const (r 1 3))) 3

private def cubeRhs : PolyExpr :=
  .sub
    (.add
      (.sub
        (.mul (.const (r 1 8)) (.pow .var 3))
        (.mul (.const (r 1 4)) (.pow .var 2)))
      (.mul (.const (r 1 6)) .var))
    (.const (r 1 27))

theorem accept_rational_cubic_identity :
    checkPolyIdentity cubeLhs cubeRhs [r (-1) 27, r 1 6, r (-1) 4, r 1 8] = true := by decide

theorem reject_rational_cubic_sign_flip :
    checkPolyIdentity cubeLhs cubeRhs [r 1 27, r 1 6, r (-1) 4, r 1 8] = false := by decide

-- v4.3 Route #2: Split rational root-set completeness (x^3 - 6x^2 + 11x - 6 = 0 -> {1, 2, 3})
private def cubicEqLhs : PolyExpr :=
  .sub
    (.add
      (.sub (.pow .var 3) (.mul (.const (i 6)) (.pow .var 2)))
      (.mul (.const (i 11)) .var))
    (.const (i 6))

private def cubicFactors : List RootFactor :=
  [⟨i 1, 1⟩, ⟨i 2, 1⟩, ⟨i 3, 1⟩]

theorem accept_cubic_complete_root_set :
    checkPolyRootSet cubicEqLhs (.const (i 0)) (i 1) cubicFactors [i 1, i 2, i 3] = true := by decide

theorem accept_double_root_complete :
    checkPolyRootSet
      (.add (.sub (.pow .var 2) (.mul (.const (i 4)) .var)) (.const (i 4)))
      (.const (i 0))
      (i 1)
      [⟨i 2, 2⟩]
      [i 2] = true := by decide

theorem accept_nonzero_contradiction_empty_roots :
    checkPolyRootSet (.const (i 3)) (.const (i 5)) (i (-2)) [] [] = true := by decide

theorem reject_cubic_missing_root :
    checkPolyRootSet cubicEqLhs (.const (i 0)) (i 1) [⟨i 1, 1⟩, ⟨i 2, 1⟩] [i 1, i 2] = false := by decide

theorem reject_cubic_extra_forged_root :
    checkPolyRootSet cubicEqLhs (.const (i 0)) (i 1) cubicFactors [i 1, i 2, i 3, i 4] = false := by decide

theorem reject_zero_leading_on_identity :
    checkPolyRootSet (.sub .var .var) (.const (i 0)) (i 0) [] [] = false := by decide

theorem reject_zero_multiplicity_factor :
    checkPolyRootSet (.sub .var (.const (i 1))) (.const (i 0)) (i 1) [⟨i 1, 0⟩] [i 1] = false := by decide

-- v4.3 Route #3: Linear system uniqueness & soundness (A * x = b with B * A = I)
-- System: x + y = 5, 2x - y = 1  =>  x = 2, y = 3,  B = [[1/3, 1/3], [2/3, -1/3]]
private def sys2A : MatQ := [[i 1, i 1], [i 2, i (-1)]]
private def sys2b : VecQ := [i 5, i 1]
private def sys2x : VecQ := [i 2, i 3]
private def sys2B : MatQ := [[r 1 3, r 1 3], [r 2 3, r (-1) 3]]

theorem accept_linear_system_2x2 :
    checkLinearSystem sys2A sys2b sys2x sys2B = true := by decide

theorem reject_linear_system_mutated_solution :
    checkLinearSystem sys2A sys2b [i 2, i 4] sys2B = false := by decide

theorem reject_linear_system_forged_inverse :
    checkLinearSystem sys2A sys2b sys2x [[r 1 3, r 1 3], [r 1 3, r (-1) 3]] = false := by decide

theorem reject_singular_linear_system :
    checkLinearSystem [[i 1, i 1], [i 2, i 2]] [i 3, i 6] [i 1, i 2] [[i 1, i 0], [i 0, i 1]] = false := by decide

-- 3x3 upper-triangular system: x + y + z = 6, y + 2z = 8, z = 3 => (1, 2, 3)
private def sys3A : MatQ := [[i 1, i 1, i 1], [i 0, i 1, i 2], [i 0, i 0, i 1]]
private def sys3b : VecQ := [i 6, i 8, i 3]
private def sys3x : VecQ := [i 1, i 2, i 3]
private def sys3B : MatQ := [[i 1, i (-1), i 1], [i 0, i 1, i (-2)], [i 0, i 0, i 1]]

theorem accept_linear_system_3x3 :
    checkLinearSystem sys3A sys3b sys3x sys3B = true := by decide

-- v4.3 Route #4: Rational cancellation (x^2 - 1) / (x - 1) = x + 1 on x - 1 != 0
private def diffSq : PolyExpr := .sub (.pow .var 2) (.const (i 1))
private def xMinus1 : PolyExpr := .sub .var (.const (i 1))
private def xPlus1 : PolyExpr := .add .var (.const (i 1))

theorem accept_rational_cancel_diff_squares :
    checkRationalCancel diffSq xMinus1 xPlus1 [i (-1), i 1] [i 1, i 1] = true := by decide

theorem reject_rational_cancel_wrong_quotient :
    checkRationalCancel diffSq xMinus1 (.add .var (.const (i 2))) [i (-1), i 1] [i 2, i 1] = false := by decide

theorem reject_rational_cancel_zero_denom :
    checkRationalCancel (.const (i 0)) (.sub .var .var) xPlus1 [] [i 1, i 1] = false := by decide

-- v4.3 Route #5: Polynomial sign-interval inequalities (`PolySignIntervalQ`)
private def bInf : RatBound := ⟨none, false⟩
private def bOpen (n : Int) : RatBound := ⟨some (i n), false⟩
private def bClosed (n : Int) : RatBound := ⟨some (i n), true⟩

theorem accept_poly_ineq_quadratic_lt :
    checkPolyIneq .lt (.pow .var 2) (.const (i 4)) (i 1) [⟨i (-2), 1⟩, ⟨i 2, 1⟩]
      [⟨bOpen (-2), bOpen 2⟩] = true := by decide

theorem accept_poly_ineq_cubic_ge :
    checkPolyIneq .ge cubicEqLhs (.const (i 0)) (i 1) cubicFactors
      [⟨bClosed 1, bClosed 2⟩, ⟨bClosed 3, bInf⟩] = true := by decide

theorem accept_poly_ineq_double_root_ge_all_reals :
    checkPolyIneq .ge (.pow (.sub .var (.const (i 1))) 2) (.const (i 0)) (i 1) [⟨i 1, 2⟩]
      [⟨bInf, bInf⟩] = true := by decide

theorem accept_poly_ineq_double_root_le_singleton :
    checkPolyIneq .le (.pow (.sub .var (.const (i 1))) 2) (.const (i 0)) (i 1) [⟨i 1, 2⟩]
      [⟨bClosed 1, bClosed 1⟩] = true := by decide

theorem accept_poly_ineq_double_root_lt_empty :
    checkPolyIneq .lt (.pow (.sub .var (.const (i 1))) 2) (.const (i 0)) (i 1) [⟨i 1, 2⟩]
      [] = true := by decide

theorem reject_poly_ineq_wrong_closure :
    checkPolyIneq .lt (.pow .var 2) (.const (i 4)) (i 1) [⟨i (-2), 1⟩, ⟨i 2, 1⟩]
      [⟨bClosed (-2), bClosed 2⟩] = false := by decide

theorem reject_poly_ineq_unsorted_roots :
    checkPolyIneq .lt (.pow .var 2) (.const (i 4)) (i 1) [⟨i 2, 1⟩, ⟨i (-2), 1⟩]
      [⟨bOpen (-2), bOpen 2⟩] = false := by decide

theorem reject_poly_ineq_flipped_negative_leading :
    checkPolyIneq .gt (.sub (.const (i 4)) (.pow .var 2)) (.const (i 0)) (i (-1))
      [⟨i (-2), 1⟩, ⟨i 2, 1⟩]
      [{ lo := bInf, hi := bOpen (-2) }, { lo := bOpen 2, hi := bInf }] = false := by decide

-- v4.3 Route #6: Parametric linear covering partition (`ParametricLinearQ`)
-- (a^2 - 1) * x = a - 1  =>  a ∉ {-1, 1}: x = 1/(a + 1); a = -1: NoSolution; a = 1: AllBaseSet
private def paramDiffSqEqLhs : BivarExpr :=
  .mul (.sub (.pow .param 2) (.const (i 1))) .varX
private def paramDiffSqEqRhs : BivarExpr :=
  .sub .param (.const (i 1))

theorem accept_parametric_linear_cancelled_generic_and_two_degenerate_branches :
    checkParametricLinear
      paramDiffSqEqLhs paramDiffSqEqRhs
      (.const (i 1)) (.add .var (.const (i 1)))
      [⟨i (-1), .noSolution⟩, ⟨i 1, .allBaseSet⟩]
      (i 1) [⟨i (-1), 1⟩, ⟨i 1, 1⟩]
      [i (-1), i 1] = true := by decide

-- a * x = 0  =>  a ≠ 0: x = 0; a = 0: AllBaseSet
theorem accept_parametric_linear_ax_eq_zero :
    checkParametricLinear
      (.mul .param .varX) (.const (i 0))
      (.const (i 0)) (.const (i 1))
      [⟨i 0, .allBaseSet⟩]
      (i 1) [⟨i 0, 1⟩]
      [i 0, i 1] = true := by decide

theorem reject_parametric_linear_missing_degenerate_branch :
    checkParametricLinear
      paramDiffSqEqLhs paramDiffSqEqRhs
      (.const (i 1)) (.add .var (.const (i 1)))
      [⟨i (-1), .noSolution⟩]
      (i 1) [⟨i (-1), 1⟩, ⟨i 1, 1⟩]
      [i (-1), i 1] = false := by decide

theorem reject_parametric_linear_swapped_degenerate_outcome :
    checkParametricLinear
      paramDiffSqEqLhs paramDiffSqEqRhs
      (.const (i 1)) (.add .var (.const (i 1)))
      [⟨i (-1), .allBaseSet⟩, ⟨i 1, .noSolution⟩]
      (i 1) [⟨i (-1), 1⟩, ⟨i 1, 1⟩]
      [i (-1), i 1] = false := by decide

theorem reject_parametric_linear_nonlinear_x :
    checkParametricLinear
      (.mul .param (.pow .varX 2)) (.const (i 0))
      (.const (i 0)) (.const (i 1))
      [⟨i 0, .allBaseSet⟩]
      (i 1) [⟨i 0, 1⟩]
      [i 0, i 1] = false := by decide

-- v4.3 Route #7: Univariate Euclidean polynomial division (`PolyDivQ`)
-- (x^3 + 2x^2 - 5x + 1) / (x - 1)  =>  Q = x^2 + 3x - 2,  R = -1
private def divDividend : PolyExpr :=
  .add (.sub (.add (.pow .var 3) (.mul (.const (i 2)) (.pow .var 2))) (.mul (.const (i 5)) .var)) (.const (i 1))
private def divDivisor : PolyExpr := .sub .var (.const (i 1))
private def divQuot : PolyExpr := .sub (.add (.pow .var 2) (.mul (.const (i 3)) .var)) (.const (i 2))
private def divRem : PolyExpr := .const (i (-1))

theorem accept_poly_div_with_remainder :
    checkPolyDiv divDividend divDivisor divQuot divRem
      [i (-1), i 1] [i (-2), i 3, i 1] [i (-1)] = true := by decide

-- (x^3 - 1) / (x - 1)  =>  Q = x^2 + x + 1,  R = 0
theorem accept_poly_div_exact_zero_remainder :
    checkPolyDiv (.sub (.pow .var 3) (.const (i 1))) divDivisor
      (.add (.add (.pow .var 2) .var) (.const (i 1))) (.const (i 0))
      [i (-1), i 1] [i 1, i 1, i 1] [] = true := by decide

theorem reject_poly_div_mutated_remainder :
    checkPolyDiv divDividend divDivisor divQuot (.const (i 1))
      [i (-1), i 1] [i (-2), i 3, i 1] [i 1] = false := by decide

-- Unreduced remainder R = x - 2 has deg(R) = 1 = deg(x - 1): violates Euclidean degree bound!
theorem reject_poly_div_unreduced_remainder_degree :
    checkPolyDiv divDividend divDivisor
      (.sub (.add (.pow .var 2) (.mul (.const (i 3)) .var)) (.const (i 3)))
      (.sub .var (.const (i 2)))
      [i (-1), i 1] [i (-3), i 3, i 1] [i (-2), i 1] = false := by decide

theorem reject_poly_div_zero_divisor :
    checkPolyDiv divDividend (.const (i 0)) (.const (i 0)) divDividend
      [] [] [i 1, i (-5), i 2, i 1] = false := by decide

-- v4.4 Route #8: Formal polynomial differentiation (`PolyDerivQ`)
-- d/dx (x^3 - 3x^2 + 5) = 3x^2 - 6x
private def derivPoly : PolyExpr :=
  .add (.sub (.pow .var 3) (.mul (.const (i 3)) (.pow .var 2))) (.const (i 5))
private def derivOut1 : PolyExpr :=
  .sub (.mul (.const (i 3)) (.pow .var 2)) (.mul (.const (i 6)) .var)
private def derivOut2 : PolyExpr :=
  .sub (.mul (.const (i 6)) .var) (.const (i 6))

theorem accept_poly_deriv_first_and_second_order :
    checkPolyDeriv 1 derivPoly derivOut1 [i 5, i 0, i (-3), i 1] [i 0, i (-6), i 3] = true ∧
    checkPolyDeriv 2 derivPoly derivOut2 [i 5, i 0, i (-3), i 1] [i (-6), i 6] = true := by decide

theorem reject_poly_deriv_mutated_coeff_or_zero_order :
    checkPolyDeriv 1 derivPoly (.sub (.mul (.const (i 3)) (.pow .var 2)) (.mul (.const (i 5)) .var))
      [i 5, i 0, i (-3), i 1] [i 0, i (-5), i 3] = false ∧
    checkPolyDeriv 0 derivPoly derivPoly [i 5, i 0, i (-3), i 1] [i 5, i 0, i (-3), i 1] = false := by decide

-- v4.4 Route #9: Polynomial antiderivative & definite FTC (`PolyIntegralQ`)
-- ∫ (3x^2 - 2x + 1) dx = x^3 - x^2 + x (+ C),  ∫_0^2 (3x^2 - 2x + 1) dx = 6
private def intIntegrand : PolyExpr :=
  .add (.sub (.mul (.const (i 3)) (.pow .var 2)) (.mul (.const (i 2)) .var)) (.const (i 1))
private def intAntideriv : PolyExpr :=
  .add (.sub (.pow .var 3) (.pow .var 2)) .var

theorem accept_poly_antideriv_and_definite_ftc :
    checkPolyAntideriv intIntegrand intAntideriv [i 1, i (-2), i 3] [i 0, i 1, i (-1), i 1] = true ∧
    checkPolyDefinite intIntegrand (i 0) (i 2) (i 6) [i 1, i (-2), i 3] [i 0, i 1, i (-1), i 1] = true ∧
    checkPolyDefinite intIntegrand (i 0) (i 2) (i 6) [i 1, i (-2), i 3] [i 7, i 1, i (-1), i 1] = true := by decide

theorem reject_poly_definite_forged_value_or_wrong_antideriv :
    checkPolyDefinite intIntegrand (i 0) (i 2) (i 7) [i 1, i (-2), i 3] [i 0, i 1, i (-1), i 1] = false ∧
    checkPolyAntideriv intIntegrand (.add (.pow .var 3) .var) [i 1, i (-2), i 3] [i 0, i 1, i 0, i 1] = false := by decide

-- v4.5 Route #10: Rational matrix eigenpair (`MatrixEigenQ`)
-- 3x3 matrix [[2,-1,2],[5,-3,3],[-1,0,-2]] with eigenvalue -1 and eigenvector [1,1,-1]
private def eig3A : MatQ := [[i 2, i (-1), i 2], [i 5, i (-3), i 3], [i (-1), i 0, i (-2)]]
private def eig2A : MatQ := [[i 4, i 1], [i 2, i 3]]

theorem accept_matrix_eigenpairs_2x2_and_3x3 :
    checkMatrixEigen eig3A (i (-1)) [i 1, i 1, i (-1)] = true ∧
    checkMatrixEigen eig2A (i 5) [i 1, i 1] = true ∧
    checkMatrixEigen eig2A (i 2) [i 1, i (-2)] = true := by decide

theorem reject_matrix_eigen_zero_vec_and_forged_values :
    checkMatrixEigen eig3A (i (-1)) [i 0, i 0, i 0] = false ∧
    checkMatrixEigen eig3A (i 1) [i 1, i 1, i (-1)] = false ∧
    checkMatrixEigen eig3A (i (-1)) [i 1, i 2, i (-1)] = false ∧
    checkMatrixEigen eig2A (r 10 2) [i 1, i 1] = false := by decide

-- v4.6 Route #11: Convergent infinite geometric series (`GeoSeriesQ`)
theorem accept_geo_series_positive_and_alternating :
    checkGeoSeries (i 1) (r 1 2) (i 2) = true ∧
    checkGeoSeries (i 3) (r (-1) 3) (r 9 4) = true ∧
    checkGeoSeries (r 2 5) (i 0) (r 2 5) = true := by decide

theorem reject_geo_series_divergent_forged_and_noncanonical :
    checkGeoSeries (i 1) (i 1) (i 1) = false ∧
    checkGeoSeries (i 1) (i (-1)) (r 1 2) = false ∧
    checkGeoSeries (i 1) (r 3 2) (i (-2)) = false ∧
    checkGeoSeries (i 1) (r 1 2) (i 3) = false ∧
    checkGeoSeries (i 1) (r 2 4) (i 2) = false := by decide

-- v4.7 Route #12: Exact Gaussian rational arithmetic over Q(i) (`ComplexArithQ`)
private def c (a b : Int) : ComplexQ := ⟨i a, i b⟩

theorem accept_complex_arith_mul_div_pow_conj :
    checkComplexArith (.mul (.const (c 1 2)) (.const (c 3 (-4)))) (c 11 2) = true ∧
    checkComplexArith (.div (.const (c 1 1)) (.const (c 1 (-1)))) (c 0 1) = true ∧
    checkComplexArith (.pow (.const (c 1 1)) 2) (c 0 2) = true ∧
    checkComplexArith (.conj (.const (c 2 (-3)))) (c 2 3) = true := by decide

theorem reject_complex_arith_div_zero_forged_and_noncanonical :
    checkComplexArith (.div (.const (c 1 0)) (.const (c 0 0))) (c 0 0) = false ∧
    checkComplexArith (.mul (.const (c 1 2)) (.const (c 3 (-4)))) (c 11 (-2)) = false ∧
    checkComplexArith (.const ⟨r 2 2, i 0⟩) (c 1 0) = false := by decide

-- v4.7 Route #13: Exact combinatorics (`CombinatoricsQ`)
theorem accept_combinatorics_fact_choose_perm :
    checkComb .factorial 5 0 120 = true ∧
    checkComb .choose 5 2 10 = true ∧
    checkComb .choose 10 3 120 = true ∧
    checkComb .perm 5 2 20 = true := by decide

theorem reject_combinatorics_domain_and_forged_values :
    checkComb .factorial 5 1 120 = false ∧
    checkComb .choose 3 5 0 = false ∧
    checkComb .choose 5 2 11 = false ∧
    checkComb .perm 5 2 10 = false := by decide

-- v4.7 Route #14: Number theory (`NumberTheoryQ`: Bézout GCD, LCM, modular inverse)
theorem accept_number_theory_bezout_lcm_modinv :
    checkBezoutGcd 48 18 6 (-1) 3 = true ∧
    checkLcmViaBezout 48 18 6 144 (-1) 3 = true ∧
    checkModInverse 3 11 4 = true := by decide

theorem reject_number_theory_forged_gcd_lcm_and_modinv :
    checkBezoutGcd 48 18 3 (-1) 3 = false ∧
    checkBezoutGcd 48 18 0 0 0 = false ∧
    checkLcmViaBezout 48 18 6 72 (-1) 3 = false ∧
    checkModInverse 2 4 2 = false ∧
    checkModInverse 3 11 15 = false := by decide

-- v4.5/v4.7 Route #15: Conic classification & centering (`ConicCheckQ`)
-- Ellipse: (x-1)^2 + 4*(y+2)^2 - 16 = x^2 + 4y^2 - 2x + 16y + 1 = 0, center (1, -2)
private def conicEllipse : ConicCoeffs := ⟨i 1, i 0, i 4, i (-2), i 16, i 1⟩
-- Parabola: x^2 - 4y = 0
private def conicParabola : ConicCoeffs := ⟨i 1, i 0, i 0, i 0, i (-4), i 0⟩
-- Hyperbola: x^2 - y^2 - 2x + 4y - 4 = 0, center (1, 2)
private def conicHyperbola : ConicCoeffs := ⟨i 1, i 0, i (-1), i (-2), i 4, i (-4)⟩

theorem accept_conic_classification_and_centers :
    checkConicFamily conicEllipse .ellipseOrCircle = true ∧
    checkConicCenter conicEllipse (i 1) (i (-2)) = true ∧
    checkConicFamily conicParabola .parabola = true ∧
    checkConicFamily conicHyperbola .hyperbola = true ∧
    checkConicCenter conicHyperbola (i 1) (i 2) = true := by decide

theorem reject_conic_wrong_family_wrong_center_and_degenerate :
    checkConicFamily conicEllipse .hyperbola = false ∧
    checkConicCenter conicEllipse (i 1) (i 2) = false ∧
    checkConicCenter conicParabola (i 0) (i 0) = false ∧
    checkConicFamily ⟨i 0, i 0, i 0, i 1, i 1, i 1⟩ .parabola = false := by decide

-- v4.5/v4.6 Route #16: Matrix LU decomposition & nullspace (`MatrixDecompQ`)
-- P * A = L * U with P = I, A = [[2, 1], [4, 5]], L = [[1, 0], [2, 1]], U = [[2, 1], [0, 3]]
private def luP : MatQ := [[i 1, i 0], [i 0, i 1]]
private def luA : MatQ := [[i 2, i 1], [i 4, i 5]]
private def luL : MatQ := [[i 1, i 0], [i 2, i 1]]
private def luU : MatQ := [[i 2, i 1], [i 0, i 3]]
-- Singular matrix [[1, 2], [2, 4]] with kernel vector [-2, 1]
private def nullA : MatQ := [[i 1, i 2], [i 2, i 4]]

theorem accept_matrix_lu_and_nullspace :
    checkLuDecomp luP luA luL luU = true ∧
    checkNullspaceVec nullA [i (-2), i 1] = true := by decide

theorem reject_matrix_lu_non_triangular_forged_and_zero_kernel :
    checkLuDecomp luP luA [[i 2, i 0], [i 2, i 1]] luU = false ∧
    checkLuDecomp luP luA luL [[i 2, i 1], [i 1, i 3]] = false ∧
    checkNullspaceVec nullA [i 0, i 0] = false ∧
    checkNullspaceVec nullA [i 1, i 1] = false := by decide

-- v4.6 Route #17: Constant-coefficient linear ODE polynomial solutions & IVP (`OdePolyQ`)
-- y'' + 2y' + y = x^2 + 4x + 2  has exact solution y(x) = x^2, y(1) = 1
-- (y = [0, 0, 1], y' = [0, 2], y'' = [2]  =>  2 + 4x + x^2 = [2, 4, 1])
theorem accept_ode_poly_and_ivp :
    checkOdePoly (i 1) (i 2) (i 1) [i 2, i 4, i 1] [i 0, i 0, i 1] = true ∧
    checkOdePolyIvp (i 1) (i 2) (i 1) [i 2, i 4, i 1] [i 0, i 0, i 1] (i 1) (i 1) = true := by decide

theorem reject_ode_poly_forged_solution_or_wrong_ic :
    checkOdePoly (i 1) (i 2) (i 1) [i 2, i 4, i 1] [i 1, i 0, i 1] = false ∧
    checkOdePolyIvp (i 1) (i 2) (i 1) [i 2, i 4, i 1] [i 0, i 0, i 1] (i 1) (i 2) = false := by decide

-- v4.6 Route #18: Taylor/Maclaurin polynomial expansion (`TaylorPolyQ`)
-- P(x) = x^3 + 2x^2 - x + 5 around x0 = 1:
-- P(1) = 7, P'(1) = 6, P''(1) = 10 -> c2 = 5, P'''(1) = 6 -> c3 = 1
theorem accept_taylor_poly_expansion_at_one :
    checkTaylorPoly [i 5, i (-1), i 2, i 1] (i 1) [i 7, i 6, i 5, i 1] = true := by decide

theorem reject_taylor_poly_forged_coeff :
    checkTaylorPoly [i 5, i (-1), i 2, i 1] (i 1) [i 7, i 6, i 10, i 1] = false := by decide

-- v4.5/v4.6 Route #19: Exact rational vector algebra (`VectorAlgebraQ`)
theorem accept_vector_dot_and_cross3 :
    checkVecDot [i 1, i 2, i 3] [i 4, i (-5), i 6] (i 12) = true ∧
    checkVecCross3 [i 1, i 2, i 3] [i 4, i 5, i 6] [i (-3), i 6, i (-3)] = true := by decide

theorem reject_vector_dot_and_cross3_forgeries :
    checkVecDot [i 1, i 2, i 3] [i 4, i (-5), i 6] (i 13) = false ∧
    checkVecCross3 [i 1, i 2, i 3] [i 4, i 5, i 6] [i 3, i 6, i (-3)] = false := by decide

-- v4.6 Route #20: Polynomial Laplace transform (`LaplacePolyQ`)
-- L{3 + 2t + t^2 + 5t^3} = 3/s + 2/s^2 + 2/s^3 + 30/s^4
theorem accept_laplace_poly_transform :
    checkLaplacePoly [i 3, i 2, i 1, i 5] [i 3, i 2, i 2, i 30] = true := by decide

theorem reject_laplace_poly_forged_factorial :
    checkLaplacePoly [i 3, i 2, i 1, i 5] [i 3, i 2, i 1, i 5] = false := by decide

-- v4.7 Route #21: Multivariate polynomial partial derivatives & gradient (`GradPartialQ`)
-- P(x, y, z) = 3*x^2*y + 5*y*z^3 - 7
private def mvPoly3 : MvPoly :=
  [⟨i 3, [2, 1, 0]⟩, ⟨i 5, [0, 1, 3]⟩, ⟨i (-7), [0, 0, 0]⟩]
private def mvGrad3 : List MvPoly :=
  [[⟨i 6, [1, 1, 0]⟩], [⟨i 3, [2, 0, 0]⟩, ⟨i 5, [0, 0, 3]⟩], [⟨i 15, [0, 1, 2]⟩]]

theorem accept_multivar_gradient :
    checkGradient 3 mvPoly3 mvGrad3 = true := by decide

theorem reject_multivar_gradient_corrupted_partial :
    checkGradient 3 mvPoly3
      [[⟨i 6, [1, 1, 0]⟩], [⟨i 3, [2, 0, 0]⟩, ⟨i 5, [0, 0, 3]⟩], [⟨i 14, [0, 1, 2]⟩]] = false := by decide

-- v4.7 Route #22: Bivariate implicit differentiation (`ImplicitDerivQ`)
-- x^2 + y^2 - 25 = 0 at (3, 4) -> dy/dx = -3/4
private def circleF : MvPoly :=
  [⟨i 1, [2, 0]⟩, ⟨i 1, [0, 2]⟩, ⟨i (-25), [0, 0]⟩]

theorem accept_implicit_deriv_circle :
    checkImplicitDeriv circleF (i 3) (i 4) (r (-3) 4) = true := by decide

theorem reject_implicit_deriv_wrong_slope_off_curve_or_vertical :
    checkImplicitDeriv circleF (i 3) (i 4) (r 3 4) = false ∧
    checkImplicitDeriv circleF (i 3) (i 5) (r (-3) 5) = false ∧
    checkImplicitDeriv circleF (i 5) (i 0) (i 0) = false := by decide

-- v4.7 Route #23: Exact rational unit-circle trigonometry (`TrigCircleQ`)
theorem accept_trig_circle_double_and_add :
    checkTrigDouble (r 3 5) (r 4 5) (r (-7) 25) (r 24 25) = true ∧
    checkTrigAdd (r 3 5) (r 4 5) (r 5 13) (r 12 13) (r (-33) 65) (r 56 65) = true := by decide

theorem reject_trig_circle_off_circle_or_bad_output :
    checkTrigDouble (r 3 5) (r 3 5) (i 0) (r 18 25) = false ∧
    checkTrigAdd (r 3 5) (r 4 5) (r 5 13) (r 12 13) (r 33 65) (r 56 65) = false := by decide

-- v4.7 Route #24: Constant-coefficient linear ODE system (`OdeSystemQ`)
private def odeSysA : MatQ := [[i 1, i 2], [i 0, i (-1)]]
private def odeSysF : List Poly := [[i (-2), i 0, i (-1)], [i 2, i 1]]
private def odeSysX : List Poly := [[i 0, i 0, i 1], [i 1, i 1]]

theorem accept_ode_system_2x2 :
    checkOdeSystem 2 odeSysA odeSysF odeSysX = true := by decide

theorem reject_ode_system_corrupted_component :
    checkOdeSystem 2 odeSysA odeSysF [[i 0, i 0, i 1], [i 2, i 1]] = false := by decide

-- v4.7 Route #25: Finite polynomial sum via Discrete FTC (`FiniteSumQ`)
-- sum_{k = 0}^{99} k^2 = 99 * 100 * 199 / 6 = 328350
-- Telescoping primitive G(k) = (1/6)k - (1/2)k^2 + (1/3)k^3 satisfies G(k+1) - G(k) = k^2
theorem accept_finite_sum_faulhaber_squares :
    checkFiniteSum [i 0, i 0, i 1] [i 0, r 1 6, r (-1) 2, r 1 3] 0 100 (i 328350) = true := by decide

theorem reject_finite_sum_forged_total_or_bad_primitive :
    checkFiniteSum [i 0, i 0, i 1] [i 0, r 1 6, r (-1) 2, r 1 3] 0 100 (i 328351) = false ∧
    checkFiniteSum [i 0, i 0, i 1] [i 0, i 0, r 1 2] 0 10 (i 285) = false := by decide

-- v4.7 Route #26: Polynomial nonlinear system (`NonlinearSystemQ`)
private def nlEqs : List MvPoly :=
  [[⟨i 1, [2, 0]⟩, ⟨i 1, [0, 2]⟩, ⟨i (-25), [0, 0]⟩],
   [⟨i 1, [1, 0]⟩, ⟨i (-1), [0, 1]⟩, ⟨i 1, [0, 0]⟩]]

theorem accept_nonlinear_system_circle_line :
    checkNonlinearSystem 2 nlEqs [[i (-4), i (-3)], [i 3, i 4]] = true := by decide

theorem reject_nonlinear_system_duplicate_or_non_root :
    checkNonlinearSystem 2 nlEqs [[i 3, i 4], [i 3, i 4]] = false ∧
    checkNonlinearSystem 2 nlEqs [[i 3, i 5]] = false := by decide

-- v4.7 Route #27: Signed-partition polynomial area (`PolyAreaSplitQ`)
-- ∫_{-2}^{2} |x^3 - x| dx = 5
private def areaPoly : Poly := [i 0, i (-1), i 0, i 1]
private def areaAnti : Poly := [i 0, i 0, r (-1) 2, i 0, r 1 4]
private def areaNodes : List RatQ := [i (-2), i (-1), i 0, i 1, i 2]

theorem accept_poly_area_split_cubic :
    checkPolyAreaSplit areaPoly areaAnti areaNodes [false, true, false, true] (i 5) = true := by decide

theorem reject_poly_area_split_wrong_sign_or_zero_total :
    checkPolyAreaSplit areaPoly areaAnti areaNodes [true, true, false, true] (i 5) = false ∧
    checkPolyAreaSplit areaPoly areaAnti areaNodes [false, true, false, true] (i 0) = false := by decide

-- v4.7 Route #28: Invertible elementary matrix row step (`MatrixRowStepQ`)
private def rowBefore : MatQ := [[i 1, i 2], [i 3, i 4]]
private def rowAfter : MatQ := [[i 1, i 2], [i 0, i (-2)]]

theorem accept_matrix_row_add_mul :
    checkMatrixRowStep 2 2 (.addMul 0 1 (i (-3))) rowBefore rowAfter = true := by decide

theorem reject_matrix_row_zero_scale :
    checkMatrixRowStep 2 2 (.scale 0 (i 0)) rowBefore [[i 0, i 0], [i 3, i 4]] = false := by decide

-- v4.7 Route #29: Polynomial function analysis extrema & inflection (`FuncExtremaQ`)
-- p(x) = x^3 - 3x
private def faCubic : Poly := [i 0, i (-3), i 0, i 1]

theorem accept_func_analysis_cubic_features :
    checkFuncFeature faCubic (i (-1)) (i 2) .localMax = true ∧
    checkFuncFeature faCubic (i 0) (i 0) .inflection = true ∧
    checkFuncFeature faCubic (i 1) (i (-2)) .localMin = true := by decide

theorem reject_func_analysis_swapped_extremum :
    checkFuncFeature faCubic (i 1) (i (-2)) .localMax = false := by decide

-- v4.7 Route #30: Exact rational-function limits (`RatLimitQ`)
theorem accept_rat_limit_hole_and_infinity :
    checkRatLimitFinite [i (-4), i 0, i 1] [i (-2), i 1] [i 2, i 1] [i 1] (i 2) (i 4) 1 = true ∧
    checkRatLimitInf [i 5, i 0, i 3] [i 1, i (-1), i 2] (r 3 2) = true := by decide

theorem reject_rat_limit_forged_values :
    checkRatLimitFinite [i (-4), i 0, i 1] [i (-2), i 1] [i 2, i 1] [i 1] (i 2) (i 5) 1 = false ∧
    checkRatLimitInf [i 0, i 0, i 1] [i 1, i 1] (i 1) = false := by decide

-- v4.7 Route #31: Bidirectional equation-step equivalence (`EqStepQ`)
theorem accept_eq_step_add_and_scale :
    checkEqStep (.addPoly [i 3, i (-1)]) [i (-3), i 2] [i 5, i 1] [i 0, i 1] [i 8] = true ∧
    checkEqStep (.scaleConst (i (-2))) [i 1, i 3] [i 5] [i (-2), i (-6)] [i (-10)] = true := by decide

theorem reject_eq_step_zero_scale_or_mismatch :
    checkEqStep (.scaleConst (i 0)) [i 1, i 3] [i 5] [] [] = false ∧
    checkEqStep (.addPoly [i 1]) [i 1] [i 2] [i 2] [i 4] = false := by decide

-- v4.7 Route #32: Bidirectional inequality-step preservation (`IneqStepQ`)
theorem accept_ineq_step_add_pos_and_neg_flip :
    checkIneqStep (.addPoly [i 5]) .lt [i (-5), i 2] [i 3] .lt [i 0, i 2] [i 8] = true ∧
    checkIneqStep (.scaleConst (i (-1))) .lt [i 0, i (-2)] [i 4] .gt [i 0, i 2] [i (-4)] = true := by decide

theorem reject_ineq_step_unflipped_negative_scale :
    checkIneqStep (.scaleConst (i (-1))) .lt [i 0, i (-2)] [i 4] .lt [i 0, i 2] [i (-4)] = false ∧
    checkIneqStep (.scaleConst (i 0)) .le [i 1] [i 2] .le [] [] = false := by decide

-- v4.7 Route #33: Domain filter partition (`DomainFilterQ`)
-- Guard x - 2 != 0 on candidates [1, 2, 3] => kept [1, 3], discarded [2]
theorem accept_domain_filter_partition :
    checkDomainFilter [[i (-2), i 1]] [i 1, i 2, i 3] [i 1, i 3] [i 2] = true := by decide

theorem reject_domain_filter_kept_excluded_or_discarded_valid :
    checkDomainFilter [[i (-2), i 1]] [i 1, i 2, i 3] [i 1, i 2, i 3] [] = false ∧
    checkDomainFilter [[i (-2), i 1]] [i 1, i 2, i 3] [i 1] [i 2, i 3] = false := by decide

-- v4.7 Route #34: Symbolic differentiation step rules (`DerivStepQ`)
-- Product: d/dx ((x + 1) * (x^2)) = 3x^2 + 2x; Chain: d/dx ((2x + 1)^2) = 8x + 4
theorem accept_deriv_step_sum_product_chain :
    checkDerivStep .sumRule [i 1, i 2] [i 0, i 0, i 1] [i 2, i 2] = true ∧
    checkDerivStep .productRule [i 1, i 1] [i 0, i 0, i 1] [i 0, i 2, i 3] = true ∧
    checkDerivStep .chainRule [i 0, i 0, i 1] [i 1, i 2] [i 4, i 8] = true := by decide

theorem reject_deriv_step_forged_chain_factor :
    checkDerivStep .chainRule [i 0, i 0, i 1] [i 1, i 2] [i 2, i 4] = false := by decide

-- v4.7 Route #35: Symbolic integration steps (`IntegralStepQ`: IBP & u-substitution)
-- IBP: u = x, dv = 2x, v = x^2, rem = u'*v = x^2 => (x^3)' = 2x^2 + x^2 = 3x^2
-- u-subst: F(u) = u^3, g(x) = 2x + 1, out = (2x+1)^3 = 1 + 6x + 12x^2 + 8x^3, integrand = 6 + 24x + 24x^2
theorem accept_integral_step_ibp_and_usubst :
    checkIbpStep [i 0, i 1] [i 0, i 2] [i 0, i 0, i 1] [i 0, i 0, i 1] = true ∧
    checkUSubstStep [i 0, i 0, i 0, i 1] [i 1, i 2] [i 6, i 24, i 24] [i 1, i 6, i 12, i 8] = true := by decide

theorem reject_integral_step_forged_ibp_or_missing_du :
    checkIbpStep [i 0, i 1] [i 0, i 2] [i 0, i 0, i 1] [i 0, i 1] = false ∧
    checkUSubstStep [i 0, i 0, i 0, i 1] [i 1, i 2] [i 3, i 12, i 12] [i 1, i 6, i 12, i 8] = false := by decide

-- v4.7 Route #36: Polynomial identity & contradiction outcomes (`PolyOutcomeQ`)
theorem accept_poly_outcome_identity_and_contradiction :
    checkPolyOutcome [i 1, i 2, i 1] [i 1, i 2, i 1] .identity = true ∧
    checkPolyOutcome [i 3, i 1] [i 7, i 1] .noSolution = true := by decide

theorem reject_poly_outcome_misclassified :
    checkPolyOutcome [i 3, i 1] [i 7, i 1] .identity = false ∧
    checkPolyOutcome [i 0, i 1] [i 2] .noSolution = false := by decide

-- v4.7 Route #37: Injective transformation steps (`InjectiveStepQ`)
theorem accept_injective_affine_and_cube :
    checkInjectiveStep (.affine (i 2) (i 3)) (i 4) (i 4) (i 11) (i 11) = true ∧
    checkInjectiveStep .cube (i (-3)) (i (-3)) (i (-27)) (i (-27)) = true := by decide

theorem reject_injective_zero_affine_or_forged_cube :
    checkInjectiveStep (.affine (i 0) (i 3)) (i 4) (i 5) (i 3) (i 3) = false ∧
    checkInjectiveStep .cube (i 2) (i 2) (i 8) (i 9) = false := by decide

-- v4.7 Route #38: Linear-system equivalence step (`LinearSysStepQ`)
private def sysStepA : MatQ := [[i 1, i 2], [i 3, i 4]]
private def sysStepB : VecQ := [i 5, i 11]
private def sysStepA' : MatQ := [[i 1, i 2], [i 0, i (-2)]]
private def sysStepB' : VecQ := [i 5, i (-4)]

theorem accept_linear_sys_step_addmul :
    checkLinearSysStep 2 2 (.addMul 0 1 (i (-3))) sysStepA sysStepB sysStepA' sysStepB' = true := by decide

theorem reject_linear_sys_step_forged_rhs :
    checkLinearSysStep 2 2 (.addMul 0 1 (i (-3))) sysStepA sysStepB sysStepA' [i 5, i (-3)] = false := by decide

-- v4.7 Route #39: FTC evaluation bar (`FtcBarQ`)
-- ∫_0^2 (3x^2 - 2x + 1) dx = [x^3 - x^2 + x]_0^2 = 6 - 0 = 6
theorem accept_ftc_bar_cubic :
    checkFtcBar [i 1, i (-2), i 3] [i 0, i 1, i (-1), i 1] (i 0) (i 2) (i 0) (i 6) (i 6) = true := by decide

theorem reject_ftc_bar_forged_endpoint_or_diff :
    checkFtcBar [i 1, i (-2), i 3] [i 0, i 1, i (-1), i 1] (i 0) (i 2) (i 1) (i 6) (i 5) = false ∧
    checkFtcBar [i 1, i (-2), i 3] [i 0, i 1, i (-1), i 1] (i 0) (i 2) (i 0) (i 6) (i 7) = false := by decide

-- v4.7 Route #40: Compositional ODE integrating-factor step (`OdeStepQ`)
-- For constant-zero p = 0, mu = 1, y = x^2, q = 2x: mu' = 0 = mu*0, (mu*y)' = 2x = mu*q
theorem accept_ode_step_integrating_factor :
    checkOdeIntegratingFactor [] [i 0, i 2] [i 1] [i 0, i 0, i 1] = true := by decide

theorem reject_ode_step_zero_mu_or_bad_rhs :
    checkOdeIntegratingFactor [] [i 0, i 2] [] [i 0, i 0, i 1] = false ∧
    checkOdeIntegratingFactor [] [i 0, i 3] [i 1] [i 0, i 0, i 1] = false := by decide

-- v4.7 Route #41: Forward-implication step (`ImplicationStepQ`)
theorem accept_implication_square_and_mul :
    checkImplicationStep .squareBothSides [i 1, i 1] [i 3] [i 1, i 2, i 1] [i 9] = true ∧
    checkImplicationStep (.multiplyPoly [i (-2), i 1]) [i 1] [i 3] [i (-2), i 1] [i (-6), i 3] = true := by decide

theorem reject_implication_forged_square :
    checkImplicationStep .squareBothSides [i 1, i 1] [i 3] [i 1, i 0, i 1] [i 9] = false := by decide

-- v4.7 Route #42: Rational unit-circle trig equation & inequality bounds (`TrigEqBoundQ`)
theorem accept_trig_eq_and_ineq_bounds :
    checkTrigCosEq (r 5 4) none = true ∧
    checkTrigCosEq (r 3 5) (some (r 3 5, r 4 5)) = true ∧
    checkTrigCosGe (i (-2)) true none = true ∧
    checkTrigCosGe (r 3 2) false none = true ∧
    checkTrigCosGe (r 1 2) false (some (r 3 5, r 4 5)) = true := by decide

theorem reject_trig_eq_and_ineq_forgeries :
    checkTrigCosEq (r 3 5) none = false ∧
    checkTrigCosEq (r 3 5) (some (r 3 5, r 3 5)) = false ∧
    checkTrigCosGe (r 1 2) true none = false ∧
    checkTrigCosGe (r 4 5) false (some (r 3 5, r 4 5)) = false := by decide

-- v4.7 Route #43: Polynomial L'Hopital 0/0 limit step (`LimitStepQ`)
-- lim_{x -> 2} (x^2 - 4)/(x - 2) = 4 via N'(2) = 4, D'(2) = 1
theorem accept_limit_lhopital_step :
    checkLimitLhopitalStep [i (-4), i 0, i 1] [i (-2), i 1] [i 2, i 1] [i 1] (i 2) (i 4) = true := by decide

theorem reject_limit_lhopital_forged_ratio_or_non_zero :
    checkLimitLhopitalStep [i (-4), i 0, i 1] [i (-2), i 1] [i 2, i 1] [i 1] (i 2) (i 3) = false ∧
    checkLimitLhopitalStep [i (-3), i 0, i 1] [i (-2), i 1] [i 2, i 1] [i 1] (i 2) (i 4) = false := by decide

-- v4.7 Route #44: Sound-only rational substitution (`SubstCheckQ`)
theorem accept_subst_roots_quadratic :
    checkSubstRoots [i (-1), i 0, i 1] [] [i (-1), i 1] = true := by decide

theorem reject_subst_roots_non_root :
    checkSubstRoots [i (-1), i 0, i 1] [] [i (-1), i 2] = false := by decide

-- v5.3 Domain & constraint lattice (`DomainLatticeCert`)
theorem accept_domain_lattice_log_entails_sqrt_and_pole :
    checkDomSubsumes [.neqZero [i 0, i 1], .geZero [i 0, i 1]] [.gtZero [i 0, i 1]] = true ∧
    checkDomSubsumes [.neqZero [i (-1), i 1]] [.neqZero [i (-1), i 1, i 0]] = true := by decide

theorem reject_domain_lattice_lost_pole_exclusion :
    checkDomSubsumes [.neqZero [i 0, i 1]] [] = false ∧
    checkDomSubsumes [.gtZero [i 0, i 1]] [.geZero [i 0, i 1]] = false := by decide

-- v5.3 Exact rational interval arithmetic (`RatIntervalCert`)
theorem accept_rat_interval_arithmetic_and_zero_disjointness :
    intervalAdd ⟨i (-2), i 3⟩ ⟨r 1 2, r 3 2⟩ = ⟨r (-3) 2, r 9 2⟩ ∧
    intervalSub ⟨i 1, i 4⟩ ⟨i 2, i 3⟩ = ⟨i (-2), i 2⟩ ∧
    intervalMul ⟨i (-2), i 3⟩ ⟨i (-1), i 4⟩ = ⟨i (-8), i 12⟩ ∧
    intervalDisjointZero ⟨r 1 2, i 3⟩ = true ∧
    intervalDisjointZero ⟨i (-5), r (-1) 4⟩ = true := by decide

theorem reject_rat_interval_straddling_zero :
    intervalDisjointZero ⟨i (-1), i 1⟩ = false ∧
    intervalDisjointZero ⟨i 0, i 2⟩ = false := by decide

-- v5.3 Algebraic, radical & logarithmic reduction soundness (`AlgRadLogCert`)
theorem accept_radical_and_log_reduction_guards :
    checkRadEqStep (r 9 4) (r 3 2) = true ∧
    checkRadEqStep (i 0) (i 0) = true ∧
    checkLogSumGuard (r 1 2) (i 3) = true := by decide

theorem reject_radical_neg_rhs_and_log_nonpos_guards :
    checkRadEqStep (i 4) (i (-2)) = false ∧
    checkRadEqStep (i 4) (i 3) = false ∧
    checkLogSumGuard (i (-2)) (i (-3)) = false ∧
    checkLogSumGuard (i 0) (i 5) = false := by decide

-- v5.3 Certified polynomial root isolation (`SturmRootCert`)
-- x^2 - 2 isolated in [-3/2, -1] and [1, 3/2]; x^3 - 2 isolated in [5/4, 13/10]
theorem accept_monotone_irrational_root_isolation :
    checkRootIsolationList [i (-2), i 0, i 1]
      [⟨r (-3) 2, i (-1)⟩, ⟨i 1, r 3 2⟩] = true ∧
    checkRootIsolationBox [i (-2), i 0, i 0, i 1] ⟨r 5 4, r 13 10⟩ = true := by decide

theorem reject_nonmonotone_or_overlapping_root_isolation :
    checkRootIsolationBox [i (-2), i 0, i 0, i 1] ⟨r (-1) 2, i 2⟩ = false ∧
    checkRootIsolationList [i (-2), i 0, i 1]
      [⟨i 1, r 3 2⟩, ⟨r (-3) 2, i (-1)⟩] = false := by decide

-- v5.3 Absolute-value & exponential monotonicity laws (`AbsExpIneqCert`)
theorem accept_abs_and_exp_monotonicity_laws :
    qAbs (r (-3) 2) = r 3 2 ∧
    absLe (qAbs (r (-3) 2)) (i 2) ∧
    absLt (qPow (i 2) 2) (qPow (i 2) 3) ∧
    absLt (qPow (r 1 2) 3) (qPow (r 1 2) 2) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold absLe qAbs r i; decide
  · exact qPow_strict_inc (i 2) (by unfold absLt RatQ.one i; decide) (by omega)
  · exact qPow_strict_dec (r 1 2)
      (by unfold absLt RatQ.zero r; decide)
      (by unfold absLt RatQ.one r; decide)
      (by omega)

theorem reject_abs_neg_rhs_and_exp_nonpos_rhs :
    ¬ RatQ.Equiv (qAbs (r (-3) 2)) (i (-1)) ∧
    ¬ RatQ.Equiv (qPow (r 1 2) 4) (i (-1)) := by
  constructor
  · exact qAbs_eq_neg_impossible (r (-3) 2) (i (-1)) (by unfold absLt RatQ.zero i; decide)
  · exact qPow_eq_nonpos_impossible (r 1 2) (i (-1)) 4
      (by unfold absLt RatQ.zero r; decide)
      (by unfold absLe RatQ.zero i; decide)

-- v5.3 2x2 Determinant & Row-Operation Laws (`Det2LawsCert`)
private def detA : Mat2Q := ⟨i 2, i 1, i 1, i 3⟩
private def detB : Mat2Q := ⟨i 4, i (-1), i 2, i 5⟩

theorem accept_det2_multiplicative_and_row_ops :
    Mat2Q.det (Mat2Q.mul detA detB) = i 110 ∧
    RatQ.mul (Mat2Q.det detA) (Mat2Q.det detB) = i 110 ∧
    Mat2Q.det (Mat2Q.rowSwap detA) = i (-5) ∧
    Mat2Q.det (Mat2Q.rowScale1 (i 3) detA) = i 15 ∧
    Mat2Q.det (Mat2Q.rowAdd21 (i 4) detA) = i 5 ∧
    Mat2Q.mul detA (Mat2Q.adj detA) = Mat2Q.scalarI (i 5) := by decide

-- v5.3 Imaginary-Unit Periodicity & Complex Conjugate Root Theorem (`ComplexRootsUnityCert`)
-- p(x) = x^2 - 2x + 5 has conjugate Gaussian roots 1 + 2i and 1 - 2i
private def quadComplexPoly : List RatQ := [i 5, i (-2), i 1]
private def rootOnePlus2I : ComplexQ := ⟨i 1, i 2⟩

theorem accept_imag_periodicity_and_conjugate_root_pair :
    ComplexQ.pow imagI 4 = ComplexQ.one ∧
    ComplexQ.Equiv (ComplexQ.pow imagI 2026) (ComplexQ.pow imagI 2) ∧
    ComplexQ.Equiv (evalPolyC quadComplexPoly rootOnePlus2I) ComplexQ.zero ∧
    ComplexQ.Equiv (evalPolyC quadComplexPoly (ComplexQ.conj rootOnePlus2I)) ComplexQ.zero := by
  have hroot : ComplexQ.Equiv (evalPolyC quadComplexPoly rootOnePlus2I) ComplexQ.zero := by
    unfold ComplexQ.Equiv RatQ.Equiv
    decide
  exact ⟨by decide, imagI_pow_mod_four 2026, hroot,
    real_poly_conj_root quadComplexPoly rootOnePlus2I hroot⟩

-- v5.3 2D/3D Vector Lagrange, Cauchy-Schwarz & Orthogonal Projection (`VectorCauchyCert`)
private def vecU3 : Vec3Z := ⟨2, -1, 3⟩
private def vecV3 : Vec3Z := ⟨1, 4, -2⟩

theorem accept_vector_lagrange_cauchy_and_projection :
    Vec2Z.dot (Vec2Z.scaledProjResidual ⟨3, 4⟩ ⟨2, 1⟩) ⟨2, 1⟩ = 0 ∧
    Vec3Z.dot vecU3 (Vec3Z.cross vecU3 vecV3) = 0 ∧
    Vec3Z.dot vecV3 (Vec3Z.cross vecU3 vecV3) = 0 ∧
    Vec3Z.normSq vecU3 * Vec3Z.normSq vecV3 =
      Vec3Z.dot vecU3 vecV3 * Vec3Z.dot vecU3 vecV3 + Vec3Z.normSq (Vec3Z.cross vecU3 vecV3) := by
  decide

-- v5.3 Pascal Row-Sum, Hockey-Stick & Newton's Binomial Theorem (`BinomialPascalCert`)
theorem accept_pascal_hockey_stick_and_binomial_expansion :
    sumNat (pascal 6) 6 = 64 ∧
    sumNat (fun i => pascal i 2) 5 = pascal 6 3 ∧
    intPow (3 + (-2)) 5 =
      sumInt (fun k => (pascal 5 k : Int) * intPow 3 k * intPow (-2) (5 - k)) 5 := by
  decide

-- v5.3 Linear Congruences & Chinese Remainder Theorem (`ModularCongruenceCert`)
-- 7 * x ≡ 3 (mod 11) with Bezout 7 * (-3) + 11 * 2 = 1 => x ≡ -9 ≡ 2 (mod 11)
-- CRT: x ≡ 2 (mod 3), x ≡ 3 (mod 5) with 3 * 2 + 5 * (-1) = 1 => x = 8 (mod 15)
theorem accept_linear_congruence_and_crt :
    ModEq 11 (7 * 2) 3 ∧
    ModEq 3 8 2 ∧
    ModEq 5 8 3 ∧
    ModEq 15 (2 + 3 * 2 * (3 - 2)) 8 := by
  unfold ModEq
  decide

-- v5.3 Vieta Formulas, Completing the Square & Negative-Discriminant Impossibility (`PolyVietaCert`)
theorem accept_vieta_discriminant_and_no_real_root :
    quadDisc 1 (-5) 6 = 1 ∧
    quadDisc 1 2 5 = -16 ∧
    (∀ x : Int, evalQuad 1 2 5 x ≠ 0) ∧
    (∀ x : Int, evalQuad 1 (-6) 9 x = 0 → 2 * 1 * x + (-6) = 0) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x; exact quad_neg_disc_no_root 1 2 5 x (by unfold quadDisc; decide)
  · intro x hx; exact quad_zero_disc_unique 1 (-6) 9 x (by unfold quadDisc; decide) hx

-- v5.3 Classical Inequalities: AM-GM, QM-AM, Rearrangement & Bernoulli (`InequalityMeansCert`)
theorem accept_am_gm_rearrangement_and_bernoulli :
    (4 : Int) * 3 * 7 ≤ (3 + 7) * (3 + 7) ∧
    ((3 : Int) + 7) * (3 + 7) ≤ 2 * (3 * 3 + 7 * 7) ∧
    absLe (RatQ.add RatQ.one (RatQ.mul (RatQ.ofInt 5) (r (-1) 2)))
      (qPow (RatQ.add RatQ.one (r (-1) 2)) 5) := by
  refine ⟨am_gm_two 3 7, qm_am_two 3 7, ?_⟩
  exact bernoulli_rat (r (-1) 2) (by unfold absLe RatQ.zero RatQ.one r; decide) 5

-- v5.3 Orthogonal 2x2 Matrices & Euclidean Isometries (`MatrixOrthogonalCert`)
-- Pythagorean rational rotation Q = [[3/5, -4/5], [4/5, 3/5]] has Q^T * Q = I_2 and det(Q)^2 = 1
private def pythRotQ : Mat2Q := ⟨r 3 5, r (-4) 5, r 4 5, r 3 5⟩
private def rot90Z : Mat2Z := ⟨0, -1, 1, 0⟩

theorem accept_orthogonal_rotation_det_and_isometry :
    Mat2Q.mul (Mat2Q.transpose pythRotQ) pythRotQ = Mat2Q.id2 ∧
    RatQ.mul (Mat2Q.det pythRotQ) (Mat2Q.det pythRotQ) = RatQ.one ∧
    Mat2Z.dot2 (Mat2Z.apply rot90Z (3, -5)) (Mat2Z.apply rot90Z (2, 7)) =
      Mat2Z.dot2 (3, -5) (2, 7) := by
  decide

-- v5.3 2x2 Cramer's Rule & Degenerate Inconsistency (`LinearSystemCramerCert`)
private def cramerSys : LinSys2Z := ⟨2, 1, 1, -1, 5, 1⟩
private def parallelSys : LinSys2Z := ⟨1, 2, 2, 4, 3, 5⟩

theorem accept_cramer_and_degenerate_inconsistency :
    cramerSys.detD = -3 ∧ cramerSys.detX = -6 ∧ cramerSys.detY = -3 ∧
    cramerSys.Solves 2 1 ∧
    (∀ x y : Int, ¬ parallelSys.Solves x y) := by
  refine ⟨by decide, by decide, by decide, by unfold LinSys2Z.Solves cramerSys; decide, ?_⟩
  intro x y
  exact LinSys2Z.cramer_inconsistent parallelSys (by decide) (Or.inl (by decide)) x y

-- v5.3 Conic Focus-Directrix & Asymptote Non-Intersection (`ConicFocusDirectrixCert`)
theorem accept_conic_focus_directrix_and_asymptote_avoidance :
    ((2 : Int) - 2) * (2 - 2) + 4 * 4 = (2 + 2) * (2 + 2) ∧
    (∀ x y : Int, 9 * (x * x) - 16 * (y * y) = 16 * 9 →
      3 * x - 4 * y ≠ 0 ∧ 3 * x + 4 * y ≠ 0) := by
  refine ⟨by decide, ?_⟩
  intro x y hon
  exact hyperbola_avoids_asymptotes (a := 4) (b := 3) (by decide) (by decide) hon

-- v5.3 2D Linear Independence, Cramer Spanning & Orthogonal Basis (`LinearIndependenceCert`)
theorem accept_2d_linear_independence_and_orthogonal_basis :
    Vec2Z.det2 ⟨3, 4⟩ ⟨-4, 3⟩ ≠ 0 ∧
    Vec2Z.scale (Vec2Z.det2 ⟨2, 1⟩ ⟨1, 3⟩) ⟨7, 11⟩ =
      Vec2Z.linComb (Vec2Z.det2 ⟨7, 11⟩ ⟨1, 3⟩) (Vec2Z.det2 ⟨2, 1⟩ ⟨7, 11⟩) ⟨2, 1⟩ ⟨1, 3⟩ := by
  refine ⟨Vec2Z.orthogonal_nonzero_det_ne_zero (by decide) (by decide) (by decide), ?_⟩
  exact Vec2Z.cramer_span_2d ⟨2, 1⟩ ⟨1, 3⟩ ⟨7, 11⟩

-- v5.3 Exact Cubic Taylor Shift, Remainder & Parity (`TaylorRemainderCert`)
private def taylorCubic : CubicZ := ⟨5, -1, 2, 1⟩

theorem accept_cubic_taylor_shift_and_remainder :
    6 * taylorCubic.eval (1 + 2) =
      6 * taylorCubic.eval 1 + 6 * taylorCubic.deriv1 1 * 2 +
        3 * taylorCubic.deriv2 1 * (2 * 2) + taylorCubic.deriv3 * (2 * 2 * 2) ∧
    taylorCubic.eval (1 + 2) -
      (taylorCubic.eval 1 + taylorCubic.deriv1 1 * 2 +
        (taylorCubic.a2 + 3 * taylorCubic.a3 * 1) * (2 * 2)) =
      taylorCubic.a3 * (2 * 2 * 2) := by
  exact ⟨CubicZ.taylor_shift_factorial taylorCubic 1 2,
    CubicZ.taylor_quadratic_remainder taylorCubic 1 2⟩

-- v5.3 2x2 Cayley-Hamilton, Spectral Orthogonality & Similarity Trace (`EigenTraceDetCert`)
private def symMat2 : Mat2Z := ⟨3, 1, 1, 3⟩

theorem accept_cayley_hamilton_and_symmetric_orthogonality :
    symMat2.charPoly 4 = 0 ∧
    symMat2.charPoly 2 = 0 ∧
    Mat2Z.dot2 (1, 1) (1, -1) = 0 ∧
    Mat2Z.trace (Mat2Z.mul (Mat2Z.mul ⟨2, 1, 1, 1⟩ symMat2) (Mat2Z.adj ⟨2, 1, 1, 1⟩)) =
      Mat2Z.det ⟨2, 1, 1, 1⟩ * symMat2.trace := by
  refine ⟨?_, ?_, ?_, Mat2Z.trace_similarity ⟨2, 1, 1, 1⟩ symMat2⟩
  · exact Mat2Z.eigen_is_charPoly_root symMat2 4 (1, 1) (by decide) (Or.inl (by decide))
  · exact Mat2Z.eigen_is_charPoly_root symMat2 2 (1, -1) (by decide) (Or.inl (by decide))
  · exact Mat2Z.symmetric_eigenvectors_orthogonal symMat2 (by decide) 4 2 (by decide)
      (1, 1) (1, -1) (by decide) (by decide)

-- v5.3 Gaussian Complex Norm Multiplicativity, De Moivre & Roots of Unity (`ComplexDeMoivreCert`)
theorem accept_gaussian_norm_demoivre_and_roots_of_unity :
    GaussZ.normSq (GaussZ.pow ⟨2, 1⟩ 4) = GaussZ.intPow 5 4 ∧
    GaussZ.normSq ⟨0, 1⟩ = 1 ∧
    GaussZ.mul ⟨2, 1⟩ ⟨3, -1⟩ ≠ GaussZ.zero := by
  refine ⟨?_, ?_, GaussZ.mul_ne_zero (by decide) (by decide)⟩
  · exact GaussZ.normSq_pow ⟨2, 1⟩ 4
  · exact GaussZ.root_of_unity_normSq_eq_one (n := 4) (by decide) (by decide)

-- v5.3 Fibonacci Cassini, Addition Law & Arithmetic/Geometric Progressions (`RecurrenceFibCert`)
theorem accept_fibonacci_cassini_and_progressions :
    prefixSumZ fib 10 = fib 12 - 1 ∧
    fib 12 * fib 10 - fib 11 * fib 11 = recPow (-1) 11 ∧
    2 * prefixSumZ (fun k => 3 + (k : Int) * 4) 10 = 11 * (2 * 3 + 10 * 4) ∧
    (3 - 1) * prefixSumZ (recPow 3) 8 = recPow 3 9 - 1 := by
  exact ⟨fib_prefix_sum 10, fib_cassini 10, arith_progression_sum 3 4 10, geom_progression_sum 3 8⟩

-- v5.3 General n-th Order Leibniz Product Rule (`LeibnizProductRuleCert`)
theorem accept_leibniz_product_rule_and_exp_jet :
    leibnizMul (expJet 2) (expJet 3) 5 = expJet 5 5 ∧
    diffJet (leibnizMul (expJet 2) (expJet 3)) 4 =
      leibnizMul (diffJet (expJet 2)) (expJet 3) 4 + leibnizMul (expJet 2) (diffJet (expJet 3)) 4 ∧
    leibnizMul constOneJet (expJet 7) 6 = expJet 7 6 := by
  exact ⟨leibnizMul_exp 2 3 5, diff_leibnizMul (expJet 2) (expJet 3) 4,
    leibnizMul_constOne_left (expJet 7) 6⟩

-- v5.3 Arbitrary-Degree Polynomial Remainder, Factor & Integer-Root Divisibility (`PolyRemainderFactorCert`)
-- P(x) = x^3 - 6x^2 + 11x - 6 = [-6, 11, -6, 1] has root r = 2 => quotient (x^2 - 4x + 3) = [3, -4, 1], rem = 0
theorem accept_poly_remainder_factor_and_integer_root :
    synthDiv [-6, 11, -6, 1] 2 = ([3, -4, 1], 0) ∧
    (∀ x : Int, evalZ [-6, 11, -6, 1] x = (x - 2) * evalZ [3, -4, 1] x) ∧
    (∃ k : Int, (-6 : Int) = 2 * k) := by
  refine ⟨by decide, ?_, integer_root_divides_const (-6) [11, -6, 1] 2 (by decide)⟩
  intro x
  have h := poly_factor_divides [-6, 11, -6, 1] 2 (by decide) x
  simpa using h

-- v5.3 Weierstrass Half-Angle Parameterization & Stereographic Inverse (`WeierstrassTrigCert`)
-- Triple (3, 4, 5): w + u = 8, v = 4 => (64 - 16, 64, 64 + 16) = (48, 64, 80) = 16 * (3, 4, 5)
theorem accept_weierstrass_unit_circle_and_stereographic :
    weierCosNum 2 1 * weierCosNum 2 1 + weierSinNum 2 1 * weierSinNum 2 1 =
      weierDen 2 1 * weierDen 2 1 ∧
    weierCosNum (5 + 3) 4 = 2 * 3 * (5 + 3) ∧
    weierSinNum (5 + 3) 4 = 2 * 4 * (5 + 3) ∧
    weierDen (5 + 3) 4 = 2 * 5 * (5 + 3) ∧
    ((1 : Int) + 3 * 3) * 2 - (2 * 3) * (2 * 3) = 2 * (1 - 3 * 3) := by
  have hst := stereographic_inverse (u := 3) (v := 4) (w := 5) (by decide)
  exact ⟨weierstrass_unit_circle 2 1, hst.1, hst.2.1, hst.2.2, weierstrass_deriv_sin 3⟩

-- v5.3 Arbitrary-Degree Polynomial Product Rule & Definite IBP (`IntegrationPartsCert`)
-- u(x) = x = [0, 1], v(x) = x^2 = [0, 0, 1], u*v = x^3 = [0, 0, 0, 1]
-- F(x) = 2*x^3 (for 3*u*v' = 6x^2), G(x) = x^3 (for 3*u'*v = 3x^2), 3*u*v = 3x^3
theorem accept_polynomial_product_rule_and_definite_ibp :
    evalZ (polyDerivZ (polyMulZ [0, 1] [0, 0, 1])) 5 =
      evalZ (polyDerivZ [0, 1]) 5 * evalZ [0, 0, 1] 5 +
        evalZ [0, 1] 5 * evalZ (polyDerivZ [0, 0, 1]) 5 ∧
    evalZ [0, 0, 0, 2] 3 - evalZ [0, 0, 0, 2] 1 =
      (evalZ [0, 3] 3 * evalZ [0, 0, 1] 3 - evalZ [0, 3] 1 * evalZ [0, 0, 1] 1) -
        (evalZ [0, 0, 0, 1] 3 - evalZ [0, 0, 0, 1] 1) := by
  refine ⟨evalZ_deriv_mul [0, 1] [0, 0, 1] 5, ?_⟩
  exact definite_ibp_exact (u := [0, 3]) (v := [0, 0, 1]) (F := [0, 0, 0, 2]) (G := [0, 0, 0, 1])
    (by simp [polyDerivZ, polyDerivAuxZ, polySubZ, polyAddZ, polyNegZ, polyMulZ, polyScaleZ, allZeroZ]) 1 3

-- v5.3 Discrete Probability: Inclusion-Exclusion, CDF, Binomial Mean & Variance (`ProbabilityDiscreteCert`)
theorem accept_discrete_probability_mean_and_variance :
    2 * sumNat (fun k => k * pascal 6 k) 6 = 6 * (2 ^ 6) ∧
    discreteCdf (pascal 5) 2 ≤ discreteCdf (pascal 5) 5 ∧
    sumInt (fun k => (k : Int) * 2 + 1) 4 * sumInt (fun k => (k : Int) * 2 + 1) 4 ≤
      5 * sumInt (fun k => ((k : Int) * 2 + 1) * ((k : Int) * 2 + 1)) 4 := by
  exact ⟨binomial_mean_exact 6, discreteCdf_mono (pascal 5) (by decide),
    discrete_variance_nonneg (fun k => (k : Int) * 2 + 1) 4⟩

-- v5.3 Leibniz Alternating Series Nested Brackets & Truncation Error (`AlternatingSeriesCert`)
private def decSeq (k : Nat) : Int := if k ≤ 20 then (20 : Int) - (k : Int) else 0

theorem accept_leibniz_alternating_series_brackets :
    altSum decSeq (2 * 2 + 1) ≤ altSum decSeq (2 * 3) ∧
    (-(decSeq 5) ≤ altSum decSeq 10 - altSum decSeq 4 ∧
      altSum decSeq 10 - altSum decSeq 4 ≤ decSeq 5) := by
  have hnn : ∀ k, 0 ≤ decSeq k := by
    intro k; unfold decSeq; split <;> omega
  have hdec : ∀ k, decSeq (k + 1) ≤ decSeq k := by
    intro k; unfold decSeq; split <;> split <;> omega
  exact ⟨altSum_odd_le_even decSeq hnn hdec 2 3,
    altSum_truncation_bound decSeq hnn hdec (n := 4) (m := 10) (by decide)⟩

-- v5.3 Heaviside Partial Fraction Existence & Uniqueness (`PartialFractionCert`)
-- w4_int_05: 1 / ((x - 1)(x + 1)) = (1/2)/(x - 1) + (-1/2)/(x + 1), cleared of r1 - r2 = 2:
--   1*(x + 1) + (-1)*(x - 1) = 2 * 1
theorem accept_partial_fraction_heaviside_two_and_three_poles :
    (∀ x : Int, 1 * (x - (-1)) + (-1) * (x - 1) = (1 - (-1)) * (0 * x + 1)) ∧
    (∀ x : Int, (2 - 3) * (x - 2) * (x - 3) - (1 - 3) * (x - 1) * (x - 3) +
      (1 - 2) * (x - 1) * (x - 2) = (1 - 2) * (1 - 3) * (2 - 3)) := by
  exact ⟨fun x => partial_frac_two_poles 0 1 1 (-1) x,
    fun x => partial_frac_three_poles 1 2 3 x⟩

-- v5.3 Linear ODE Superposition & Wronskian Derivative (`LinearOdeSuperpositionCert`)
-- For y'' = 0, both y1 = 1 = [1] and y2 = x = [0, 1] are homogeneous solutions => any c1 + c2*x solves y'' = 0
-- Wronskian of u(x) = x, v(x) = x^3 satisfies W(u, v)'(x) = u(x)*v''(x) - u''(x)*v(x)
theorem accept_ode_superposition_and_wronskian :
    (∀ x : Int, evalZ (odeOp 1 0 0 (polyAddZ (polyScaleZ 5 [1]) (polyScaleZ (-3) [0, 1]))) x = 0) ∧
    evalZ (polyDerivZ (wronskianZ [0, 1] [0, 0, 0, 1])) 4 =
      evalZ [0, 1] 4 * evalZ (polyDeriv2Z [0, 0, 0, 1]) 4 -
        evalZ (polyDeriv2Z [0, 1]) 4 * evalZ [0, 0, 0, 1] 4 := by
  refine ⟨?_, wronskian_deriv_identity [0, 1] [0, 0, 0, 1] 4⟩
  intro x
  exact ode_homogeneous_superposition
    (fun t => by simp [odeOp, polyDeriv2Z, polyDerivZ, polyDerivAuxZ, polyAddZ, polyScaleZ, evalZ])
    (fun t => by simp [odeOp, polyDeriv2Z, polyDerivZ, polyDerivAuxZ, polyAddZ, polyScaleZ, evalZ]) x

-- v5.3 Sylvester 2x2 Quadratic-Form Definiteness & Hessian Saddle (`QuadraticFormDefiniteCert`)
-- Q1(x,y) = 2x^2 + 2xy + 3y^2 (a=2, b=1, c=3, det=5 > 0) => strictly positive definite
-- Q2(x,y) = x^2 + 4xy + y^2  (a=1, b=2, c=1, det=-3 < 0) => saddle: Q2(1,0) > 0, Q2(-2,1) < 0
theorem accept_sylvester_posdef_and_hessian_saddle :
    (∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < quadForm 2 1 3 x y) ∧
    (0 < quadForm 1 2 1 1 0 ∧ quadForm 1 2 1 (-2) 1 < 0) := by
  refine ⟨?_, hessian_saddle_witnesses (a := 1) (b := 2) (c := 1) (by decide) (by decide)⟩
  intro x y hne
  exact sylvester_pos_def_suff (a := 2) (b := 1) (c := 3) (by decide) (by decide) hne

-- v5.3 3x3 Determinant Sarrus, Row Ops, Triangular Product & Transpose (`Matrix3x3DetCert`)
private def mat3Ex : Mat3Z := ⟨1, 2, 3, 0, 4, 5, 1, 0, 6⟩

theorem accept_mat3_det_sarrus_row_ops_and_triangular :
    mat3Ex.det = mat3Ex.sarrus ∧
    (Mat3Z.rowSwap12 mat3Ex).det = -(mat3Ex.det) ∧
    (Mat3Z.rowAdd21 7 mat3Ex).det = mat3Ex.det ∧
    (Mat3Z.transpose mat3Ex).det = mat3Ex.det ∧
    (⟨2, 3, 5, 0, -4, 7, 0, 0, 6⟩ : Mat3Z).det = 2 * (-4) * 6 := by
  exact ⟨Mat3Z.det_eq_sarrus mat3Ex, Mat3Z.det_rowSwap12 mat3Ex,
    Mat3Z.det_rowAdd21 7 mat3Ex, Mat3Z.det_transpose mat3Ex,
    Mat3Z.det_upper_triangular ⟨2, 3, 5, 0, -4, 7, 0, 0, 6⟩ rfl rfl rfl⟩

-- v5.3 3D Analytic Geometry: Triple Product, BAC-CAB, Jacobi & Coplanarity (`Vector3DGeometryCert`)
private def vecW3 : Vec3Z := ⟨-2, 3, 5⟩

theorem accept_3d_triple_baccab_jacobi_and_coplanar :
    Vec3Z.triple vecU3 vecV3 vecW3 = (Vec3Z.rowsMat vecU3 vecV3 vecW3).det ∧
    Vec3Z.triple vecU3 vecV3 vecW3 = Vec3Z.triple vecV3 vecW3 vecU3 ∧
    Vec3Z.cross vecU3 (Vec3Z.cross vecV3 vecW3) =
      Vec3Z.sub (Vec3Z.scale (Vec3Z.dot vecU3 vecW3) vecV3)
        (Vec3Z.scale (Vec3Z.dot vecU3 vecV3) vecW3) ∧
    Vec3Z.triple (Vec3Z.add (Vec3Z.scale 3 vecV3) (Vec3Z.scale (-2) vecW3)) vecV3 vecW3 = 0 := by
  exact ⟨Vec3Z.triple_eq_det3 vecU3 vecV3 vecW3, Vec3Z.triple_cyclic vecU3 vecV3 vecW3,
    Vec3Z.bac_cab vecU3 vecV3 vecW3, Vec3Z.triple_coplanar 3 (-2) vecV3 vecW3⟩

-- v5.3 Modular Congruence Ring, Binary Modular Exponentiation & Base-10 Divisibility (`ModularArithmeticRingCert`)
theorem accept_modular_ring_powmod_and_divisibility :
    powMod 7 256 13 = (7 ^ 256) % 13 ∧
    powMod 7 12 13 = 1 ∧
    ModEqN 13 (20 ^ 7) (7 ^ 7) ∧
    (10 ^ 100) % 9 = 1 ∧
    (10 ^ (2 * 50)) % 11 = 1 ∧
    (10 ^ (2 * 50 + 1)) % 11 = 10 := by
  have h11 := pow10_mod_eleven 50
  have h12 : powMod 7 12 13 = 1 := by
    rw [powMod_spec]
  exact ⟨powMod_spec 7 256 13, h12, modEqN_pow (m := 13) (a := 20) (b := 7) rfl 7,
    pow10_mod_nine 100, h11.1, h11.2⟩

-- v5.3 Lagrange Interpolation, Vandermonde Uniqueness, Quadratic MVT & Cubic Simpson Exactness (`LagrangeInterpCert`)
theorem accept_lagrange_vandermonde_mvt_and_simpson :
    lagrange3Num 0 1 1 3 2 7 0 = vandermonde3 0 1 2 * 1 ∧
    lagrange3Num 0 1 1 3 2 7 1 = vandermonde3 0 1 2 * 3 ∧
    lagrange3Num 0 1 1 3 2 7 2 = vandermonde3 0 1 2 * 7 ∧
    vandermonde3 0 1 2 ≠ 0 ∧
    (∀ a b c : Int, (a * (5 * 5) + b * 5 + c) - (a * (1 * 1) + b * 1 + c) =
      (a * (1 + 5) + b) * (5 - 1)) ∧
    antiderivCubic12 2 (-3) 5 7 (3 + 2) - antiderivCubic12 2 (-3) 5 7 (3 - 2) =
      4 * 2 * (evalCubic 2 (-3) 5 7 (3 - 2) + 4 * evalCubic 2 (-3) 5 7 3 +
        evalCubic 2 (-3) 5 7 (3 + 2)) := by
  have hl := lagrange3_exact_nodes 0 1 1 3 2 7
  exact ⟨hl.1, hl.2.1, hl.2.2,
    vandermonde3_ne_zero (by decide) (by decide) (by decide),
    fun a b c => quadratic_mean_value_exact a b c 1 5,
    simpson_exact_for_cubic 2 (-3) 5 7 3 2⟩

-- v5.3 Extended Euclidean Algorithm, Bézout's Identity & Euclid's Lemma (`EuclidGcdBezoutCert`)
theorem accept_extgcd_bezout_and_euclid_lemma :
    (extGcd 252 105).1 = Nat.gcd 252 105 ∧
    (252 : Int) * (extGcd 252 105).2.1 + (105 : Int) * (extGcd 252 105).2.2 =
      ((extGcd 252 105).1 : Int) ∧
    Nat.gcd 252 105 * Nat.lcm 252 105 = 252 * 105 ∧
    (∀ c : Nat, 7 ∣ 15 * c → 7 ∣ c) := by
  exact ⟨extGcd_fst_eq_gcd 252 105, extGcd_bezout 252 105, gcd_mul_lcm_eq 252 105,
    fun _ hdvd => euclid_lemma_coprime (by decide) hdvd⟩

-- v5.3 Arbitrary-Length Cauchy-Schwarz, Chebyshev & QM-AM Inequalities (`CauchySchwarzChebyshevCert`)
theorem accept_general_n_cauchy_schwarz_and_chebyshev :
    sumInt (fun k => ((k : Int) + 1) * (2 * (k : Int) + 3)) 9 *
      sumInt (fun k => ((k : Int) + 1) * (2 * (k : Int) + 3)) 9 ≤
      sumInt (fun k => ((k : Int) + 1) * ((k : Int) + 1)) 9 *
      sumInt (fun k => (2 * (k : Int) + 3) * (2 * (k : Int) + 3)) 9 ∧
    sumInt (fun k => (k : Int) + 1) 9 * sumInt (fun k => 2 * (k : Int) + 3) 9 ≤
      10 * sumInt (fun k => ((k : Int) + 1) * (2 * (k : Int) + 3)) 9 ∧
    sumInt (fun k => (k : Int) + 1) 9 * sumInt (fun k => (k : Int) + 1) 9 ≤
      10 * sumInt (fun k => ((k : Int) + 1) * ((k : Int) + 1)) 9 := by
  exact ⟨cauchy_schwarz_int (fun k => (k : Int) + 1) (fun k => 2 * (k : Int) + 3) 9,
    chebyshev_sum_ineq (fun _ _ h => by omega) (fun _ _ h => by omega) 9,
    qm_am_from_cauchy_schwarz (fun k => (k : Int) + 1) 9⟩

-- v5.3 Chebyshev Polynomials T_n / U_n Pell & Turán Determinant Identities (`ChebyshevPolyCert`)
theorem accept_chebyshev_pell_turan_and_endpoints :
    chebT 8 3 * chebT 8 3 - (3 * 3 - 1) * (chebU 7 3 * chebU 7 3) = 1 ∧
    chebT 7 5 * chebT 7 5 - chebT 6 5 * chebT 8 5 = 1 - 5 * 5 ∧
    chebT 25 1 = 1 ∧
    chebU 25 1 = 26 ∧
    chebT 25 (-1) = -1 := by
  exact ⟨cheb_pell_identity 7 3, cheb_turan_identity 6 5, chebT_one 25,
    chebU_one 25, by rw [chebT_neg_one 25]; decide⟩

-- v5.3 Discrete Calculus Rising-Factorial Integral, Faulhaber Power Sums & Nicomachus (`RisingFactSumCert`)
theorem accept_rising_fact_faulhaber_and_nicomachus :
    4 * sumOneTo (fun k => risingFact k 3) 10 = risingFact 10 4 ∧
    6 * sumOneTo (fun k => k * k) 20 = 20 * 21 * 41 ∧
    sumOneTo (fun k => k * k * k) 15 =
      sumOneTo (fun k => k) 15 * sumOneTo (fun k => k) 15 := by
  exact ⟨sum_risingFact_exact 10 3, sum_squares_exact 20, nicomachus_sum_cubes 15⟩

-- v5.3 Pell's Diophantine Equation Unit Group & Infinite Positive Series (`PellEquationCert`)
-- D = 2: fundamental negative unit (1, 1) has N = -1 => even powers solve x^2 - 2y^2 = 1
-- D = 3: fundamental unit (2, 1) has N = 1 => every power solves x^2 - 3y^2 = 1 and strictly grows
theorem accept_pell_diophantine_units_and_monotonicity :
    pellNorm 2 (pellPow 2 ⟨1, 1⟩ (2 * 4)) = 1 ∧
    pellNorm 2 (pellPow 2 ⟨1, 1⟩ (2 * 4 + 1)) = -1 ∧
    pellNorm 3 (pellPow 3 ⟨2, 1⟩ 5) = 1 ∧
    (pellPow 3 ⟨2, 1⟩ 4).y < (pellPow 3 ⟨2, 1⟩ 5).y ∧
    (pellPow 3 ⟨2, 1⟩ 5).x < (pellPow 3 ⟨2, 1⟩ 6).x := by
  have h2 := pellPow_norm_neg_one (D := 2) (p := ⟨1, 1⟩) (by decide) 4
  have h3 := pellPow_norm_one (D := 3) (p := ⟨2, 1⟩) (by decide) 5
  have hm := pellPow_pos_and_strict_mono (D := 3) (p := ⟨2, 1⟩) (by decide) (by decide) (by decide) 4
  exact ⟨h2.1, h2.2, h3, hm.2.2.1, hm.2.2.2⟩

-- v5.3 Multiple-Angle Trig & Hyperbolic Lorentz Boost Preservation (`ComplexPolarExpCert`)
theorem accept_trig_triple_and_hyperbolic_lorentz :
    (trigPow 0 1 7).1 * (trigPow 0 1 7).1 + (trigPow 0 1 7).2 * (trigPow 0 1 7).2 = 1 ∧
    trigPow 3 4 (2 + 3) = trigMul (trigPow 3 4 2) (trigPow 3 4 3) ∧
    (∀ c s : Int, c * c + s * s = 1 →
      (trigPow c s 3).1 = 4 * (c * c * c) - 3 * c ∧
      (trigPow c s 3).2 = 3 * s - 4 * (s * s * s)) ∧
    (∀ ch sh : Int, ch * ch - sh * sh = 1 →
      (hypPow ch sh 6).1 * (hypPow ch sh 6).1 - (hypPow ch sh 6).2 * (hypPow ch sh 6).2 = 1 ∧
      (hypPow ch sh 2).1 = 2 * (ch * ch) - 1) := by
  exact ⟨trigPow_unit_circle (by decide) 7, trigPow_add 3 4 2 3,
    fun _ _ h => trigPow_triple_unit h,
    fun _ _ h => ⟨hypPow_hyperbola h 6, (hypPow_double h).1⟩⟩

-- v5.3 Finite Continued Fractions: Convergent Determinant & Irreducibility (`ContinuedFractionCert`)
-- [3; 7, 15, 1] -> 355/113 (Milü approximation of pi), det = (-1)^4 = 1, gcd(355, 113) = 1
theorem accept_continued_fraction_convergents_and_coprimality :
    (cfMat [3, 7, 15, 1]).a = 355 ∧
    (cfMat [3, 7, 15, 1]).c = 113 ∧
    (cfMat [3, 7, 15, 1]).det = 1 ∧
    Nat.gcd (cfMat [3, 7, 15, 1]).a.natAbs (cfMat [3, 7, 15, 1]).c.natAbs = 1 := by
  exact ⟨by decide, by decide, cfMat_det [3, 7, 15, 1], cf_convergent_coprime [3, 7, 15, 1]⟩

-- v5.3 3x3 Adjugate Matrix Identity & 3x3 Cramer's Rule (`Matrix3x3InverseCert`)
theorem accept_mat3_adjugate_and_cramer3 :
    (∀ A : Mat3Z, Mat3Z.mul A (Mat3Z.adj A) = Mat3Z.diag A.det ∧
      Mat3Z.mul (Mat3Z.adj A) A = Mat3Z.diag A.det) ∧
    (∀ (A : Mat3Z) (x b : Vec3Z), Mat3Z.applyVec A x = b →
      A.det * x.x = (Mat3Z.repCol1 A b).det ∧
      A.det * x.y = (Mat3Z.repCol2 A b).det ∧
      A.det * x.z = (Mat3Z.repCol3 A b).det) ∧
    (∀ (A : Mat3Z) (x1 x2 b : Vec3Z), A.det ≠ 0 →
      Mat3Z.applyVec A x1 = b → Mat3Z.applyVec A x2 = b → x1 = x2) := by
  exact ⟨fun A => ⟨Mat3Z.mul_adj A, Mat3Z.adj_mul A⟩,
    fun _ _ _ h => cramer3_sound h,
    fun _ _ _ _ hd h1 h2 => cramer3_unique hd h1 h2⟩

-- v5.3 Harmonic Numbers & Oresme's Divergence Bound (`HarmonicOresmeCert`)
theorem accept_harmonic_oresme_divergence :
    ratLe ⟨(2 + 4 : Nat), 2, by omega⟩ (harmonic (2 ^ 4)) ∧
    (∀ n : Nat, harmLt (harmonic n) (harmonic (n + 1))) ∧
    (∀ M : Nat, ∃ N : Nat, ratLe (RatQ.ofInt M) (harmonic N)) := by
  exact ⟨harmonic_oresme_bound 4, harmonic_strict_mono_step, harmonic_unbounded⟩

-- v5.3 Bernoulli's Inequality (Int & RatQ), Exponential & Factorial Bounds (`BernoulliPowerBoundCert`)
theorem accept_bernoulli_and_growth_bounds :
    (∀ (x : Int) (n : Nat), -1 ≤ x → 1 + (n : Int) * x ≤ bIntPow (1 + x) n) ∧
    (∀ (x : RatQ) (n : Nat), ratLe (RatQ.ofInt (-1)) x →
      ratLe (RatQ.add (RatQ.ofInt 1) (RatQ.mul (RatQ.ofInt n) x))
        (bRatPow (RatQ.add (RatQ.ofInt 1) x) n)) ∧
    (∀ n : Nat, n < 2 ^ n ∧ 2 ^ n ≤ bFact (n + 1)) ∧
    (∀ n : Nat, 5 ≤ n → n * n < 2 ^ n) := by
  exact ⟨fun _ n hx => bernoulli_int_general hx n, fun _ n hx => bernoulli_rat_general hx n,
    fun n => ⟨two_pow_gt_nat n, fact_ge_two_pow n⟩, fun _ hn => two_pow_gt_sq hn⟩

-- v5.3 Arbitrary-Degree Rational Root Theorem & Quartic Vieta (`QuarticRationalRootCert`)
-- For 2x^3 - 3x^2 - 8x + 12 = 0 (coeffs [12, -8, -3, 2]), reduced root 3/2 satisfies 3|12 and 2|2.
theorem accept_rational_root_and_quartic_vieta :
    homEval [12, -8, -3, 2] 3 2 = 0 ∧
    ((3 : Int) ∣ 12 ∧ (2 : Int) ∣ 2) ∧
    (∀ (p : Int) (q : Nat), Nat.Coprime p.natAbs q →
      homEval [-6, 11, -6, 1] p (q : Int) = 0 → q = 1 ∧ p ∣ (-6 : Int)) ∧
    (∀ x u v : Int, (x * x - u) * (x * x - v) = x * x * x * x - (u + v) * (x * x) + u * v) := by
  have hrr := rational_root_theorem (cs := [12, -8, -3, 2]) (a0 := 12) (ad := 2) (p := 3) (q := 2)
    rfl rfl (by decide) (by decide)
  exact ⟨by decide, hrr,
    fun _ _ hc hr => monic_rational_root_is_int rfl rfl hc hr,
    biquadratic_factor⟩

-- v5.3 4-Point Discrete Fourier Transform, Parseval, Convolution & Walsh-Hadamard (`DiscreteFourierParsevalCert`)
theorem accept_dft4_parseval_convolution_and_wht4 :
    (∀ v : Vec4G, idft4 (dft4 v) = Vec4G.scale 4 v ∧
      dft4 (dft4 (dft4 (dft4 v))) = Vec4G.scale 16 v ∧
      (dft4 v).energy = 4 * v.energy) ∧
    (∀ x y : Vec4G, dft4 (conv4 x y) = pointMul4 (dft4 x) (dft4 y)) ∧
    (∀ a0 a1 a2 a3 : Int,
      let (b0, b1, b2, b3) := wht4 a0 a1 a2 a3
      wht4 b0 b1 b2 b3 = (4 * a0, 4 * a1, 4 * a2, 4 * a3) ∧
      b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 = 4 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3)) := by
  exact ⟨fun v => ⟨idft4_dft4 v, dft4_pow4 v, dft4_parseval v⟩,
    dft4_conv_eq_mul,
    fun a0 a1 a2 a3 => ⟨wht4_invol a0 a1 a2 a3, wht4_parseval a0 a1 a2 a3⟩⟩

-- v5.3 Constructive Chinese Remainder Theorem: Existence & Uniqueness (`ChineseRemainderCert`)
-- Classic Sunzi example: x ≡ 2 (mod 3), x ≡ 3 (mod 5) -> unique x = 8 in [0, 15).
theorem accept_chinese_remainder_existence_and_uniqueness :
    ((3 : Int) ∣ (8 - 2) ∧ (5 : Int) ∣ (8 - 3)) ∧
    (∀ (m n : Nat) (a b : Int), 0 < m → 0 < n → Nat.Coprime m n →
      ∃ x0 : Int, 0 ≤ x0 ∧ x0 < ((m * n : Nat) : Int) ∧
        ((m : Int) ∣ (x0 - a)) ∧ ((n : Int) ∣ (x0 - b))) ∧
    (∀ (m n : Nat) (a b x1 x2 : Int), Nat.Coprime m n →
      0 ≤ x1 → x1 < ((m * n : Nat) : Int) → 0 ≤ x2 → x2 < ((m * n : Nat) : Int) →
      (m : Int) ∣ (x1 - a) → (n : Int) ∣ (x1 - b) →
      (m : Int) ∣ (x2 - a) → (n : Int) ∣ (x2 - b) → x1 = x2) := by
  exact ⟨⟨by decide, by decide⟩,
    fun _ _ a b hm hn hc => crt_exists_canonical hm hn hc a b,
    fun _ _ _ _ _ _ hc h1l h1h h2l h2h h1m h1n h2m h2n =>
      crt_unique_in_range hc h1l h1h h2l h2h h1m h1n h2m h2n⟩
