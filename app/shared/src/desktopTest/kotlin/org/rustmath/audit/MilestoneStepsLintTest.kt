package org.rustmath.audit

import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * Live EN + RU [StepsAutoLinter] verification over representative milestone cases
 * executed against the compiled Rust native bridge.
 */
class MilestoneStepsLintTest {
    private fun assertCleanSolve(
        input: String,
        targetVar: String? = null,
        systemVars: List<String>? = null,
        method: String? = null,
        allowComplex: Boolean = false,
        minSteps: Int = 1,
        forbidCodes: Set<String> = DEFAULT_FORBIDDEN,
    ) {
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val resp = NativeSolverClient.solve(
                SolveRequest(
                    protocolInput = input,
                    targetVar = targetVar,
                    systemVars = systemVars,
                    method = method,
                    allowComplex = allowComplex,
                    locale = locale,
                ),
            )
            assertTrue(resp.ok, "Solve failed ($locale) for $input: ${resp.error}")
            assertTrue(resp.verify.passed, "Verify failed ($locale) for $input")
            assertTrue(
                resp.steps.size >= minSteps,
                "Expected >=$minSteps steps ($locale) for $input, got ${resp.steps.size}",
            )
            val lints = StepsAutoLinter.lint(resp, locale)
            val bad = lints.filter { it.code in forbidCodes }
            assertEquals(emptyList(), bad, "Unexpected lints ($locale) for $input: $bad")
        }
    }

    @Test
    fun epic1DeterminantsIntegralsAndDerivativesHaveZeroBlackboxAndSignArtifacts() {
        // 1A: 3x3 trig determinants
        assertCleanSolve(
            "{det({mat({mat_row({(sin({α}))^2},{cos({2α})},{(cos({α}))^2})},{mat_row({(sin({β}))^2},{cos({2β})},{(cos({β}))^2})},{mat_row({(sin({γ}))^2},{cos({2γ})},{(cos({γ}))^2})})})}",
            minSteps = 2,
        )
        assertCleanSolve(
            "{det({mat({mat_row({(sin({α}))^2},{1},{(cos({α}))^2})},{mat_row({(sin({β}))^2},{1},{(cos({β}))^2})},{mat_row({(sin({γ}))^2},{1},{(cos({γ}))^2})})})}",
            minSteps = 2,
        )

        // 1B: 5 multi-step indefinite integrals
        for (input in listOf(
            "{integral({frac({1},{root2({x^2-7})})},{x})}",
            "{integral({frac({(sin({x}))^2},{(cos({x}))^6})},{x})}",
            "{integral({frac({1},{(sin({x}))^4*(cos({x}))^2})},{x})}",
            "{integral({(tan({x}))^3},{x})}",
            "{integral({(cos({x}))^5},{x})}",
        )) {
            assertCleanSolve(input, minSteps = 2)
        }

        // 1C: 3 derivative sign-typography cases preserving 3-step progression
        for (input in listOf(
            "{derivation_diff({x},{frac({1},{x})-frac({1},{x^2})-frac({1},{x^3})})}",
            "{derivation_diff({x},{frac({2},{2x-1})-frac({1},{x})})}",
            "{derivation_diff({x},{(root2({x})-1)(frac({1},{root2({x})})+1)})}",
        )) {
            assertCleanSolve(input, minSteps = 3)
        }
    }

    @Test
    fun epic1RepresentativeBridgeOutputsHaveCleanStepLints() {
        val cases = listOf(
            "{2+3*4}",
            "{5}",
            "{x+1}",
            "{frac({2},{3})+frac({5},{6})}",
            "{frac({x^2-1},{x-1})}",
            "{root2({72})+root2({18})}",
            "{root2({3+2*root2({2})})}",
            "{frac({1},{root2({3})+1})}",
            "{gcd({48},{18})}",
            "{lcm({12},{18})}",
            "{(x+1)^3}",
            "{lu({mat({mat_row({1},{2})},{mat_row({3},{4})})})}",
            "{qr({mat({mat_row({1},{1})},{mat_row({0},{1})})})}",
            "{sigma_def({n},{1},{\\infty},{frac({1},{n^2})})}",
            "{sigma_def({n},{1},{\\infty},{frac({1},{2^n})})}",
        )
        val failures = mutableListOf<String>()
        for (input in cases) {
            for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
                val resp = NativeSolverClient.solve(SolveRequest(protocolInput = input, locale = locale))
                if (!resp.ok || !resp.verify.passed) {
                    failures.add("$input ($locale): ok=${resp.ok} verified=${resp.verify.passed} err=${resp.error}")
                    continue
                }
                val bad = StepsAutoLinter.lint(resp, locale).filter { it.code in STRICT_FORBIDDEN }
                if (bad.isNotEmpty()) {
                    failures.add("$input ($locale): $bad")
                }
            }
        }
        assertEquals(emptyList(), failures, failures.joinToString("\n"))
    }

    @Test
    fun epic2SoundnessDiscrepanciesHaveCleanEnAndRuSteps() {
        // 2A: derivatives, gradient, radical/log simplification
        for (input in listOf(
            "{derivation_diff({x},{frac({a},{root({3},{x^3})})+frac({root({3},{x^2})},{b})})}",
            "{derivation_diff({x},{asin({2^x})})}",
            "{grad({(frac({y},{x}))^z},{x},{y},{z})}",
            "{ln({root2({frac({1+x^2},{1-x^2})})})}",
            "{log({sin({2\\pi x+frac({\\pi},{2})})},{2})}",
        )) {
            assertCleanSolve(input, minSteps = 1)
        }
        // 2B: non-smooth and transcendental function analysis
        for (input in listOf(
            "{root({3},{(x+1)^2})+root({3},{(x-1)^2})}",
            "{frac({x},{2})+acot({x})}",
        )) {
            assertCleanSolve(input, method = "function_analyze", minSteps = 1)
        }
        // 2C: definite, improper, interior-singularity, divergent, and indefinite integrals
        for (input in listOf(
            "{integral_def({0},{2},{frac({x},{(x^2-1)^(frac({4},{5}))})},{x})}",
            "{integral_def({1},{\\e},{frac({1},{x*(ln({x}))^3})},{x})}",
            "{integral_def({0},{+\\infty},{\\e^(-2x) cos({x})},{x})}",
            "{integral({frac({ln({x})},{root({3},{x})})},{x})}",
        )) {
            assertCleanSolve(input, minSteps = 1)
        }
        // 2D: complex det, complex rank, parametric rank, complex 4th root
        assertCleanSolve(
            "{det({mat({mat_row({cos({α})+\\i sin({α})},{1})},{mat_row({1},{cos({α})-\\i sin({α})})})})}",
            allowComplex = true,
            minSteps = 1,
        )
        assertCleanSolve(
            "{mat({mat_row({1+\\i},{1-\\i},{2+3\\i})},{mat_row({\\i},{1},{2})},{mat_row({1-\\i},{-1-\\i},{3-2\\i})},{mat_row({4},{-4\\i},{10+2\\i})})}",
            method = "matrix_rank",
            allowComplex = true,
            minSteps = 1,
        )
        assertCleanSolve(
            "{mat({mat_row({3},{1},{1},{4})},{mat_row({λ},{4},{10},{1})},{mat_row({1},{7},{17},{3})},{mat_row({2},{2},{4},{3})})}",
            method = "matrix_rank",
            minSteps = 1,
        )
        assertCleanSolve(
            "{root({4},{-1})}",
            allowComplex = true,
            minSteps = 2,
        )
    }

    @Test
    fun epic3AdvancedIntegralsHaveCleanMultiStepEnAndRuTraces() {
        for (input in listOf(
            "{integral({root({3},{x^2})},{x})}",
            "{integral({root({4},{x^3})},{x})}",
            "{integral({frac({1},{root({n},{x})})},{x})}",
            "{integral({\\e^(a*x)*cos({b*x})},{x})}",
            "{integral({cos({ln({x})})},{x})}",
            "{integral({\\e^(root({3},{x}))},{x})}",
            "{integral({frac({x},{root({3},{x+1})})},{x})}",
            "{integral({(sinh({x}))^3},{x})}",
            "{integral({(sinh({x}))^2*(cosh({x}))^2},{x})}",
            "{integral({(tanh({x}))^3},{x})}",
            "{integral({frac({asin({root2({x})})},{root2({1-x})})},{x})}",
            "{integral({root2({x^2+a})},{x})}",
            "{integral({frac({x^2},{root2({a^2-x^2})})},{x})}",
            "{frac({1},{2})*integral_def({0},{2},{x^2},{x})}",
            "{2*integral_def({0},{1},{x},{x})+3*integral_def({0},{2},{x^2},{x})}",
        )) {
            assertCleanSolve(input, minSteps = 2)
        }
    }

    @Test
    fun epic4LimitsHaveCleanMultiStepEnAndRuTraces() {
        for (input in listOf(
            "{lim({n},{\\infty},{frac({(n+2)^3-(n-2)^3},{95n^3+39n})})}",
            "{lim({x},{\\infty},{frac({x^3},{2x^2-1})-frac({x^2},{2x+1})})}",
            "{lim({h},{0},{frac({(x+h)^3-x^3},{h})})}",
            "{lim({x},{a},{frac({x^2-(a+1)x+a},{x^3-a^3})})}",
            "{lim({x},{1},{frac({x^m-1},{x^n-1})})}",
            "{lim({x},{0},{frac({cos({α x})-cos({β x})},{x^2})})}",
            "{lim({x},{1},{frac({a^x-a},{x-1})})}",
            "{lim({x},{+\\infty},{root2({x+root2({x+root2({x})})})-root2({x})})}",
            "{lim({x},{0},{frac({root2({2+x})-root2({2-x})},{root({3},{2+x})-root({3},{2-x})})})}",
            "{lim({x},{\\infty},{x^(frac({3},{2}))*(root2({x^3+2})-root2({x^3-2}))})}",
            "{lim({x},{+\\infty},{frac({root2({2x})},{root2({3x+root2({3x+root2({3x})})})})})}",
            "{lim({x},{frac({\\pi},{4})},{frac({root2({2})-2 cos({x})},{\\pi-4x})})}",
            "{lim({x},{frac({\\pi},{2})},{(frac({\\pi},{2})-x)*tan({x})})}",
            "{lim({n},{\\infty},{frac({2^n+3^n},{2^n-3^n})})}",
            "{lim({n},{\\infty},{frac({root({3},{n^2}) sin({n^2})},{n-1})})}",
        )) {
            assertCleanSolve(input, minSteps = 2)
        }
    }

    @Test
    fun epic5ComplexAlgebraHasCleanMultiStepEnAndRuTraces() {
        for (input in listOf(
            "{root({3},{-8})}",
            "{root({4},{16})}",
            "{root2({\\i})}",
            "{root({4},{2 root2({3})+2\\i})}",
            "{(1+\\i)^8*(1-\\i root2({3}))^(-6)}",
            "{z^2+(5-2\\i) z+5(1-\\i)=0}",
            "{(z+1)^4+16=0}",
            "{z^4-(1+\\i) z^2+2(1+\\i)=0}",
            "{z^6+4z^3+3=0}",
            "{abs({z})-z=1+2\\i}",
            "{abs({z})-z=-1+2\\i}",
            "{system({=({(3-\\i) z_1+(4+2\\i) z_2},{1+3\\i})},{=({(4+2\\i) z_1-(2+3\\i) z_2},{7})})}",
            "{(1+\\i) mat({mat_row({1},{\\i})},{mat_row({1},{-\\i})})+(1-\\i) mat({mat_row({\\i},{1})},{mat_row({-\\i},{1})})}",
        )) {
            assertCleanSolve(input, allowComplex = true, minSteps = 2)
        }
        assertCleanSolve(
            "{(mat({mat_row({cos({α})},{-sin({α})})},{mat_row({sin({α})},{cos({α})})}))^(-1)}",
            minSteps = 2,
        )
    }

    @Test
    fun epic6DetVectorsAndLeibnizHaveCleanEnAndRuTraces() {
        val u = "mat({mat_row({4},{-2},{-4})})"
        val v = "mat({mat_row({6},{-3},{2})})"
        val u3 = "mat({mat_row({3},{-1},{2})})"
        val v3 = "mat({mat_row({1},{2},{-1})})"
        for (input in listOf(
            "{det({mat({mat_row({x},{x+1})},{mat_row({-4},{x+1})})})=0}",
            "{det({mat({mat_row({cos({8x})},{-sin({5x})})},{mat_row({sin({8x})},{cos({5x})})})})=0}",
            "{det({mat({mat_row({3},{x},{-x})},{mat_row({2},{-1},{3})},{mat_row({x+10},{1},{1})})})=0}",
            "{det({mat({mat_row({3},{-2},{1})},{mat_row({1},{x},{-2})},{mat_row({-1},{2},{-1})})})<0}",
            "{dot({2*$u-3*$v},{$u+2*$v})}",
            "{abs({$u-$v})^2}",
            "{abs({2*$u-3*$v})}",
            "{cross({2*$u3+$v3},{$v3})}",
            "{derivation_diff({x},{integral_def({x},{x^3},{cos({t^2})},{t})})}",
        )) {
            assertCleanSolve(input, minSteps = 2)
        }
        assertCleanSolve(
            "{derivation_diff({x},{integral_def({0},{x^2},{sin({t})},{t})})}",
            minSteps = 1,
        )
    }

    @Test
    fun v43CompetitionAlgebraHasCleanEnAndRuTraces() {
        for (input in listOf(
            "{root2({x + root2({x + 2})}) = 2}",
            "{root2({x + 2*root2({x - 1})}) + root2({x - 2*root2({x - 1})}) = 4}",
            "{(x + 2)^(1/3) + (x - 6)^(1/3) = 2}",
            "{x^6 - 4*x^5 - 6*x^4 + 28*x^3 - 6*x^2 - 4*x + 1 = 0}",
            "{ln({x - 1}) + ln({x - 3}) <= ln({3})}",
            "{ln({x}) < ln({1/(2 - x)})}",
            "{root2({x + 6}) - root2({x + 1}) > 1}",
            "{cos({2*x}) + sin({x}) > 0}",
            "{cos({2*x}) + sin({x}) > 2}",
            "{mod({3^2025},{13})}",
        )) {
            assertCleanSolve(input, minSteps = 1)
        }
        assertCleanSolve("{a*x^2 - (a + 1)*x + 1 <= 0}", targetVar = "x", minSteps = 1)
        assertCleanSolve(
            "system({x*y = 6}, {y*z = 12}, {z*x = 8})",
            systemVars = listOf("x", "y", "z"),
            minSteps = 1,
        )
        assertCleanSolve(
            "system({x + y + z = 6}, {x*y + y*z + z*x = 11}, {x*y*z = 6})",
            systemVars = listOf("x", "y", "z"),
            minSteps = 1,
        )
    }

    private companion object {
        val DEFAULT_FORBIDDEN = setOf(
            "LINT_SHALLOW_BLACKBOX",
            "LINT_SIGN_ARTIFACT",
            "LINT_BARE_CALC_LINE",
            "LINT_OPAQUE_CONCLUSION",
            "LINT_LOCALE_LEAK",
            "LINT_PLAINTEXT_LEAK",
        )
        val STRICT_FORBIDDEN = DEFAULT_FORBIDDEN + setOf(
            "LINT_DUPLICATE_STEP_DESC",
        )
    }
}
