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
        method: String? = null,
        allowComplex: Boolean = false,
        minSteps: Int = 1,
        forbidCodes: Set<String> = DEFAULT_FORBIDDEN,
    ) {
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val resp = NativeSolverClient.solve(
                SolveRequest(
                    protocolInput = input,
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
