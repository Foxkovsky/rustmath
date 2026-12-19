package org.rustmath.audit

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.export.LatexDisplayFormatter
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest

class VerifiedWalkthroughTest {
    @Test
    fun crossProductExplainsTheOrientedMinorsRatherThanTheNorm() {
        val input = "{cross({mat({mat_row({1},{2},{3})})},{mat({mat_row({4},{5},{6})})})}"
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val result = NativeSolverClient.solve(SolveRequest(input, locale = locale))
            assertTrue(result.verify.passed)
            assertEquals("vector_cross_expand", result.steps.last().whyId)
            assertTrue("vector_cross_expand" in result.theoryCards)
            assertTrue(result.steps.size >= 2)
            assertTrue(StepsAutoLinter.lint(result, locale).isEmpty())
        }
    }

    @Test
    fun polynomialCancellationShowsTheIntermediateTermsInBothLanguages() {
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val result = NativeSolverClient.solve(SolveRequest("{(4x+3)^2-(4x-3)^2}", locale = locale))
            assertTrue(result.verify.passed && result.answer == "48x")
            val expansion = result.steps.first()
            assertTrue(expansion.ruleId == "poly_expand" && expansion.after.contains("x^2"), "$locale: $expansion")
            assertEquals(
                LatexDisplayFormatter.node(assertNotNull(expansion.afterDisplay)),
                LatexDisplayFormatter.node(assertNotNull(result.steps[1].beforeDisplay)),
            )
            assertTrue(result.steps[1].text.contains(if (locale == LocaleDto.RU) "подобные" else "like terms"))
            assertTrue(StepsAutoLinter.lint(result, locale).isEmpty())
            val shortcut = result.copy(steps = listOf(expansion.copy(
                ruleId = "kernel_eval_exact_arith",
                after = result.answer,
                afterDisplay = result.steps.last().afterDisplay,
            )))
            assertTrue(StepsAutoLinter.lint(shortcut, locale).any { it.code == "LINT_SHALLOW_BLACKBOX" })
        }
    }

    private fun checkWalkthrough(input: String, target: String? = null) {
        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val response = NativeSolverClient.solve(SolveRequest(input, targetVar = target, locale = locale))
            assertTrue(response.ok && response.verify.passed && response.steps.isNotEmpty(), "$input: ${response.error}")
            val findings = StepsAutoLinter.lint(response, locale)
            assertTrue(findings.isEmpty(), "$locale $input: $findings")
        }
    }

    @Test
    fun isolateParameter() {
        checkWalkthrough("{3x^2-2x+a=0}", "a")
        checkWalkthrough("{x^2-4x+a=0}", "a")
    }

    @Test
    fun differentiateConstantSum() {
        checkWalkthrough("{derivation_diff({t},{x^2-2y^2+z^3})}")
    }

    @Test
    fun scaledDefiniteIntegrals() {
        checkWalkthrough("""{2\pi integral_def({1},{2},{x*frac({1},{x^2})},{x})}""")
        checkWalkthrough("""{\pi integral_def({0},{\infty},{\e^(-4x)},{x})}""")
        checkWalkthrough("""{\pi integral_def({1},{\infty},{(frac({9},{x}))^2},{x})}""")
    }

    @Test
    fun absoluteQuadratics() {
        checkWalkthrough("{x^2+2 abs({x})-1=0}")
        checkWalkthrough("{x^2-4 abs({x})+1=0}")
    }

    @Test
    fun determinantExpansion() {
        checkWalkthrough("{det({mat({mat_row({x},{x+1},{x+2})},{mat_row({x+3},{x+4},{x+5})},{mat_row({x+6},{x+7},{x+8})})})=0}")
    }

    @Test
    fun nestedSquareFactors() {
        checkWalkthrough("{5 root({3},{6 root2({32})})-3 root({3},{9 root2({162})})-11 root({6},{18+2 root({3},{75 root2({50})})})}")
    }

    @Test
    fun resonantForcing() {
        checkWalkthrough("{derivation2_prime({y})+4y=(cos({x}))^2}")
        checkWalkthrough("""{derivation2_prime({y})-4*derivation_prime({y})+13y=\e^(2x) (x^2 cos({3x})-x sin({3x}))}""")
    }

    @Test
    fun separateExponentials() {
        checkWalkthrough("""{(1+x) \e^(3y)*derivation_prime({y})=1}""")
    }
}
