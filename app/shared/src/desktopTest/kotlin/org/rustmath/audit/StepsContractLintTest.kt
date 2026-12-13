package org.rustmath.audit

import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import kotlin.test.Test
import kotlin.test.assertTrue

class StepsContractLintTest {
    @Test
    fun dumperProducesStructuredTranscriptInEnAndRu() {
        for (loc in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val resp = NativeSolverClient.solve(SolveRequest(protocolInput = "{2x+3=7}", locale = loc))
            assertTrue(resp.ok)
            val lints = StepsAutoLinter.lint(resp, loc)
            val md = StepsScreenDumper.dumpMarkdown(resp, loc, "solve", "{2x+3=7}", lints)
            assertTrue(md.contains("# StepsScreen Transcript"))
            assertTrue(md.contains("## Vertical Spine"))
            assertTrue(md.contains("## Expanded Walkthrough"))
            assertTrue(md.contains("## Solution Footer"))
            assertTrue(lints.none { it.severity == "P1" }, "Unexpected P1 lints in $loc: $lints")
        }
    }

    @Test
    fun linterDetectsPlaintextLocaleAndDeadWhyDefects() {
        val bad = SolveResponse(
            ok = true,
            methodId = "linear",
            methodLabel = "Linear equation",
            answer = "x = 2",
            steps = listOf(
                StepCardDto(
                    index = 0,
                    ruleId = "fake",
                    text = "Divide both sides by sqrt(2)",
                    before = "2x = 4",
                    after = "2x = 4",
                    titleSpans = listOf(TextSpanDto.Text("Divide both sides by sqrt(2)")),
                    why = TheoryCardDto(ruleId = "fake", explanation = "Divide both sides by sqrt(2)", formula = ""),
                ),
            ),
        )
        val lints = StepsAutoLinter.lint(bad, LocaleDto.RU)
        val codes = lints.map { it.code }.toSet()
        assertTrue("LINT_PLAINTEXT_LEAK" in codes, "Expected plaintext leak in $codes")
        assertTrue("LINT_LOCALE_LEAK" in codes, "Expected locale leak in $codes")
        assertTrue("LINT_NOOP_STEP" in codes, "Expected noop step in $codes")
        assertTrue("LINT_DEAD_WHY" in codes, "Expected dead why in $codes")
        assertTrue("LINT_DISPLAY_FALLBACK" in codes, "Expected display fallback in $codes")
    }
}
