package org.rustmath.audit

import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CalcLineDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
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

    @Test
    fun linterDetectsDuplicateWordTyposAndFormatterRespectsRuNotation() {
        val dup = SolveResponse(
            ok = true,
            methodId = "linear",
            methodLabel = "Линейное уравнение",
            answer = "4",
            steps = listOf(
                StepCardDto(
                    index = 0,
                    ruleId = "fake",
                    text = "Вычислим выражение",
                    before = "2x = 8",
                    after = "x = 4",
                    titleSpans = listOf(TextSpanDto.Text("Вычислим выражение")),
                    why = TheoryCardDto(
                        ruleId = "fake",
                        explanation = "Это the common factor the common factor ошибка.",
                        formula = "a = b",
                    ),
                ),
            ),
        )
        val codes = StepsAutoLinter.lint(dup, LocaleDto.EN).map { it.code }.toSet()
        assertTrue("LINT_DUPLICATE_WORDS" in codes, "Expected duplicate words lint in $codes")

        val gcdRu = NativeSolverClient.solve(SolveRequest(protocolInput = "{gcd({48},{18})}", locale = LocaleDto.RU))
        assertTrue(gcdRu.ok)
        val md = StepsScreenDumper.dumpMarkdown(gcdRu, LocaleDto.RU, "solve", "{gcd({48},{18})}", emptyList())
        assertTrue(md.contains("НОД"), "Expected RU localized НОД in transcript:\n$md")
    }

    @Test
    fun linterDetectsBlackBoxBareCalcDuplicateDescAndOpaqueConclusion() {
        val bareVal = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "-16"))
        val eqNode = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "x"))
        val opaque = SolveResponse(
            ok = true,
            methodId = "complex_poly_roots",
            methodLabel = "Complex roots",
            answer = "-2i, 2i",
            steps = listOf(
                StepCardDto(
                    index = 0,
                    ruleId = "complex_poly_roots",
                    kind = "conclusion",
                    text = "Find complex roots",
                    before = "x^2 + 4 = 0",
                    after = "x^2 + 4 = 0",
                    beforeDisplay = eqNode,
                    afterDisplay = eqNode,
                    titleSpans = listOf(TextSpanDto.Text("Find complex roots")),
                    summarySpans = listOf(TextSpanDto.Math(eqNode)),
                    detail = StepDetailDto.Calculations(listOf(CalcLineDto(chain = listOf(bareVal)))),
                ),
                StepCardDto(
                    index = 1,
                    ruleId = "complex_poly_roots",
                    kind = "conclusion",
                    text = "Find complex roots",
                    before = "x^2 + 4 = 0",
                    after = "x^2 + 4 = 0",
                    beforeDisplay = eqNode,
                    afterDisplay = eqNode,
                    titleSpans = listOf(TextSpanDto.Text("Find complex roots")),
                    summarySpans = listOf(TextSpanDto.Math(eqNode)),
                ),
            ),
        )
        val codes = StepsAutoLinter.lint(opaque, LocaleDto.EN).map { it.code }.toSet()
        assertTrue("LINT_BARE_CALC_LINE" in codes, "Expected bare calc lint in $codes")
        assertTrue("LINT_DUPLICATE_STEP_DESC" in codes, "Expected duplicate step desc lint in $codes")
        assertTrue("LINT_OPAQUE_CONCLUSION" in codes, "Expected opaque conclusion lint in $codes")

        val shallow = SolveResponse(
            ok = true,
            methodId = "complex_arith",
            methodLabel = "Complex arithmetic",
            answer = "-4",
            steps = listOf(
                StepCardDto(
                    index = 0,
                    ruleId = "complex_arith_eval",
                    kind = "conclusion",
                    text = "Evaluate complex expression",
                    before = "(1 + i)^4",
                    after = "-4",
                    titleSpans = listOf(TextSpanDto.Text("Evaluate complex expression")),
                ),
            ),
        )
        val shallowCodes = StepsAutoLinter.lint(shallow, LocaleDto.EN).map { it.code }.toSet()
        assertTrue("LINT_SHALLOW_BLACKBOX" in shallowCodes, "Expected shallow blackbox lint in $shallowCodes")
    }
}
