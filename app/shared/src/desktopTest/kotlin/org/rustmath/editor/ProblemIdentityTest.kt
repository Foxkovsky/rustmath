package org.rustmath.editor

import kotlinx.serialization.json.jsonObject
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.headless.StrictKeyboardSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.RowNode
import org.rustmath.model.FfiJson
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ProblemIdentityTest {
    @Test
    fun vectorProductsHaveDistinctKeyboardTemplates() {
        val vector = "TAB:FUNCTIONS TAP:MATRIX_2X2 CTRL:REM_ROW TAP:DIGIT_1 CTRL:RIGHT TAP:DIGIT_2 CTRL:ADD_COL TAP:DIGIT_3 CTRL:RIGHT"
        val matrix = "mat({mat_row({1},{2},{3})})"
        for ((index, name) in listOf(2 to "dot", 3 to "cross")) {
            val result = StrictKeyboardSession().executeSequence(
                "TAB:FUNCTIONS LP:MATRIX_2X2:$index $vector FLICK:DECIMAL $vector TAP:RPAREN",
            )
            assertTrue(result.ok, result.error)
            assertEquals("{$name({$matrix},{$matrix})}", result.protocol)
        }
    }

    private fun tree(row: RowNode) = requireNotNull((ProtocolSerializer.validate(row) as InputValidation.Ready).ast)

    @Test
    fun keyboardLatexAndDirectTreesAgreeWithIndependentProblemsAndDomains() {
        fun check(script: String, latex: String, root: String, problem: String, domain: String) {
            val keyboard = HeadlessEditorSession().apply { runScript(script) }.state.root
            val direct = FfiJson.codec.parseToJsonElement("""{"version":1,"root":$root}""").jsonObject
            val results = listOf(tree(keyboard), tree(TextToAstParser.parse(latex)), direct).map {
                NativeSolverClient.solve(SolveRequest("", locale = LocaleDto.EN, editorAst = it))
            }
            for (r in results) {
                assertTrue(r.verify.passed && r.problemDisplay != null, "$script: ${r.error}")
                assertEquals(problem, r.problem, "$script: ${r.domain} ${r.problemDisplay}")
                assertEquals(domain, r.domain, script)
                assertEquals(results.last().problemDisplay, r.problemDisplay)
                assertEquals(results.last().domainSpans, r.domainSpans)
            }
        }
        val square = """{"call":{"name":"pow","args":[{"symbol":"x"},{"number":"2"}]}}"""
        check("- x sq", "-x^{2}", """{"row":[{"sign":"-"},$square]}""", "-x^2", "ℝ")
        check("( - x ) sq", "(-x)^{2}",
            """{"call":{"name":"pow","args":[{"row":[{"sign":"-"},{"symbol":"x"}]},{"number":"2"}]}}""",
            "(-x)^2", "ℝ")
        check("1 / x + 1", """\frac{1}{x+1}""",
            """{"call":{"name":"frac","args":[{"number":"1"},{"row":[{"symbol":"x"},{"sign":"+"},{"number":"1"}]}]}}""",
            "1/(x + 1)", "ℝ; x + 1 != 0")
        check("1 / x -> + 1", """\frac{1}{x}+1""",
            """{"row":[{"call":{"name":"frac","args":[{"number":"1"},{"symbol":"x"}]}},{"sign":"+"},{"number":"1"}]}""",
            "1/x + 1", "ℝ; x != 0")
        check("x / x", """\frac{x}{x}""",
            """{"call":{"name":"frac","args":[{"symbol":"x"},{"symbol":"x"}]}}""",
            "x/x", "ℝ; x != 0")
    }
}
