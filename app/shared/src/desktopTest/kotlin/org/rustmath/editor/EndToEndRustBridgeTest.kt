package org.rustmath.editor

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.jsonPrimitive
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.RowNode
import org.rustmath.export.LatexDisplayFormatter
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.model.StepDetailDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.extractCandidateVariables

/**
 * End-to-end JVM integration tests driving the real compiled `librustmath_bridge.so`
 * from headless editor scenarios through `math-ffi` (`ffi_parse`, `ffi_solve_json`).
 */
class EndToEndRustBridgeTest {
    @Test
    fun radicalParameterRestrictionsDoNotOfferAnotherTargetPicker() {
        for (locale in listOf(LocaleDto.RU, LocaleDto.EN)) {
            val result = NativeSolverClient.solve(SolveRequest("{v=root2({2gh})}", targetVar = "v", locale = locale))
            val error = requireNotNull(result.error)
            assertEquals(ErrorCodeDto.NEEDS_ASSUMPTION, error.code)
            assertTrue(error.extractCandidateVariables().isEmpty(), error.detail)
            assertTrue(error.message.contains(if (locale == LocaleDto.RU) "корн" else "root"), error.message)
        }
    }

    @Test
    fun bridgeLoadsAndReportsVersion() {
        val ver = NativeSolverClient.version()
        assertTrue(ver.isNotBlank() && ver != "unavailable", "Bridge version: $ver")
    }

    @Test
    fun threeStoryFractionWithCubeRoot_solvesThroughRealRustCore() {
        val s = HeadlessEditorSession()
        // Build ((16 / 2) / 2), then wrap numerator (16 / 2) under cube root -> cbrt(8) / 2 = 1
        s.runScript("16 / 2 -> / 2 up expand expand cbrt")
        val proto = s.toProtocol()
        assertEquals("{frac({root({3},{frac({16},{2})})},{2})}", proto)

        val parsed = NativeSolverClient.parse(proto)
        assertTrue(parsed.ok, "Parse failed: ${parsed.error}")

        val solved = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = LocaleDto.RU))
        assertTrue(solved.ok, "Solve failed: ${solved.error}")
        assertEquals("1", solved.answer)
        assertTrue(solved.verify.passed)
        assertEquals("proved", solved.verify.overallConfidence)
    }

    @Test
    fun endToEndScenariosSolveAndVerifyInRuAndEn() {
        val scenarios = listOf(
            "2 x + 3 = 7" to "2",
            "x sq - 5 x + 6 = 0" to "2, 3",
            "2 / 3 -> + 5 / 6" to "3/2",
            "nroot 4 -> x -> = 2" to "16",
            "x sq - 5 x + 6 < 0" to "x ∈ (2, 3)",
            "x + y + z = 6 sys2 x - y = 0 add_row y - z = 0" to "x = 2, y = 2, z = 2",
        )

        for ((script, expectedAnswer) in scenarios) {
            val s = HeadlessEditorSession()
            s.runScript(script)
            val proto = s.toProtocol()

            val parseResp = NativeSolverClient.parse(proto)
            assertTrue(parseResp.ok, "Parse failed for '$script' -> $proto: ${parseResp.error}")

            for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
                val resp = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = locale))
                assertTrue(resp.ok, "Solve failed for '$script' ($locale): ${resp.error}")
                assertEquals(expectedAnswer, resp.answer, "Answer mismatch for '$script' ($locale)")
                assertTrue(resp.verify.passed)
                // Ensure every step and answer parses cleanly for 2D display rendering
                assertTrue(TextToAstParser.parse(resp.answer).size > 0)
                for (step in resp.steps) {
                    assertTrue(TextToAstParser.parse(step.before).size > 0)
                    assertTrue(TextToAstParser.parse(step.after).size > 0)
                }
            }
        }
    }

    @Test
    fun parameterSystemsKeepTheirMatrixAndFreeCoordinateExclusionsAcrossLocales() {
        val line = "1 / x -> + 1 / y -> = 1 sys2 a / x -> + a / y -> = b"
        val tasks = mapOf(
            "a * x + b * y = 2 sys2 x + y = 3" to "system_parameter_minors",
            line to "system_reciprocal_minors",
            "1 / x -> + 1 / y -> = a sys2 1 / x -> - 1 / y -> = b" to "system_reciprocal_minors",
        )
        for ((script, rule) in tasks) {
            val session = HeadlessEditorSession()
            session.runScript(script)
            val protocol = session.toProtocol()
            assertTrue(NativeSolverClient.parse(protocol).ok, "$script -> $protocol")
            val captions = mutableSetOf<String>()
            for (locale in LocaleDto.entries) {
                val response = solveBothWays(session.state.root, locale)
                val (first, split) = response.steps
                assertEquals(rule, first.whyId, protocol)
                assertTrue(rule in response.theoryCards, "$locale $rule")
                assertTrue(captions.add(first.text), "$locale ${first.text}")
                assertEquals(2, first.titleSpans.count { it is TextSpanDto.Math })
                val matrix = first.afterDisplay?.node as DisplayNodeKindDto.Matrix
                assertEquals(2, matrix.augmentedCol)
                assertEquals(listOf(3, 3), matrix.rows.map { it.size })
                assertEquals(matrix, split.beforeDisplay?.node)
                assertEquals(matrix, split.afterDisplay?.node)
                val lines = (first.detail as StepDetailDto.Calculations).lines
                assertEquals(3, lines.size)
                assertTrue(lines.all { it.lhs != null && it.formula != null && it.chain.isNotEmpty() })
                assertTrue(split.detail is StepDetailDto.CaseSplit && response.branches.isNotEmpty())
                if (script == line) {
                    val family = response.branches.single { branch ->
                        branch.steps.any { it.whyId == "system_reciprocal_line" }
                    }
                    val limits = exclusionsOfY(family.domainSpans)
                    assertTrue(limits.containsAll(setOf("0", "1")), "$protocol $limits")
                    assertTrue(exclusionsOfY(response.answerSpans).containsAll(limits))
                }
            }
        }
    }

    private fun solveBothWays(root: RowNode, locale: LocaleDto, target: String? = null): SolveResponse {
        val protocol = ProtocolSerializer.serialize(root)
        val ready = ProtocolSerializer.validate(root) as InputValidation.Ready
        val request = SolveRequest(protocol, targetVar = target, locale = locale)
        val wire = NativeSolverClient.solve(request)
        val ast = NativeSolverClient.solve(request.copy(protocolInput = "", editorAst = ready.ast))
        for (result in listOf(wire, ast)) {
            assertTrue(result.ok && result.verify.passed, "$protocol ($locale) ${result.error}")
        }
        assertEquals(wire.methodId, ast.methodId, protocol)
        assertEquals(wire.answer, ast.answer, protocol)
        assertEquals(wire.answerSpans, ast.answerSpans, protocol)
        assertEquals(wire.steps, ast.steps, protocol)
        assertEquals(wire.branches, ast.branches, protocol)
        return ast
    }

    @Test
    fun aPastedUniversalConditionKeepsItsQuantifierAndItsParameter() {
        val expressions = mapOf(
            """\left|3\sin^2 x + 2a\sin x\cos x + \cos^2 x + a\right| \le 3,\ \forall x""" to "a",
            """f(x)=(c-12)x^3+3(c-12)x^2+6x+7,\quad \frac{d}{dx}\left((c-12)x^3+3(c-12)x^2+6x+7\right)\ge 0,\quad \forall x\in\mathbb{R}""" to "c",
        )
        for ((input, variable) in expressions) {
            val root = MathEditorEngine.reduce(EditorState.EMPTY, EditorCommand.PasteText(input)).root
            for (locale in LocaleDto.entries) {
                val result = solveBothWays(root, locale)
                val math = LatexDisplayFormatter.node(requireNotNull(result.problemDisplay), locale)
                assertTrue("\\forall" in math && "eval_where" !in math, math)
                assertTrue(variable in result.answer, result.answer)
                if (variable == "a") {
                    assertTrue("-12/5" in result.answer && "0" in result.answer, result.answer)
                } else {
                    assertTrue("\\forall x \\in \\mathbb{R}" in math, math)
                    assertTrue("f\\left(x\\right)" in math, math)
                    assertTrue("12" in result.answer && "14" in result.answer, result.answer)
                }
            }
        }
    }

    @Test
    fun aFunctionSymbolNeverBecomesACoefficientDividedByItsArgument() {
        val definition = """f(x)=x^3+6x^2-3x+3,\quad x\in\left(-5,\frac{1}{5}\right)"""
        val root = MathEditorEngine.reduce(EditorState.EMPTY, EditorCommand.PasteText(definition)).root
        val ready = ProtocolSerializer.validate(root) as InputValidation.Ready
        assertTrue("function({f},{x})" in ready.protocol, ready.protocol)
        val protocol = SolveRequest(ready.protocol, locale = LocaleDto.EN)
        for (request in listOf(protocol, protocol.copy(protocolInput = "", editorAst = ready.ast))) {
            val result = NativeSolverClient.solve(request)
            // f(0) = 3. Treating the left-hand side as f times x wrongly rules out this point.
            assertTrue(!result.ok || "no solution" !in result.answer, result.answer)
        }
        val atZero = TextToAstParser.parse("""f(0),\ f(x)=x^3+6x^2-3x+3""")
        assertEquals("3", solveBothWays(atZero, LocaleDto.EN).answer)
        val evaluation = """f(2),\ f(x)=\frac{x}{5}+\frac{3}{x}+\frac{1}{10}"""
        val expr = MathEditorEngine.reduce(EditorState.EMPTY, EditorCommand.PasteText(evaluation)).root
        val wire = ProtocolSerializer.serialize(expr)
        assertTrue("function({f},{x})" in wire && "function({f},{2})" in wire, wire)
        val result = solveBothWays(expr, LocaleDto.EN)
        assertEquals("2", result.answer)
    }

    @Test
    fun aPastedIntegerImageShowsTheRangeAndNumberOfTerms() {
        val input = """\sum_{y\in\mathbb{Z}\cap\left\{\frac{x}{\sqrt{5}}-\frac{x^2}{20}+6\mid x\in[2,12]\right\}} y"""
        val root = MathEditorEngine.reduce(EditorState.EMPTY, EditorCommand.PasteText(input)).root
        for (locale in LocaleDto.entries) {
            val result = solveBothWays(root, locale)
            assertEquals("18", result.answer)
            val (image, integers, sum) = result.steps
            assertEquals("nt_quad_image", image.whyId)
            assertEquals("nt_integer_endpoints", integers.whyId)
            assertEquals("nt_range_sum", sum.whyId)
            assertEquals(2, image.titleSpans.count { it is TextSpanDto.Math })
            assertEquals(3, integers.titleSpans.count { it is TextSpanDto.Math })
            for (node in listOf(result.problemDisplay, image.afterDisplay)) {
                val math = LatexDisplayFormatter.node(requireNotNull(node), locale)
                assertTrue("\\sum" in math && "\\cap" in math && "\\mathbb{Z}" in math, math)
                assertTrue("sum_cond" !in math && "set_in" !in math, math)
            }
        }
    }

    @Test
    fun theEditorPreservesTheOrderAndTheEqualityCasesOfRayIntersections() {
        val inputs = mapOf(
            """\begin{cases} ax - 1 < 0 \\ x > 4a \end{cases}""" to listOf("lower", "lower", "between", "empty"),
            """\begin{cases} ax > -1 \\ x + a > 0 \end{cases}""" to listOf("empty", "between", "lower", "lower"),
        )
        for ((input, roles) in inputs) {
            val root = MathEditorEngine.reduce(EditorState.EMPTY, EditorCommand.PasteText(input)).root
            for (locale in LocaleDto.entries) {
                val result = solveBothWays(root, locale, "x")
                assertEquals("ineq_rays_split", result.steps.single().whyId)
                assertEquals(roles.map { "ineq_rays_$it" }, result.branches.map { it.steps.single().whyId })
            }
        }
    }

    private fun exclusionsOfY(spans: List<TextSpanDto>): Set<String> =
        spans.filterIsInstance<TextSpanDto.Math>().mapNotNull { math ->
            val rel = math.display.node as? DisplayNodeKindDto.Rel ?: return@mapNotNull null
            val lhs = rel.left.node as? DisplayNodeKindDto.Atom
            if (rel.op != RelOpDto.NEQ || lhs?.text != "y") return@mapNotNull null
            (rel.right.node as? DisplayNodeKindDto.Atom)?.text
        }.toSet()

    @Test
    fun needsAssumptionCandidateExtractionResolvesParametricInequality() {
        val s = HeadlessEditorSession()
        s.runScript("x sq > a")
        val proto = s.toProtocol()

        val initial = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = LocaleDto.RU))
        assertEquals(ErrorCodeDto.NEEDS_ASSUMPTION, initial.error?.code)
        val candidates = initial.error!!.extractCandidateVariables()
        assertTrue("x" in candidates && "a" in candidates, "Candidates: $candidates")

        val resolved = NativeSolverClient.solve(
            SolveRequest(protocolInput = proto, targetVar = "x", locale = LocaleDto.RU),
        )
        assertTrue(resolved.ok)
        assertTrue(resolved.verify.passed)
        assertTrue(resolved.answer.startsWith("если "))
    }

    @Test
    fun separatedIntegralOdePasteSolvesAndVerifiesEndToEnd() {
        val parsedAst = TextToAstParser.parse("""\int dy/y = \int (x^2+e^x) dx""")
        val proto = ProtocolSerializer.serialize(parsedAst)
        assertEquals("{integral({frac({1},{y})},{y})=integral({x^2+\\e^x},{x})}", proto)

        val parseResp = NativeSolverClient.parse(proto)
        assertTrue(parseResp.ok, "Parse failed: ${parseResp.error}")

        for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
            val solved = NativeSolverClient.solve(SolveRequest(protocolInput = proto, locale = locale))
            assertTrue(solved.ok, "Solve failed ($locale): ${solved.error}")
            assertTrue(solved.verify.passed, "Verification failed ($locale)")
            assertEquals("proved", solved.verify.overallConfidence)
            assertTrue(solved.answer.contains("C1"), "Unexpected ODE answer ($locale): ${solved.answer}")
            assertTrue(solved.steps.size >= 3, "Expected >=3 steps ($locale), got ${solved.steps.size}")
        }
    }

    @Test
    fun inputs144CorpusParsesThroughDisplayParserAndNativeBridge() {
        val corpusPath = System.getProperty("rustmath.corpus.path")
        val file = if (!corpusPath.isNullOrBlank()) File(corpusPath) else File("../crates/math-core/tests/fixtures/inputs_144.json")
        assertTrue(file.isFile, "Missing inputs_144.json at ${file.absolutePath}")

        val entries = SolverJson.codec.decodeFromString<JsonArray>(file.readText())
        assertEquals(144, entries.size)

        var parsedCount = 0
        for (item in entries) {
            val obj = item as JsonObject
            val proto = obj["proto"]!!.jsonPrimitive.content
            // 1. Native Rust bridge parses every entry cleanly
            val rustParsed = NativeSolverClient.parse(proto)
            assertTrue(rustParsed.ok, "Rust failed on $proto: ${rustParsed.error}")
            // 2. Our 2D AST parser parses every entry without throwing and produces a non-empty tree
            val ast = TextToAstParser.parse(proto)
            assertTrue(ast.size > 0, "Empty AST for $proto")
            // 3. Re-serializing produces a non-empty string without throwing
            assertTrue(ProtocolSerializer.serialize(ast).isNotEmpty())
            parsedCount++
        }
        assertEquals(144, parsedCount)
    }

    @Test
    fun fuzzUserKeyboardSessionsFeedRealRustParserWithoutPanics() {
        val rng = kotlin.random.Random(seed = 0xCAFEBABEL)
        val keys = listOf(
            "1", "2", "3", "x", "y", "+", "-", "*", "=", "<",
            "/", "sqrt", "cbrt", "sq", "^", "(", ")", "abs", "ln",
            "<-", "->", "up", "down", "expand", "shrink", "slurp", "unwrap",
            "swap_frac", "to_cbrt", "bs", "undo", "redo",
        )
        var readyVerifiedByRust = 0
        repeat(400) {
            val s = HeadlessEditorSession()
            repeat(20 + rng.nextInt(15)) {
                s.runScript(keys[rng.nextInt(keys.size)])
                val v = s.validation()
                if (v is org.rustmath.editor.model.InputValidation.Ready) {
                    val parsed = NativeSolverClient.parse(v.protocol)
                    // Must never panic or fail JSON decoding; track genuinely valid Rust-parsed inputs
                    if (parsed.ok) readyVerifiedByRust++
                }
            }
        }
        assertTrue(readyVerifiedByRust > 200, "Expected >200 Rust-verified fuzz states, got $readyVerifiedByRust")
    }

    @Test
    fun jniLiveParseAndSolveLatencyWithinBudget() {
        // Warm up JIT + Rust lazy catalogs
        repeat(5) {
            NativeSolverClient.parse("{x^2-5x+6=0}")
            NativeSolverClient.solve(SolveRequest("{x^2-5x+6=0}", locale = LocaleDto.RU))
        }

        val parseStart = System.nanoTime()
        repeat(100) {
            val r = NativeSolverClient.parse("{frac({root({3},{frac({a+b},{c})})},{d})}")
            assertTrue(r.ok)
        }
        val parseAvgMs = (System.nanoTime() - parseStart) / 1_000_000.0 / 100.0

        val solveStart = System.nanoTime()
        repeat(50) {
            val r = NativeSolverClient.solve(SolveRequest("{x^2-5x+6=0}", locale = LocaleDto.RU))
            assertTrue(r.ok)
        }
        val solveAvgMs = (System.nanoTime() - solveStart) / 1_000_000.0 / 50.0

        println("JNI avg latency -> parse: ${"%.3f".format(parseAvgMs)} ms, solve(quadratic): ${"%.3f".format(solveAvgMs)} ms")
        assertTrue(parseAvgMs < 20.0, "parse avg too slow: $parseAvgMs ms")
        assertTrue(solveAvgMs < 20.0, "solve avg too slow: $solveAvgMs ms")
    }
}
