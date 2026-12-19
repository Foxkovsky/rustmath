package org.rustmath.audit

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.material3.MaterialTheme
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.unit.Density
import kotlinx.serialization.Serializable
import kotlinx.serialization.encodeToString
import kotlinx.serialization.json.Json
import org.jetbrains.skia.EncodedImageFormat
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.headless.StrictKeyboardMetrics
import org.rustmath.editor.headless.StrictKeyboardSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.state.StepDetailLevel
import org.rustmath.ui.ProvideAppLocale
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import java.io.File
import kotlin.system.exitProcess

@Serializable
data class BankCase(
    val id: String,
    val wave: Int = 0,
    val domain: String = "",
    val tier: String = "standard",
    val latex: String,
    val expected_proto: String? = null,
    val actions: String? = null,
    val action: String = "solve",
    val method: String? = null,
    val target_var: String? = null,
    val allow_complex: Boolean = false,
    val mixed_answers: Boolean = false,
    val notes: String = "",
)

@Serializable
data class PasteProbeOutput(
    val input: String,
    val protocol: String,
    val parse_ok: Boolean,
    val solve_ok: Boolean,
    val canonical_display: String? = null,
    val answer: String = "",
    val method_id: String = "",
    val step_count: Int = 0,
    val error_code: String? = null,
    val error_message: String? = null,
)

@Serializable
data class KeyboardProbeOutput(
    val ok: Boolean,
    val error: String? = null,
    val protocol: String,
    val expected_proto: String? = null,
    val protocol_match: Boolean,
    val semantic_match: Boolean? = null,
    val debug_tree: String,
    val active_tab: String,
    val total_actions: Int,
    val taps: Int,
    val flicks: Int,
    val long_presses: Int,
    val tab_switches: Int,
    val arrow_moves: Int,
    val backspaces: Int,
    val direct_slot_taps: Int,
)

@Serializable
data class BatchCaseResult(
    val id: String,
    val locale: String,
    val domain: String,
    val tier: String,
    val latex: String,
    val protocol: String,
    val parse_ok: Boolean,
    val solve_ok: Boolean,
    val answer: String,
    val method_id: String,
    val step_count: Int,
    val error_code: String? = null,
    val lint_count: Int,
    val lints: List<LintFinding>,
    val png_triggers: List<String>,
    val png_path: String? = null,
    val transcript_path: String,
    val verified: Boolean,
    val keyboard: KeyboardProbeOutput?,
    val prose: Map<String, String> = emptyMap(),
)

/**
 * Fast standalone JVM runner for paste verification, strict physical-keyboard simulation,
 * faithful StepsScreen transcript dumping, automated contract linting, and conditional Skia PNG capture.
 */
object HeadlessAuditCli {
    private val json = Json {
        ignoreUnknownKeys = true
        encodeDefaults = true
        prettyPrint = true
    }

    @JvmStatic
    fun main(args: Array<String>) {
        val opts = parseArgs(args)
        when (val mode = opts["mode"] ?: "") {
            "paste" -> runPaste(opts)
            "keyboard" -> runKeyboard(opts)
            "layout" -> println(StrictKeyboardSession.describeLayout(parseLocale(opts["locale"])))
            "dump" -> runDump(opts)
            "batch" -> runBatch(opts)
            else -> {
                System.err.println("Usage: HeadlessAuditCli --mode <paste|keyboard|layout|dump|batch> [options]")
                exitProcess(2)
            }
        }
    }

    private fun runPaste(opts: Map<String, String>) {
        val input = opts["input"] ?: error("--input is required")
        val locale = parseLocale(opts["locale"])
        val ast = TextToAstParser.parse(input)
        val proto = ProtocolSerializer.serialize(ast)
        val parsed = NativeSolverClient.parse(proto)
        val req = buildRequest(proto, locale, opts["action"] ?: "solve", opts["method"], opts["target-var"], opts["allow-complex"] == "true", opts["mixed-answers"] == "true")
        val resp = NativeSolverClient.solve(req)
        val out = PasteProbeOutput(
            input = input,
            protocol = proto,
            parse_ok = parsed.ok,
            solve_ok = resp.ok,
            canonical_display = parsed.canonicalDisplay,
            answer = resp.answer,
            method_id = resp.methodId,
            step_count = resp.steps.size,
            error_code = resp.error?.code?.name,
            error_message = resp.error?.message,
        )
        println(json.encodeToString(out))
    }

    private fun runKeyboard(opts: Map<String, String>) {
        val actions = opts["actions"] ?: error("--actions is required")
        val locale = parseLocale(opts["locale"])
        val expected = opts["expected-proto"]
        println(json.encodeToString(checkKeyboard(actions, locale, expected = expected)))
    }

    private fun checkKeyboard(
        actions: String,
        locale: LocaleDto,
        request: SolveRequest? = null,
        reference: SolveResponse? = null,
        expected: String? = null,
    ): KeyboardProbeOutput {
        val session = StrictKeyboardSession(locale)
        val res = session.executeSequence(actions)
        val match = expected == null || res.protocol == expected
        val input = res.validation as? InputValidation.Ready
        val semantic = if (request != null && reference != null) {
            val actual = NativeSolverClient.solve(request.copy(editorAst = input?.ast))
            when {
                !res.ok || input?.ast == null || actual.ok != reference.ok -> false
                !reference.ok -> request.editorAst == input.ast && reference.error != null &&
                    reference.error == actual.error
                else -> reference.verify.passed && actual.verify.passed &&
                    reference.problemDisplay != null && reference.problemDisplay == actual.problemDisplay &&
                    reference.domain == actual.domain && reference.domainSpans == actual.domainSpans &&
                    reference.answer == actual.answer
            }
        } else null
        return KeyboardProbeOutput(
            ok = res.ok,
            error = res.error,
            protocol = res.protocol,
            expected_proto = expected,
            protocol_match = match,
            semantic_match = semantic,
            debug_tree = res.debugTree,
            active_tab = res.activeTab.name,
            total_actions = res.metrics.totalActions,
            taps = res.metrics.taps,
            flicks = res.metrics.flicks,
            long_presses = res.metrics.longPresses,
            tab_switches = res.metrics.tabSwitches,
            arrow_moves = res.metrics.arrowMoves,
            backspaces = res.metrics.backspaces,
            direct_slot_taps = res.metrics.directSlotTaps,
        )
    }

    private fun runDump(opts: Map<String, String>) {
        val proto = opts["protocol"] ?: run {
            val latex = opts["input"] ?: error("--protocol or --input is required")
            ProtocolSerializer.serialize(TextToAstParser.parse(latex))
        }
        val locale = parseLocale(opts["locale"])
        val action = opts["action"] ?: "solve"
        val req = buildRequest(proto, locale, action, opts["method"], opts["target-var"], opts["allow-complex"] == "true", opts["mixed-answers"] == "true")
        val resp = NativeSolverClient.solve(req)
        val lints = StepsAutoLinter.lint(resp, locale)
        val md = StepsScreenDumper.dumpMarkdown(resp, locale, action, proto, lints)
        opts["out-md"]?.let { File(it).apply { parentFile?.mkdirs() }.writeText(md) } ?: println(md)
        opts["out-png"]?.let { path ->
            if (resp.ok) renderStepsPng(resp, locale, File(path))
        }
    }

    private fun runBatch(opts: Map<String, String>) {
        val bankFile = File(opts["bank"] ?: error("--bank is required"))
        val outDir = File(opts["out-dir"] ?: error("--out-dir is required")).apply { mkdirs() }
        val waveFilter = opts["wave"]?.toIntOrNull()
        val renderPngs = opts["render-pngs"] != "false"
        val locales = batchLocales(opts["locales"])

        val cases = bankFile.readLines()
            .map { it.trim() }
            .filter { it.isNotEmpty() && !it.startsWith("#") }
            .map { json.decodeFromString<BankCase>(it) }
            .filter { waveFilter == null || it.wave == waveFilter }

        val transcriptsDir = File(outDir, "transcripts").apply { mkdirs() }
        val pngDir = File(outDir, "png").apply { mkdirs() }
        val results = mutableListOf<BatchCaseResult>()

        for (c in cases) {
            val ast = MathEditorEngine.reduce(EditorState.EMPTY, EditorCommand.PasteText(c.latex)).root
            val proto = ProtocolSerializer.serialize(ast)
            val input = ProtocolSerializer.validate(ast) as? InputValidation.Ready
            for (loc in locales) {
                val req = buildRequest("", loc, c.action, c.method, c.target_var, c.allow_complex, c.mixed_answers)
                    .copy(editorAst = input?.ast)
                val resp = if (c.domain == "error-ux" || input == null) checkRecovery(c, loc)
                    else NativeSolverClient.solve(req)
                val keyboard = c.actions?.let { checkKeyboard(it, loc, req, resp, proto) }
                val lints = StepsAutoLinter.lint(resp, loc)
                val md = StepsScreenDumper.dumpMarkdown(resp, loc, c.action, proto, lints)
                val locTag = loc.tag
                val mdFile = File(transcriptsDir, "${c.id}_${locTag}.md")
                mdFile.writeText(md)

                val triggers = if (resp.ok) StepsAutoLinter.shouldRenderPng(resp, lints, c.id) else emptyList()
                var pngPath: String? = null
                if (renderPngs && resp.ok && triggers.isNotEmpty()) {
                    val pngFile = File(pngDir, "${c.id}_${locTag}.png")
                    renderStepsPng(resp, loc, pngFile)
                    pngPath = pngFile.absolutePath
                }

                results.add(
                    BatchCaseResult(
                        id = c.id,
                        locale = locTag,
                        domain = c.domain,
                        tier = c.tier,
                        latex = c.latex,
                        protocol = proto,
                        parse_ok = resp.inputKind != null,
                        solve_ok = resp.ok,
                        answer = resp.answer,
                        method_id = resp.methodId,
                        step_count = resp.steps.size,
                        error_code = resp.error?.code?.name,
                        lint_count = lints.size,
                        lints = lints,
                        png_triggers = triggers,
                        png_path = pngPath,
                        transcript_path = mdFile.absolutePath,
                        verified = resp.verify.passed,
                        keyboard = keyboard,
                        prose = StepsAutoLinter.visibleProse(resp, loc),
                    ),
                )
            }
        }
        val summaryFile = File(outDir, "batch_summary.json")
        summaryFile.writeText(json.encodeToString(results))
        val passed = results.count { it.solve_ok }
        val lintTotal = results.sumOf { it.lint_count }
        val pngTotal = results.count { it.png_path != null }
        println("BATCH DONE: ${results.size} runs (${cases.size} cases x ${locales.size} locales), solve_ok=$passed/${results.size}, lints=$lintTotal, pngs=$pngTotal -> ${summaryFile.absolutePath}")
    }

    private fun renderStepsPng(response: SolveResponse, locale: LocaleDto, outFile: File) {
        outFile.parentFile?.mkdirs()
        val strings = uiStringsFor(locale)
        val scene = ImageComposeScene(width = 824, height = 1800, density = Density(2f)) {
            ProvideAppLocale(locale) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    Box(modifier = Modifier.fillMaxSize().background(MaterialTheme.colorScheme.background)) {
                        StepsScreen(
                            response = response,
                            selectedMethodIndex = 0,
                            strings = strings,
                            onSelectMethod = {},
                            onCopySolution = {},
                            onBack = {},
                            expandAllSubstepsByDefault = true,
                            stepDetailLevel = StepDetailLevel.DETAILED,
                        )
                    }
                }
            }
        }
        try {
            val bytes = scene.render(nanoTime = 0L).encodeToData(EncodedImageFormat.PNG)?.bytes
            if (bytes != null) outFile.writeBytes(bytes)
        } finally {
            scene.close()
        }
    }

    private fun buildRequest(
        protocol: String,
        locale: LocaleDto,
        action: String,
        method: String?,
        targetVar: String?,
        allowComplex: Boolean,
        mixedAnswers: Boolean,
    ): SolveRequest = SolveRequest(
        protocolInput = protocol,
        targetVar = targetVar,
        method = method,
        locale = locale,
        areaMode = action == "area",
        allowComplex = allowComplex,
        analysisMode = when (action) {
            "analyze", "function" -> "function"
            "conic" -> "conic"
            "polar" -> "polar"
            else -> null
        },
        mixedAnswers = mixedAnswers,
    )

    internal fun batchLocales(raw: String?): List<LocaleDto> {
        if (raw == "all") return LocaleDto.entries
        val locales = (raw ?: "ru,en").split(',').map(::parseLocale)
        require(locales.distinct().size == locales.size) { "Duplicate locales: $raw" }
        return locales
    }

    private fun parseLocale(raw: String?): LocaleDto {
        val tag = raw?.trim() ?: return LocaleDto.EN
        return LocaleDto.entries.firstOrNull { it.tag.equals(tag, true) || it.name.equals(tag, true) }
            ?: error("Unknown locale: $raw")
    }


    private fun parseArgs(args: Array<String>): Map<String, String> {
        val map = linkedMapOf<String, String>()
        var i = 0
        while (i < args.size) {
            val a = args[i]
            if (a.startsWith("--")) {
                val key = a.removePrefix("--")
                val value = if (i + 1 < args.size && !args[i + 1].startsWith("--")) {
                    args[++i]
                } else {
                    "true"
                }
                map[key] = value
            }
            i++
        }
        return map
    }
}
