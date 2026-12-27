package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import java.io.File
import kotlin.math.roundToLong
import kotlin.math.sin
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import org.rustmath.bridge.SolverClient
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CriticalPointDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotPointDto
import org.rustmath.model.PlotSegmentDto
import org.rustmath.model.SignChartDto
import org.rustmath.model.SignIntervalDto
import org.rustmath.model.SignValueDto
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.state.BuiltinExamples
import org.rustmath.state.ExampleItem
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.keyboard.MathKeyboard
import org.rustmath.ui.math.FormulaViewport
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.screens.ExamplesSheet
import org.rustmath.ui.screens.InputScreen
import org.rustmath.ui.screens.NumberLineSignChartView
import org.rustmath.ui.screens.SettingsSheet
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.screens.steps.syntheticMultiMethodResponse
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

/** Phone-size scenes with no native solver, live storage, cursor blink or wall clock dependency. */
@OptIn(ExperimentalMaterial3Api::class)
class UiGalleryTest {
    private val quadratic = syntheticMultiMethodResponse().let { sample ->
        val points = (-10..60).map {
            val x = it / 10.0
            PlotPointDto(it * 100_000L, ((x - 2) * (x - 3) * 1_000_000).roundToLong())
        }
        sample.copy(
            editorProtocol = "x^2-5x+6=0",
            problemDisplay = sample.steps.first().beforeDisplay,
            plot = PlotDataDto(
                title = "Equation Graph",
                segments = listOf(PlotSegmentDto(points)),
                yMinMicros = -2_000_000,
                yMaxMicros = 4_000_000,
            ),
        )
    }
    private val graph = PlotDataDto(
        title = "y = sin(x)",
        segments = listOf(PlotSegmentDto((-60..60).map {
            val x = it / 10.0
            PlotPointDto(it * 100_000L, (sin(x) * 1_000_000).roundToLong())
        })),
        yMinMicros = -2_000_000,
        yMaxMicros = 2_000_000,
        markers = listOf(PlotMarkerDto(1_570_796L, 1_000_000L, "(1/2)*pi")),
    )

    @Test
    fun keyScreensInBothThemes() {
        val frames = pair("input", LocaleDto.RU) { strings ->
            InputScreen(controller(LocaleDto.RU, quadratic), strings, {}, {}, {}, {})
        } + pair("steps") { strings ->
            StepsScreen(quadratic, 0, strings, {}, {}, {}, onOpenInEditor = {})
        } + pair("examples", LocaleDto.RU) { strings ->
            ExamplesSheet(LocaleDto.RU, strings, {}, {}, rememberModalBottomSheetState(skipPartiallyExpanded = true))
        } + pair("plot", height = 468) { strings ->
            InteractivePlotCard(graph, strings, modifier = Modifier.padding(12.dp), onCollapse = {})
        }
        val directory = System.getProperty("rustmath.goldens.dir") ?: return
        val report = File(requireNotNull(System.getProperty("rustmath.goldens.report")))
        verifyUiGoldens(frames, File(directory), report)
    }

    @Test
    fun otherPhoneLayoutsInBothThemes() {
        val one = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "1"))
        val hole = EndpointDto.Finite(one, false)
        val chart = SignChartDto(
            variable = "x",
            points = listOf(CriticalPointDto(one, isPole = true)),
            intervals = listOf(
                SignIntervalDto(EndpointDto.NegInf, hole, sign = SignValueDto.ZERO, selected = true),
                SignIntervalDto(hole, EndpointDto.PosInf, sign = SignValueDto.ZERO, selected = true),
            ),
        )
        pair("zero", LocaleDto.RU, width = 320, height = 216, fontScale = 1.4f) { strings ->
            NumberLineSignChartView(chart, strings)
        }
        pair("undefined", LocaleDto.AR, width = 320, height = 216, fontScale = 1.4f) { strings ->
            val left = chart.intervals.first().copy(sign = SignValueDto.UNDEFINED, selected = false)
            val right = chart.intervals.last().copy(sign = SignValueDto.POS)
            NumberLineSignChartView(chart.copy(intervals = listOf(left, right)), strings)
        }
        pair("landscape", LocaleDto.RU, width = 680, height = 272, fontScale = 1.4f) { strings ->
            InputScreen(controller(LocaleDto.RU, quadratic), strings, {}, {}, {}, {})
        }
        pair("functions", LocaleDto.RU, width = 320, height = 336, fontScale = 2f) { strings ->
            MathKeyboard(
                KeyboardTab.FUNCTIONS, LocaleDto.RU, InputValidation.Empty,
                MathEditorEngine.capabilities(EditorState.EMPTY), true, strings,
                onSelectTab = {}, onCommand = {}, onJumpEmptySlot = {}, onEnterAction = {},
            )
        }
        pair("selection", LocaleDto.RU, width = 320, fontScale = 1.4f) { strings ->
            val editor = remember {
                HeadlessEditorSession().apply { runScript("sqrt x + 1 select_slot select_slot") }
            }
            val state = editor.state
            FormulaViewport(
                state.root, state.cursor, state.selection, false, { _, _ -> }, { _, _ -> }, { _, _ -> },
                capabilities = editor.capabilities(), strings = strings, onStructureAction = {},
                modifier = Modifier.padding(16.dp),
            )
        }
        pair("settings", LocaleDto.RU) { strings ->
            SettingsSheet(controller(LocaleDto.RU), strings, {}, rememberModalBottomSheetState(skipPartiallyExpanded = true))
        }
        val error = SolveResponse(error = SolveErrorDto(ErrorCodeDto.OUT_OF_SCOPE, "This problem is outside the supported scope"))
        pair("error", width = 320, height = 928, fontScale = 1.4f) { strings ->
            InputScreen(controller(LocaleDto.EN, error), strings, {}, {}, {}, {})
        }
        pair("rtl", LocaleDto.AR, width = 320, height = 928, fontScale = 1.4f) { strings ->
            InputScreen(controller(LocaleDto.AR, quadratic), strings, {}, {}, {}, {})
        }
    }

    internal fun pair(
        name: String,
        locale: LocaleDto = LocaleDto.EN,
        width: Int = 384,
        height: Int = 828,
        fontScale: Float = 1f,
        content: @Composable (UiStrings) -> Unit,
    ): Map<String, ByteArray> {
        val strings = uiStringsFor(locale)
        val frames = listOf(ThemeMode.LIGHT, ThemeMode.DARK).map { theme ->
            val scene = ImageComposeScene(width, height, Density(1f, fontScale)) {
                RustMathTheme(theme) {
                    ProvideAppLocale(locale) {
                        ProvideFluidMotion(userMotionScale = 0f) {
                            Box(Modifier.fillMaxSize().background(MaterialTheme.colorScheme.background)) { content(strings) }
                        }
                    }
                }
            }
            val bytes = try {
                repeat(9) {
                    Snapshot.sendApplyNotifications()
                    scene.render(nanoTime = it * 16_000_000L).close()
                }
                scene.render(nanoTime = 144_000_000L).use { it.encodeToData()!!.use { data -> data.bytes } }
            } finally {
                scene.close()
            }
            val id = "phone_${name}_${theme.name.lowercase()}"
            assertTrue(bytes.size > 4000, "Empty frame for $id")
            System.getProperty("rustmath.gallery.outDir")?.let { dir ->
                File(dir).mkdirs()
                File(dir, "$id.png").writeBytes(bytes)
            }
            id to bytes
        }
        assertFalse(frames.first().second.contentEquals(frames.last().second), "No theme change in $name")
        return frames.toMap()
    }

    @Composable
    private fun controller(locale: LocaleDto, response: SolveResponse? = null): RustMathController {
        val scope = rememberCoroutineScope()
        return remember(locale, response, scope) {
            val fixture = object : SolverClient, StateStorage {
                override fun readText(key: String) = null
                override fun writeText(key: String, value: String) = Unit
                override fun version() = "4.2.0"
                override fun parse(protocolInput: String) = ParseResponse(ok = true)
                override fun solve(request: SolveRequest) = requireNotNull(response)
            }
            RustMathController(scope, fixture, storage = fixture, systemLocale = locale) { request ->
                fixture.parse(request.protocolInput) to fixture.solve(request)
            }.apply {
                when (response?.ok) {
                    true -> loadExample(BuiltinExamples.all.first())
                    false -> loadExample(ExampleItem({ "Finite sum" }, "{sigma_def({i},{n},{5},{i})}"))
                    null -> Unit
                }
            }
        }
    }
}
