package org.rustmath.ui.screens.steps

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.Composable
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import java.io.File
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.CalcLineDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.StackDelimDto
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.state.HistoryEntry
import org.rustmath.ui.ProvideAppLocale
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.screens.LiveResultCard
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

/**
 * Headless Skia render and live native-bridge visual regression suite for the vertical
 * Material 3 steps experience across themes, locales, states, and drill-down overlays.
 */
class VerticalStepsRenderTest {
    private val galleryDir: File? = (System.getProperty("rustmath.gallery.outDir")
        ?: System.getenv("RUSTMATH_GALLERY_OUT_DIR"))
        ?.takeIf { it.isNotBlank() }
        ?.let { File(it).apply { mkdirs() } }

    private fun renderPng(
        name: String,
        width: Int = 824,
        height: Int = 1600,
        theme: ThemeMode = ThemeMode.LIGHT,
        content: @Composable () -> Unit,
    ): ByteArray {
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = width, height = height, density = Density(2f)) {
            RustMathTheme(themeMode = theme) {
                Box(
                    modifier = Modifier
                        .fillMaxSize()
                        .background(MaterialTheme.colorScheme.background)
                        .onGloballyPositioned { measured = it.size },
                ) {
                    content()
                }
            }
        }
        val bytes = try {
            val image = scene.render(nanoTime = 0L)
            assertTrue(image.width > 0 && image.height > 0, "Skia render failed for $name")
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Scene did not lay out for $name")
        assertTrue(bytes.size > 3_000, "Rendered PNG unexpectedly tiny for $name (${bytes.size} bytes)")
        galleryDir?.let { File(it, "$name.png").writeBytes(bytes) }
        return bytes
    }

    @Test
    fun problemHeaderDistinguishesGroupingAndSignWithoutReadingLegacyText() {
        val response = syntheticMultiMethodResponse()
        fun render(node: DisplayNodeDto, text: String = "") = renderPng("problem_header", height = 640) {
            StepsScreen(response.copy(problem = text, problemDisplay = node), 0, uiStringsFor(LocaleDto.EN), {}, {}, {})
        }
        fun problem(text: String) = requireNotNull(NativeSolverClient.solve(SolveRequest(text)).problemDisplay)
        val negative = problem("{-x^2}")
        val squared = problem("{(-x)^2}")
        assertTrue(render(negative).contentEquals(render(negative, "wrong problem")))
        assertFalse(render(negative).contentEquals(render(squared)))
        val ratio = NativeSolverClient.solve(SolveRequest("{x/x}", locale = LocaleDto.EN))
        fun header(r: SolveResponse) = renderPng("problem_domain", height = 560) {
            StepsScreen(r, 0, uiStringsFor(LocaleDto.EN), {}, {}, {})
        }
        assertTrue(ratio.domainSpans.isNotEmpty())
        assertFalse(header(ratio).contentEquals(header(ratio.copy(domainSpans = emptyList(), domain = ""))))
    }

    @Test
    fun wrappedPolynomialQuotientIsVisibleInsideTheStep() {
        val response = NativeSolverClient.solve(SolveRequest("{x^3-6x^2+11x-6=0}", locale = LocaleDto.EN))
        val step = response.steps.first()
        val lines = (step.detail as StepDetailDto.Calculations).lines
        val last = lines.last()
        val rhs = last.chain.last()
        val product = rhs.node as DisplayNodeKindDto.Mul
        val swapped = rhs.copy(node = product.copy(factors = product.factors.reversed()))
        fun render(term: DisplayNodeDto, name: String) = renderPng(name, height = 1800) {
            val line = last.copy(chain = last.chain.dropLast(1) + term)
            val modified = step.copy(detail = StepDetailDto.Calculations(lines.dropLast(1) + line))
            val result = response.copy(steps = listOf(modified) + response.steps.drop(1))
            StepsScreen(result, 0, uiStringsFor(LocaleDto.EN), {}, {}, {}, expandAllSubstepsByDefault = true)
        }
        assertFalse(
            render(rhs, "quotient").contentEquals(render(swapped, "quotient_swapped")),
            "Changing the order of the factors must change the rendered calculation",
        )
    }

    @Test
    fun aPastedFunctionAndItsUniversalConditionRemainVisibleTogether() {
        val input = """f(x)=(c-12)x^3+3(c-12)x^2+6x+7,\quad \frac{d}{dx}\left((c-12)x^3+3(c-12)x^2+6x+7\right)\ge 0,\quad \forall x\in\mathbb{R}"""
        val protocol = ProtocolSerializer.serialize(TextToAstParser.parse(input))
        val response = NativeSolverClient.solve(SolveRequest(protocol, locale = LocaleDto.RU))
        assertTrue(response.ok && response.verify.passed, "$protocol ${response.error}")
        val problem = requireNotNull(response.problemDisplay)
        val rows = (problem.node as DisplayNodeKindDto.Stack).rows
        assertTrue(rows.size == 3)
        val shortened = problem.copy(node = DisplayNodeKindDto.Stack(StackDelimDto.BRACE, rows.dropLast(1)))
        for (theme in listOf(ThemeMode.LIGHT, ThemeMode.DARK)) {
            fun render(suffix: String, result: SolveResponse) = renderPng(
                "universal_${theme.name.lowercase()}$suffix", width = 640, height = 1520, theme = theme,
            ) {
                ProvideAppLocale(LocaleDto.RU) {
                    ProvideFluidMotion(userMotionScale = 0f) {
                        StepsScreen(result, 0, uiStringsFor(LocaleDto.RU), {}, {}, {})
                    }
                }
            }
            assertFalse(render("", response).contentEquals(render("_missing_domain", response.copy(problemDisplay = shortened))))
        }
    }

    @Test
    fun parameterSystemsShowAllMinorsAndKeepTheFreeDomainVisible() {
        val direct = "{system({a*x+b*y=2},{x+y=3})}"
        val reciprocal = "{system({frac({1},{x})+frac({1},{y})=1},{frac({a},{x})+frac({a},{y})=b})}"
        for ((key, input) in mapOf("direct" to direct, "reciprocal" to reciprocal)) {
            for (locale in listOf(LocaleDto.RU, LocaleDto.AR)) {
                val result = NativeSolverClient.solve(SolveRequest(input, locale = locale))
                assertTrue(result.ok && result.verify.passed, "$input ${result.error}")
                val strings = uiStringsFor(locale)
                val first = result.steps.first()
                val calculations = first.detail as StepDetailDto.Calculations
                val split = result.steps[1].detail as StepDetailDto.CaseSplit
                for (theme in listOf(ThemeMode.LIGHT, ThemeMode.DARK)) {
                    val name = "system_${key}_${locale.tag}_${theme.name.lowercase()}"
                    fun screen(suffix: String, content: @Composable () -> Unit) =
                        renderPng(name + suffix, width = 640, height = 2400, theme = theme) {
                            ProvideAppLocale(locale) {
                                ProvideFluidMotion(userMotionScale = 0f, content = content)
                            }
                        }
                    fun solveView(suffix: String, response: SolveResponse) = screen(suffix) {
                        StepsScreen(response, 0, strings, {}, {}, {}, expandAllSubstepsByDefault = true)
                    }
                    val full = solveView("", result)
                    val altered = first.copy(detail = calculations.copy(lines = calculations.lines.dropLast(1)))
                    val fewer = result.copy(steps = listOf(altered) + result.steps.drop(1))
                    assertFalse(full.contentEquals(solveView("_missing_minor", fewer)), "$name last determinant")
                    fun cases(suffix: String, response: SolveResponse) = screen(suffix) {
                        CaseSplitDrilldownContent(split, response.branches, response.theoryCards, strings, {}, {})
                    }
                    val branches = cases("_cases", result)
                    if (input == reciprocal) {
                        val missing = result.branches.map { it.copy(domain = "", domainSpans = emptyList()) }
                        val incomplete = cases("_missing_domain", result.copy(branches = missing))
                        assertFalse(branches.contentEquals(incomplete), "$name free coordinate domain")
                    }
                }
            }
        }
    }

    @Test
    fun guidedStepsScreenRendersAcrossThemesLocalesAndExpandModes() {
        val response = syntheticMultiMethodResponse()
        val lightEn = renderPng("steps_guided_light_en", theme = ThemeMode.LIGHT) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.EN), {}, {}, {})
        }
        val darkEn = renderPng("steps_guided_dark_en", theme = ThemeMode.DARK) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.EN), {}, {}, {})
        }
        val lightRu = renderPng("steps_guided_light_ru", theme = ThemeMode.LIGHT) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.RU), {}, {}, {})
        }
        val expandAllEn = renderPng("steps_expand_all_light_en", theme = ThemeMode.LIGHT) {
            StepsScreen(response, 0, uiStringsFor(LocaleDto.EN), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        assertFalse(lightEn.contentEquals(darkEn), "Light and dark renders must differ")
        assertFalse(lightEn.contentEquals(lightRu), "EN and RU renders must differ")
        assertFalse(lightEn.contentEquals(expandAllEn), "Guided spotlight and expand-all modes must differ")
    }

    @Test
    fun rowStatesFooterStatesAndGuideControlsProduceDistinctVisuals() {
        val strings = uiStringsFor(LocaleDto.EN)
        val row = StepSpineMapper.buildRows(syntheticMultiMethodResponse().steps).first()

        val collapsed = renderPng("row_collapsed", height = 420) {
            VerticalStepRow(row, false, false, 0, strings.stepOf(2, 2), true, strings, {}, {}, {}, {}, {}, {})
        }
        val dimmed = renderPng("row_dimmed", height = 420) {
            VerticalStepRow(row, false, true, 0, strings.stepOf(2, 2), true, strings, {}, {}, {}, {}, {}, {})
        }
        val expandedSlide1 = renderPng("row_expanded_slide1", height = 760) {
            VerticalStepRow(row, true, false, 1, strings.stepOf(2, 2), true, strings, {}, {}, {}, {}, {}, {})
        }
        assertFalse(collapsed.contentEquals(dimmed), "Dimmed sibling scrim must visually soften collapsed row")
        assertFalse(collapsed.contentEquals(expandedSlide1), "Expanded transition pane must differ from collapsed row")

        val footerNormal = renderPng("footer_normal", height = 460) {
            SolutionFooterRow(
                answer = "x = 2, x = 3",
                answerSpans = listOf(TextSpanDto.Text("x = 2, x = 3")),
                alternativeForms = listOf("{2, 3}"),
                domain = "x ∈ ℝ",
                verified = true,
                confidence = "proved",
                confidenceLabel = "Proved",
                verifiedStepCount = 3,
                isSpotlighted = false,
                isDimmed = false,
                strings = strings,
                onClick = {},
                onDismissSpotlight = {},
            )
        }
        val footerSpotlight = renderPng("footer_spotlight", height = 460) {
            SolutionFooterRow(
                answer = "x = 2, x = 3",
                answerSpans = listOf(TextSpanDto.Text("x = 2, x = 3")),
                alternativeForms = listOf("{2, 3}"),
                domain = "x ∈ ℝ",
                verified = true,
                confidence = "proved",
                confidenceLabel = "Proved",
                verifiedStepCount = 3,
                isSpotlighted = true,
                isDimmed = false,
                strings = strings,
                onClick = {},
                onDismissSpotlight = {},
            )
        }
        assertFalse(footerNormal.contentEquals(footerSpotlight), "Spotlighted solution footer must differ")

        val ctrlInitial = renderPng("guide_initial", height = 220) {
            Box(Modifier.fillMaxWidth().padding(top = 12.dp)) {
                StepGuideControls(GuideControlsMode.INITIAL, strings, {}, {})
            }
        }
        val ctrlWalking = renderPng("guide_walking", height = 220) {
            Box(Modifier.fillMaxWidth().padding(top = 12.dp)) {
                StepGuideControls(GuideControlsMode.WALKING, strings, {}, {})
            }
        }
        val ctrlAtSolution = renderPng("guide_at_solution", height = 220) {
            Box(Modifier.fillMaxWidth().padding(top = 12.dp)) {
                StepGuideControls(GuideControlsMode.AT_SOLUTION, strings, {}, {})
            }
        }
        assertFalse(ctrlInitial.contentEquals(ctrlWalking))
        assertFalse(ctrlWalking.contentEquals(ctrlAtSolution))
    }

    @Test
    fun drilldownOverlayRendersAllFourTargetKindsInLightAndDark() {
        val strings = uiStringsFor(LocaleDto.RU)
        val targets = listOf(
            "drill_subproof" to StepDrilldownTarget.SubProofTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Вычисление дискриминанта",
                proof = SubProofDto(
                    problemDisplay = eq(sym("D"), num("1")),
                    methodLabel = "Формула дискриминанта",
                    steps = listOf(StepCardDto(0, text = "Подставим коэффициенты", beforeDisplay = sym("D"), afterDisplay = num("1"))),
                    answerSpans = listOf(TextSpanDto.Text("D = 1")),
                ),
            ),
            "drill_casesplit" to StepDrilldownTarget.CaseSplitTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Разбор случаев",
                detail = StepDetailDto.CaseSplit(
                    items = listOf(
                        CaseItemDto.Branch(
                            guard = eq(sym("x"), num("3")),
                            subproof = SubProofDto(
                                problemDisplay = eq(sym("x"), num("3")),
                                methodLabel = "Случай 1",
                                steps = listOf(StepCardDto(0, text = "Перенесём −3", afterDisplay = eq(sym("x"), num("3")))),
                                answerSpans = listOf(TextSpanDto.Text("x = 3")),
                            ),
                        ),
                    ),
                ),
            ),
            "drill_calculations" to StepDrilldownTarget.CalculationsTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Промежуточные вычисления",
                lines = listOf(
                    CalcLineDto(lhs = sym("a"), formula = num("1")),
                    CalcLineDto(lhs = sym("b"), formula = num("-5")),
                    CalcLineDto(lhs = sym("c"), formula = num("6")),
                ),
            ),
            "drill_nested" to StepDrilldownTarget.NestedStepsTarget(
                titleSpans = emptyList(),
                fallbackTitle = "Подробные подшаги",
                steps = listOf(StepCardDto(0, text = "Сгруппируем слагаемые", beforeDisplay = sym("x"), afterDisplay = num("3"))),
            ),
        )

        for ((name, target) in targets) {
            val light = renderPng("${name}_light", height = 1000, theme = ThemeMode.LIGHT) {
                StepDrilldownOverlay(target, 2, strings, {}, {}, {}, {})
            }
            val dark = renderPng("${name}_dark", height = 1000, theme = ThemeMode.DARK) {
                StepDrilldownOverlay(target, 2, strings, {}, {}, {}, {})
            }
            assertFalse(light.contentEquals(dark), "Drilldown light/dark must differ for $name")
        }
    }

    @Test
    fun liveNativeRustProblemsRenderCleanlyOnVerticalStepsScreen() {
        val cases = listOf(
            "live_quadratic_ru" to SolveRequest(protocolInput = "{x^2-5*x+6=0}", locale = LocaleDto.RU),
            "live_quadratic_en" to SolveRequest(protocolInput = "{x^2-5*x+6=0}", locale = LocaleDto.EN),
            "live_inequality_ru" to SolveRequest(protocolInput = "{(x+1)*(x-3)^2>0}", locale = LocaleDto.RU),
            "live_fractions_en" to SolveRequest(protocolInput = "{frac({2},{3})*x+frac({1},{6})=frac({5},{6})}", locale = LocaleDto.EN),
            "live_plot_en" to SolveRequest(protocolInput = "{frac({1},{x-1})}", analysisMode = "function", locale = LocaleDto.EN),
        )
        for ((name, request) in cases) {
            val response = NativeSolverClient.solve(request)
            assertTrue(response.ok, "Native solve failed for $name: ${response.error}")
            renderPng("${name}_light", theme = ThemeMode.LIGHT) {
                StepsScreen(response, 0, uiStringsFor(request.locale), {}, {}, {})
            }
            if (name == "live_quadratic_ru") {
                renderPng("${name}_dark", theme = ThemeMode.DARK) {
                    StepsScreen(response, 0, uiStringsFor(request.locale), {}, {}, {})
                }
            }
        }
    }

    @Test
    fun texAnswersDomainAlternativeFormsAndCaseSplitsRenderCleanly() {
        val conic = NativeSolverClient.solve(SolveRequest("{x^2/4-y^2/9=1}", analysisMode = "conic", locale = LocaleDto.RU))
        assertTrue(conic.ok && conic.answerSpans.any { it is TextSpanDto.Math }, "Conic answer must use TeX spans")
        renderPng("live_conic_tex_ru_light", theme = ThemeMode.LIGHT) {
            StepsScreen(conic, 0, uiStringsFor(LocaleDto.RU), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        val funcRat = NativeSolverClient.solve(SolveRequest("{frac({x^2+1},{x-1})}", analysisMode = "function", locale = LocaleDto.RU))
        assertTrue(funcRat.ok && funcRat.structuredSections.isNotEmpty(), "Function analysis must emit structured sections")
        val funcDomainRow = funcRat.structuredSections.flatMap { it.rows }.firstOrNull { it.label == "Область определения" }
        assertTrue(
            funcDomainRow != null && funcDomainRow.valueSpans.any { it is TextSpanDto.Math },
            "Function analysis domain row must use TeX spans",
        )
        renderPng("live_func_domain_tex_ru_light", theme = ThemeMode.LIGHT) {
            StepsScreen(funcRat, 0, uiStringsFor(LocaleDto.RU), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        val rationalEq = NativeSolverClient.solve(SolveRequest("{frac({1},{x-1})=2}", locale = LocaleDto.RU))
        assertTrue(rationalEq.ok && rationalEq.domainSpans.any { it is TextSpanDto.Math }, "Restricted domain must use TeX spans")
        renderPng("live_rational_domain_tex_ru_light", theme = ThemeMode.LIGHT) {
            StepsScreen(rationalEq, 0, uiStringsFor(LocaleDto.RU), {}, {}, {}, expandAllSubstepsByDefault = true)
        }

        val fracAdd = NativeSolverClient.solve(SolveRequest("{frac({2},{3})+frac({5},{6})}", locale = LocaleDto.RU))
        assertTrue(fracAdd.ok && fracAdd.alternativeFormSpans.isNotEmpty(), "3/2 must emit TeX alternativeFormSpans")
        renderPng("live_frac_altforms_tex_ru_light", height = 900, theme = ThemeMode.LIGHT) {
            LiveResultCard(fracAdd, null, false, uiStringsFor(LocaleDto.RU), {})
        }
        val noReal = NativeSolverClient.solve(SolveRequest("{x^2+1=0}", locale = LocaleDto.RU))
        assertTrue(noReal.ok && noReal.answerSpans.any { it is TextSpanDto.Math }, "No real roots must render TeX empty set")
        assertTrue(noReal.domainSpans.any { it is TextSpanDto.Math }, "Real domain must render TeX R symbol")
        renderPng("live_noreal_tex_ru_light", height = 600, theme = ThemeMode.LIGHT) {
            LiveResultCard(noReal, null, false, uiStringsFor(LocaleDto.RU), {}, onApplyActionHint = {})
        }
        val histEntry = HistoryEntry(
            protocol = "{frac({2},{3})+frac({5},{6})}",
            answer = fracAdd.answer,
            methodLabel = fracAdd.methodLabel,
            root = TextToAstParser.parse("{frac({2},{3})+frac({5},{6})}"),
            answerSpans = fracAdd.answerSpans,
        )
        assertTrue(histEntry.answerSpans.any { it is TextSpanDto.Math })

        val param = NativeSolverClient.solve(SolveRequest("{x^2>a}", targetVar = "x", locale = LocaleDto.RU))
        assertTrue(param.ok && param.branches.isNotEmpty(), "Parametric inequality must emit branches")
        assertTrue(param.answerSpans.any { it is TextSpanDto.Math }, "Conditional answer must use TeX spans")
        val caseSplit = param.steps.mapNotNull { it.detail as? StepDetailDto.CaseSplit }.firstOrNull()
        if (caseSplit != null) {
            renderPng("live_param_casesplit_ru_light", height = 1400, theme = ThemeMode.LIGHT) {
                StepDrilldownOverlay(
                    target = StepDrilldownTarget.CaseSplitTarget(emptyList(), "Разбор случаев", caseSplit),
                    depth = 1,
                    strings = uiStringsFor(LocaleDto.RU),
                    onPop = {},
                    onCloseAll = {},
                    onOpenWhy = {},
                    onPushDrilldown = {},
                    branches = param.branches,
                )
            }
        }

        val lim = NativeSolverClient.solve(SolveRequest("{lim({0},{frac({sin({x})},{x})})}", locale = LocaleDto.EN))
        assertTrue(lim.ok, "0/0 limit must solve")
        val hasIndetDisplay = lim.steps.any { step ->
            (step.detail as? StepDetailDto.Calculations)?.lines?.any { it.indeterminateDisplay != null } == true
        }
        assertTrue(hasIndetDisplay, "0/0 limit must populate indeterminateDisplay")
        renderPng("live_limit_indet_en_light", theme = ThemeMode.LIGHT) {
            StepsScreen(lim, 0, uiStringsFor(LocaleDto.EN), {}, {}, {}, expandAllSubstepsByDefault = true)
        }
    }
}
