package org.rustmath.editor

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.bridge.routeLesson
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.PlotMarkerKindDto
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.TextSpanDto
import org.rustmath.state.SolverModeController
import org.rustmath.ui.UiGalleryTest
import org.rustmath.ui.UiScene
import org.rustmath.ui.button
import org.rustmath.ui.click
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.screens.StepsScreen

class TutorBridgeTest {
    private fun request(script: String, locale: LocaleDto = LocaleDto.EN): SolveRequest {
        val session = HeadlessEditorSession()
        session.runScript(script)
        val ready = assertIs<InputValidation.Ready>(session.validation())
        return SolverModeController().buildRequest(ready, locale, false)
    }

    @Test
    fun editorLiteralsGroupsAndFractionsReachCheckedSteps() {
        for ((script, answer) in mapOf(
            "2 x + 3 = 7" to "x = 2",
            "x / 2 -> = 3" to "x = 6",
            "3 x = 1" to "x = 1/3",
            "x = x" to "x ∈ ℝ",
            "x = x + 1" to "∅",
        )) {
            val request = request(script)
            assertNotNull(request.latex, script)
            val full = NativeSolverClient.solve(request)
            assertTrue(full.verified, "$script " + full.error)
            assertEquals("affine_balance", full.methodId)
            assertEquals("certified", full.confidence)
            assertEquals(answer, full.answer)
            assertTrue(full.answerSpans.single() is TextSpanDto.Math)
            assertTrue(full.steps.all { it.why != null && it.verified })
            val preview = NativeSolverClient.solve(request.copy(previewOnly = true))
            assertEquals(full.answerSpans, preview.answerSpans)
            assertTrue(preview.steps.isEmpty() && preview.plot == null && preview.isPreview)
        }
    }

    @Test
    fun preserveTokenBoundariesAndUnsupportedEditorForms() {
        fun ready(text: String) = assertIs<InputValidation.Ready>(
            ProtocolSerializer.validate(TextToAstParser.parse(text)),
        )
        assertEquals("2 \\cdot (x + 1) = 8", ready("2(x+1)=8").latex)
        assertEquals("x \\cdot x = 2", ready("xx=2").latex)
        assertNull(ready("x+2").latex)
        assertNull(ready("x^2=1").latex)
        assertEquals("2 \\cdot x + 3 = 7", request("2 x + 3 = 7").latex)
        assertEquals("\\frac{x}{2} = 3", request("x / 2 -> = 3").latex)
    }

    @Test
    fun fallbackIsExclusiveAndRequiresStructuralMismatch() {
        val inputs = mutableListOf<SolveRequest>()
        val r = request("1 / x -> = 2")
        val response = routeLesson(r) {
            inputs.add(it)
            NativeSolverClient.solve(it)
        }
        assertTrue(response.verified, response.error.toString())
        assertEquals(2, inputs.size)
        assertTrue(inputs.all { it.protocolInput.isEmpty() })
        assertNull(inputs.first().editorAst)
        assertEquals("\\frac{1}{x} = 2", inputs.first().latex)
        assertEquals(r.editorAst, inputs.last().editorAst)
        assertNull(inputs.last().latex)
        inputs.clear()
        val rejected = routeLesson(r) {
            inputs.add(it)
            SolveResponse(error = SolveErrorDto(ErrorCodeDto.VERIFICATION_FAILED, "failed", "internal_invariant"))
        }
        assertFalse(rejected.ok)
        assertEquals(1, inputs.size)
        routeLesson(r.copy(mixedAnswers = true)) {
            assertNull(it.latex)
            assertEquals(r.editorAst, it.editorAst)
            response
        }
    }

    @Test
    fun lessonToolbarKeepsTheOriginalEditorAndExposesLabeledActions() {
        for (locale in LocaleDto.entries) {
            val strings = uiStringsFor(locale)
            val full = NativeSolverClient.solve(request("2 x + 3 = 7", locale))
            assertEquals("certified", full.confidence)
            var exits = 0
            UiScene(locale = locale, width = 320, fontScale = 1.4f) {
                StepsScreen(full, 0, strings, {}, {}, { exits++ }, onOpenInEditor = { error("Editor is live") })
            }.use { ui ->
                ui.render()
                for (label in listOf(strings.navigateBack, strings.jumpToGraph, strings.openInEditor, strings.copy)) {
                    val button = ui.button(label)
                    assertTrue(button.boundsInRoot.width >= 48f && button.boundsInRoot.height >= 48f, label)
                }
                ui.button(strings.openInEditor).click()
                assertEquals(1, exits)
            }
        }
    }

    @Test
    fun renderCheckedStepsAndGraphInBothThemes() {
        val gallery = UiGalleryTest()
        for (locale in listOf(LocaleDto.RU, LocaleDto.AR)) {
            val response = NativeSolverClient.solve(request("3 x + 1 = 2", locale))
            assertTrue(response.verified, response.error.toString())
            val graph = assertNotNull(response.plot)
            assertEquals(PlotMarkerKindDto.INTERSECTION, graph.markers.single().kind)
            gallery.pair("lesson_" + locale.tag, locale) { strings ->
                StepsScreen(response, 0, strings, {}, {}, {}, onOpenInEditor = {})
            }
            gallery.pair("intersection_" + locale.tag, locale, height = 468) { strings ->
                InteractivePlotCard(graph, strings, onCollapse = {})
            }
        }
    }
}
