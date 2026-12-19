package org.rustmath.ui

import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import org.rustmath.model.AlternativeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.model.StepCardDto
import org.rustmath.model.VerifySummaryDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.plot.PlotViewport
import org.rustmath.ui.plot.markerAt
import org.rustmath.ui.screens.steps.plotForMethod
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PlotStepLinksTest {
    @Test
    fun excludedPointRetainsItsStepAndOpenCircleAcrossTheWire() {
        val json = """{"markers":[{"x_micros":1000000,"label":"x ≠ 1","open":true,"step_index":2}]}"""
        val plot = SolverJson.codec.decodeFromString<PlotDataDto>(json)
        val encoded = SolverJson.codec.encodeToString(PlotDataDto.serializer(), plot)
        assertTrue("\"step_index\":2" in encoded && "\"open\":true" in encoded, encoded)
    }

    @Test
    fun onlyVerifiedPrimaryStepsReceiveLinks() {
        val response = SolveResponse(
            ok = true, verified = true, verify = VerifySummaryDto(passed = true),
            steps = listOf(StepCardDto(verified = true, confidence = "proved"), StepCardDto(index = 1)),
            alternatives = listOf(AlternativeDto(steps = listOf(StepCardDto(verified = true, confidence = "proved")))),
            plot = PlotDataDto(markers = listOf(0, 1, -1, 2).map { PlotMarkerDto(stepIndex = it) }),
        )
        assertEquals(listOf(0, null, null, null), response.plotForMethod(0)?.markers?.map { it.stepIndex })
        assertTrue(response.plotForMethod(1)!!.markers.all { it.stepIndex == null })
        assertNull(response.copy(verify = VerifySummaryDto()).plotForMethod(0))
        assertNull(response.copy(isPreview = true).plotForMethod(0))
    }

    @Test
    fun hitTestingUsesZoomedPixelsAndIgnoresUnlinkedPoints() {
        val size = IntSize(400, 200)
        val marker = PlotMarkerDto(1_000_000L, 0, "x = 1", stepIndex = 0)
        val markers = listOf(marker, marker.copy(xMicros = 0, stepIndex = null))
        val view = PlotViewport(-2f, 2f, -1f, 1f, false)
        assertNull(view.markerAt(markers, Offset(200f, 100f), size, 22f))
        assertEquals(marker, view.markerAt(markers, Offset(301f, 96f), size, 22f))
        val changed = view.zoom(0.5f, 200f, 100f, 400f, 200f).pan(-150f, 30f, 400f, 200f)
        assertEquals(marker, changed.markerAt(markers, Offset(250f, 130f), size, 22f))
        assertNull(changed.markerAt(markers, Offset(301f, 96f), size, 22f))
    }

    @Test
    fun exactPointButtonReturnsToCalculationOnPhoneAndWideScreens() {
        val hole = PlotMarkerDto(1_000_000, 2_000_000, "x ≠ 1", stepIndex = 2, open = true)
        val plot = PlotDataDto(title = "y = x + 1", markers = listOf(hole))
        for ((width, locale) in listOf(320 to LocaleDto.AR, 820 to LocaleDto.EN)) {
            var height = 0
            var opened: Int? = null
            val scene = ImageComposeScene(width, 600, Density(1f)) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    ProvideAppLocale(locale) {
                        InteractivePlotCard(
                            plot, uiStringsFor(locale),
                            modifier = Modifier.onGloballyPositioned { height = it.size.height },
                            activeStep = 2, stepCount = 4,
                            onOpenStep = { opened = it }, onCollapse = {},
                        )
                    }
                }
            }
            try {
                scene.render()
                assertTrue(height in 300..550, "Unexpected chart height: $height")
                val tap = Offset(if (locale == LocaleDto.AR) width - 44f else 44f, height - 38f)
                scene.sendPointerEvent(PointerEventType.Press, position = tap, timeMillis = 100L)
                scene.sendPointerEvent(PointerEventType.Release, position = tap, timeMillis = 120L)
                scene.render()
                assertEquals(2, opened, "$locale, width=$width")
            } finally {
                scene.close()
            }
        }
    }
}
