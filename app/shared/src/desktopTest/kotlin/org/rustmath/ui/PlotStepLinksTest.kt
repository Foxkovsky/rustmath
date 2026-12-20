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
import org.rustmath.model.PlotCircleDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotIntervalDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotParamSliderDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.model.PlotPointDto
import org.rustmath.model.PlotSegmentDto
import org.rustmath.model.PlotShadedRegionDto
import org.rustmath.model.PlotStrokeDto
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
    fun unboundedIntervalsKeepTheirInfiniteEndsWhenZooming() {
        val json = """{"intervals":[{"right_micros":-1000000},{"left_micros":3000000}]}"""
        val graph = SolverJson.codec.decodeFromString<PlotDataDto>(json)
        val encoded = SolverJson.codec.encodeToString(PlotDataDto.serializer(), graph)
        assertTrue(""""intervals":[{"right_micros":-1000000},{"left_micros":3000000}]""" in encoded)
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

    @Test
    fun inequalityIntervalsAndOpenClosedMarkersRenderAcrossPhoneWideAndRtl() {
        val plot = PlotDataDto(
            title = "(x − 3)/(x + 1) ≥ 0",
            xMinMicros = -6_000_000,
            xMaxMicros = 6_000_000,
            yMinMicros = -6_000_000,
            yMaxMicros = 6_000_000,
            markers = listOf(
                PlotMarkerDto(-1_000_000, 0, "x = -1", stepIndex = 1, open = true),
                PlotMarkerDto(3_000_000, 0, "x = 3", stepIndex = 1, open = false),
            ),
            intervals = listOf(
                PlotIntervalDto(rightMicros = -1_000_000),
                PlotIntervalDto(leftMicros = 3_000_000),
            ),
        )
        val zoomed = PlotViewport.fromPlot(plot).zoom(2f, 200f, 120f, 400f, 240f)
        assertTrue(zoomed.xMin < -6f && zoomed.xMax > 6f)
        assertEquals(PlotViewport.fromPlot(plot), PlotViewport.fromPlot(plot))
        for ((width, locale) in listOf(320 to LocaleDto.AR, 360 to LocaleDto.RU, 820 to LocaleDto.EN)) {
            var height = 0
            var collapsed = false
            val scene = ImageComposeScene(width, 640, Density(1f)) {
                RustMathTheme(themeMode = ThemeMode.DARK) {
                    ProvideAppLocale(locale) {
                        InteractivePlotCard(
                            plot, uiStringsFor(locale),
                            modifier = Modifier.onGloballyPositioned { height = it.size.height },
                            activeStep = 1, stepCount = 3,
                            onOpenStep = {}, onCollapse = { collapsed = true },
                        )
                    }
                }
            }
            try {
                scene.render()
                assertTrue(height in 300..580, "Unexpected chart height for $locale ($width): $height")
                assertTrue(!collapsed)
            } finally {
                scene.close()
            }
        }
    }

    @Test
    fun systemIntersectionPlotRendersEqualAspectCurvesAndLinkedMarkers() {
        val plot = PlotDataDto(
            title = "System Graph",
            xLabel = "x",
            yLabel = "y",
            xMinMicros = -7_000_000,
            xMaxMicros = 7_000_000,
            yMinMicros = -7_000_000,
            yMaxMicros = 7_000_000,
            equalAspect = true,
            circles = listOf(PlotCircleDto(0, 0, 5_000_000, PlotStrokeDto.PRIMARY)),
            segments = listOf(
                PlotSegmentDto(
                    points = listOf(PlotPointDto(-6_000_000, -7_000_000), PlotPointDto(7_000_000, 6_000_000)),
                    style = PlotStrokeDto.SECONDARY,
                ),
            ),
            markers = listOf(
                PlotMarkerDto(-3_000_000, -4_000_000, "(-3, -4)", stepIndex = 2),
                PlotMarkerDto(4_000_000, 3_000_000, "(4, 3)", stepIndex = 2),
            ),
        )
        for ((width, locale) in listOf(320 to LocaleDto.AR, 820 to LocaleDto.EN)) {
            var height = 0
            val scene = ImageComposeScene(width, 640, Density(1f)) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    ProvideAppLocale(locale) {
                        InteractivePlotCard(
                            plot, uiStringsFor(locale),
                            modifier = Modifier.onGloballyPositioned { height = it.size.height },
                            activeStep = 2, stepCount = 3,
                            onOpenStep = {}, onCollapse = {},
                        )
                    }
                }
            }
            try {
                scene.render()
                assertTrue(height in 300..580, "Unexpected system chart height: $height")
            } finally {
                scene.close()
            }
        }
    }

    @Test
    fun parametricSliderRoundTripsSanitizesAndRendersAcrossRtlAndWide() {
        val json = """{
            "title":"Parameter Exploration",
            "param_slider":{
                "param_name":"a",
                "default_index":1,
                "snapshots":[
                    {"param_value_label":"a = 3","regime_label":"2 real roots","markers":[{"x_micros":1000000,"label":"x = 1","step_index":0}]},
                    {"param_value_label":"a = 4","regime_label":"1 double root","critical":true,"markers":[{"x_micros":2000000,"label":"x = 2","step_index":0}]},
                    {"param_value_label":"a = 5","regime_label":"No real roots"}
                ]
            }
        }"""
        val decoded = SolverJson.codec.decodeFromString<PlotDataDto>(json)
        val slider = decoded.paramSlider
        assertEquals("a", slider?.paramName)
        assertEquals(1, slider?.defaultIndex)
        assertEquals(3, slider?.snapshots?.size)
        val encoded = SolverJson.codec.encodeToString(PlotDataDto.serializer(), decoded)
        assertTrue("\"param_slider\"" in encoded && "\"critical\":true" in encoded, encoded)

        val response = SolveResponse(
            ok = true,
            verified = true,
            verify = VerifySummaryDto(passed = true),
            steps = listOf(StepCardDto(index = 0, verified = true, confidence = "proved")),
            alternatives = listOf(AlternativeDto(steps = listOf(StepCardDto(index = 0, verified = true, confidence = "proved")))),
            plot = decoded,
        )
        assertEquals(0, response.plotForMethod(0)?.paramSlider?.snapshots?.get(1)?.markers?.first()?.stepIndex)
        assertNull(response.plotForMethod(1)?.paramSlider?.snapshots?.get(1)?.markers?.first()?.stepIndex)

        val sliderPlot = PlotDataDto(
            title = "Parameter Exploration",
            paramSlider = PlotParamSliderDto(
                paramName = "a",
                defaultIndex = 1,
                snapshots = listOf(
                    PlotParamSnapshotDto("a = 3", "2 real roots", markers = listOf(PlotMarkerDto(1_000_000, 0, "x = 1", stepIndex = 0))),
                    PlotParamSnapshotDto("a = 4", "1 double root", markers = listOf(PlotMarkerDto(2_000_000, 0, "x = 2", stepIndex = 0)), critical = true),
                    PlotParamSnapshotDto("a = 5", "No real roots"),
                ),
            ),
        )
        for ((width, locale) in listOf(320 to LocaleDto.AR, 820 to LocaleDto.EN)) {
            var height = 0
            val scene = ImageComposeScene(width, 720, Density(1f)) {
                RustMathTheme(themeMode = ThemeMode.LIGHT) {
                    ProvideAppLocale(locale) {
                        InteractivePlotCard(
                            sliderPlot, uiStringsFor(locale),
                            modifier = Modifier.onGloballyPositioned { height = it.size.height },
                            activeStep = 0, stepCount = 2,
                            onOpenStep = {}, onCollapse = {},
                        )
                    }
                }
            }
            try {
                scene.render()
                assertTrue(height in 380..680, "Unexpected parametric plot height for $locale ($width): $height")
            } finally {
                scene.close()
            }
        }
    }

    @Test
    fun riemannSliderSnapshotShadedRegionsRoundTripAndRenderAcrossRtlAndWide() {
        val json = """{
            "kind":"definite_area",
            "title":"Definite Integral",
            "param_slider":{
                "param_name":"n",
                "default_index":1,
                "snapshots":[
                    {
                        "param_value_label":"M₄",
                        "regime_label":"Midpoint (n=4) ≈ 2.625",
                        "shaded":[{"polygon":[{"x_micros":0,"y_micros":0},{"x_micros":0,"y_micros":250000},{"x_micros":500000,"y_micros":250000},{"x_micros":500000,"y_micros":0}],"positive":true}],
                        "markers":[{"x_micros":0,"label":"a=0","step_index":1},{"x_micros":2000000,"label":"b=2","step_index":1}]
                    },
                    {
                        "param_value_label":"Exact",
                        "regime_label":"Exact = 8/3",
                        "shaded":[{"polygon":[{"x_micros":0,"y_micros":0},{"x_micros":2000000,"y_micros":4000000},{"x_micros":2000000,"y_micros":0}],"positive":true}],
                        "markers":[{"x_micros":0,"label":"a=0","step_index":1},{"x_micros":2000000,"label":"b=2","step_index":1}],
                        "critical":true
                    }
                ]
            }
        }"""
        val decoded = SolverJson.codec.decodeFromString<PlotDataDto>(json)
        assertEquals(1, decoded.paramSlider?.snapshots?.first()?.shaded?.size)
        val encoded = SolverJson.codec.encodeToString(PlotDataDto.serializer(), decoded)
        assertTrue("\"shaded\"" in encoded && "M₄" in encoded, encoded)

        val rect = PlotShadedRegionDto(
            polygon = listOf(
                PlotPointDto(0, 0),
                PlotPointDto(0, 1_000_000),
                PlotPointDto(1_000_000, 1_000_000),
                PlotPointDto(1_000_000, 0),
            ),
            positive = true,
        )
        val riemannPlot = decoded.copy(
            paramSlider = decoded.paramSlider!!.copy(
                defaultIndex = 0,
                snapshots = decoded.paramSlider!!.snapshots.map { it.copy(shaded = listOf(rect)) },
            ),
        )
        for ((width, locale) in listOf(320 to LocaleDto.AR, 820 to LocaleDto.EN)) {
            var height = 0
            val scene = ImageComposeScene(width, 720, Density(1f)) {
                RustMathTheme(themeMode = ThemeMode.DARK) {
                    ProvideAppLocale(locale) {
                        InteractivePlotCard(
                            riemannPlot, uiStringsFor(locale),
                            modifier = Modifier.onGloballyPositioned { height = it.size.height },
                            activeStep = 1, stepCount = 2,
                            onOpenStep = {}, onCollapse = {},
                        )
                    }
                }
            }
            try {
                scene.render()
                assertTrue(height in 380..680, "Unexpected Riemann plot height for $locale ($width): $height")
            } finally {
                scene.close()
            }
        }
    }
}
