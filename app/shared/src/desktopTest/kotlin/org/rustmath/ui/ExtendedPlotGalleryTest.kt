package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotKindDto
import org.rustmath.model.SolveRequest
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

/**
 * End-to-end JNI + headless Skia gallery tests for extended 2D visualizations:
 * ODE slope fields, gradient + Marching-Squares contours, 2x2 determinant parallelograms,
 * ODE phase portraits, derivative tangent sliders, implicit curves, and improper integrals,
 * across narrow phone, wide desktop, Light/Dark themes, and Arabic RTL.
 */
class ExtendedPlotGalleryTest {
    private fun renderCard(
        plot: PlotDataDto,
        locale: LocaleDto,
        theme: ThemeMode,
        cardWidth: Dp,
        layoutDirection: LayoutDirection = if (locale == LocaleDto.AR) LayoutDirection.Rtl else LayoutDirection.Ltr,
    ): ByteArray {
        var measured = IntSize.Zero
        val sceneWidth = if (cardWidth >= 500.dp) 1400 else 800
        val scene = ImageComposeScene(width = sceneWidth, height = 760, density = Density(2f)) {
            CompositionLocalProvider(LocalLayoutDirection provides layoutDirection) {
                RustMathTheme(themeMode = theme) {
                    Box(
                        modifier = Modifier
                            .background(if (theme == ThemeMode.DARK) Color(0xFF121212) else Color.White)
                            .padding(16.dp)
                            .width(cardWidth)
                            .onGloballyPositioned { measured = it.size },
                    ) {
                        InteractivePlotCard(plot = plot, strings = uiStringsFor(locale))
                    }
                }
            }
        }
        val bytes = try {
            val image = scene.render(nanoTime = 0L)
            assertTrue(image.width > 0 && image.height > 0, "Skia image failed for ${plot.title}")
            image.encodeToData()?.bytes ?: ByteArray(0)
        } finally {
            scene.close()
        }
        assertTrue(measured.width > 0 && measured.height > 0, "Plot card did not lay out")
        assertTrue(bytes.size > 2_000, "Rendered PNG unexpectedly tiny (${bytes.size} bytes)")
        return bytes
    }

    @Test
    fun nativeExtendedVisualizationsRenderAcrossAllEightLocalesAndThemes() {
        val cases = listOf(
            Triple("{=({derivation_diff({x},{y})},{y})}", LocaleDto.EN, PlotKindDto.FUNCTION),
            Triple("{grad({x^2+y^2},{x},{y})}", LocaleDto.RU, PlotKindDto.FUNCTION),
            Triple("{det({mat({mat_row({2},{1})},{mat_row({1},{3})})})}", LocaleDto.DE, PlotKindDto.FUNCTION),
            Triple(
                "system({=({derivation_diff({t},{x})},{y})},{=({derivation_diff({t},{y})},{-x})})",
                LocaleDto.FR,
                PlotKindDto.FUNCTION,
            ),
            Triple("{derivation_diff({x},{x^3-3*x})}", LocaleDto.AR, PlotKindDto.FUNCTION),
            Triple("{derivation_diff({x},{x^2+y^2=25})}", LocaleDto.ES, PlotKindDto.FUNCTION),
            Triple("{integral_def({1},{inf},{frac({1},{x^2})})}", LocaleDto.ZH, PlotKindDto.DEFINITE_AREA),
            Triple("{lim({0},{frac({sin({x})},{x})})}", LocaleDto.PT, PlotKindDto.FUNCTION),
            Triple("{integral({3*x^2-2*x})}", LocaleDto.RU, PlotKindDto.FUNCTION),
            Triple("{derivation2_prime({x^3-3*x})}", LocaleDto.EN, PlotKindDto.FUNCTION),
            Triple("{laplace({cos({3*t})},{t},{s})}", LocaleDto.FR, PlotKindDto.FUNCTION),
            Triple("{mat({mat_row({2},{1})},{mat_row({1},{1})})^(-1)}", LocaleDto.DE, PlotKindDto.FUNCTION),
            Triple("{qr({mat({mat_row({1},{1})},{mat_row({1},{0})})})}", LocaleDto.AR, PlotKindDto.FUNCTION),
            Triple(
                "{mat({mat_row({2},{1})},{mat_row({0},{3})})*mat({mat_row({1})},{mat_row({2})})}",
                LocaleDto.ES,
                PlotKindDto.FUNCTION,
            ),
            Triple("system({x>1},{2*x-3<=7})", LocaleDto.ZH, PlotKindDto.FUNCTION),
            Triple("{nullspace({mat({mat_row({1},{2})},{mat_row({2},{4})})})}", LocaleDto.PT, PlotKindDto.FUNCTION),
            Triple("{sin({frac({pi},{3})})}", LocaleDto.EN, PlotKindDto.CONIC),
            Triple("{lu({mat({mat_row({2},{1})},{mat_row({4},{5})})})}", LocaleDto.RU, PlotKindDto.FUNCTION),
            Triple("{=({root2({2*x+3})},{x})}", LocaleDto.DE, PlotKindDto.FUNCTION),
            Triple("{=({log({x-1},{2})},{3})}", LocaleDto.AR, PlotKindDto.FUNCTION),
            Triple(
                "{mat({mat_row({3})},{mat_row({1})})+mat({mat_row({1})},{mat_row({2})})}",
                LocaleDto.ES,
                PlotKindDto.FUNCTION,
            ),
        )
        for ((protocol, locale, expectedKind) in cases) {
            val resp = NativeSolverClient.solve(SolveRequest(protocolInput = protocol, locale = locale))
            assertTrue(resp.ok, "Native solve failed for $protocol ($locale): ${resp.error}")
            val plot = assertNotNull(resp.plot, "Expected 2D plot for $protocol ($locale)")
            assertEquals(expectedKind, plot.kind, "Unexpected plot kind for $protocol")
            assertTrue(plot.title.isNotBlank(), "Plot title must not be blank for $protocol ($locale)")

            val lightNarrow = renderCard(plot, locale, ThemeMode.LIGHT, 320.dp)
            val darkWide = renderCard(plot, locale, ThemeMode.DARK, 640.dp)
            assertTrue(
                !lightNarrow.contentEquals(darkWide),
                "Light/narrow and dark/wide renders must differ for $protocol",
            )
        }
    }

    @Test
    fun derivativeTangentSliderAndArabicRtlLayoutRenderCleanly() {
        val resp = NativeSolverClient.solve(
            SolveRequest(protocolInput = "{derivation_diff({x},{x^3-3*x})}", locale = LocaleDto.AR),
        )
        assertTrue(resp.ok, "Solve failed: ${resp.error}")
        val plot = assertNotNull(resp.plot, "Expected derivative plot")
        val slider = assertNotNull(plot.paramSlider, "Expected movable tangent slider")
        assertTrue(slider.snapshots.size >= 3, "Expected at least 3 tangent snapshots")
        assertTrue(slider.defaultIndex in slider.snapshots.indices)

        val pngNarrowRtl = renderCard(plot, LocaleDto.AR, ThemeMode.LIGHT, 320.dp, LayoutDirection.Rtl)
        val pngWideRtl = renderCard(plot, LocaleDto.AR, ThemeMode.DARK, 640.dp, LayoutDirection.Rtl)
        assertTrue(pngNarrowRtl.size > 2_000 && pngWideRtl.size > 2_000)

        val paramSys = NativeSolverClient.solve(
            SolveRequest(
                protocolInput = "system({a*x+y=2},{x+a*y=2})",
                systemVars = listOf("x", "y"),
                locale = LocaleDto.RU,
            ),
        )
        assertTrue(paramSys.ok, "Parametric 2x2 system solve failed: ${paramSys.error}")
        val sysPlot = assertNotNull(paramSys.plot, "Expected 2x2 parametric system plot")
        val sysSlider = assertNotNull(sysPlot.paramSlider, "Expected parameter slider on 2x2 system")
        assertTrue(sysSlider.snapshots.size >= 4)
        val sysPng = renderCard(sysPlot, LocaleDto.RU, ThemeMode.DARK, 640.dp)
        assertTrue(sysPng.size > 2_000)

        val paramIneq = NativeSolverClient.solve(
            SolveRequest(
                protocolInput = "{x^2>a}",
                targetVar = "x",
                locale = LocaleDto.DE,
            ),
        )
        assertTrue(paramIneq.ok, "Parametric inequality solve failed: ${paramIneq.error}")
        val ineqPlot = assertNotNull(paramIneq.plot, "Expected parametric inequality plot")
        val ineqSlider = assertNotNull(ineqPlot.paramSlider, "Expected parameter slider on x^2 > a")
        assertTrue(ineqSlider.snapshots.size >= 3)
        val ineqPng = renderCard(ineqPlot, LocaleDto.DE, ThemeMode.LIGHT, 320.dp)
        assertTrue(ineqPng.size > 2_000)

        val polyFact = NativeSolverClient.solve(
            SolveRequest(
                protocolInput = "{x^3-6*x^2+11*x-6}",
                method = "poly_factoring",
                locale = LocaleDto.FR,
            ),
        )
        assertTrue(polyFact.ok, "Poly factoring solve failed: ${polyFact.error}")
        val factPlot = assertNotNull(polyFact.plot, "Expected factored polynomial plot")
        assertEquals(3, factPlot.markers.size)
        val factPng = renderCard(factPlot, LocaleDto.FR, ThemeMode.DARK, 640.dp)
        assertTrue(factPng.size > 2_000)

        val rankTwo = NativeSolverClient.solve(
            SolveRequest(
                protocolInput = "{mat({mat_row({2},{1})},{mat_row({1},{3})})}",
                method = "matrix_rank",
                locale = LocaleDto.ES,
            ),
        )
        assertTrue(rankTwo.ok, "2x2 rank-2 solve failed: ${rankTwo.error}")
        val rankPlot = assertNotNull(rankTwo.plot, "Expected 2x2 matrix rank plot")
        assertEquals("rank = 2", rankPlot.markers.single().label)
        val rankPng = renderCard(rankPlot, LocaleDto.ES, ThemeMode.LIGHT, 320.dp)
        assertTrue(rankPng.size > 2_000)

        val rankOne = NativeSolverClient.solve(
            SolveRequest(
                protocolInput = "{mat({mat_row({1},{2})},{mat_row({2},{4})})}",
                method = "matrix_rank",
                locale = LocaleDto.AR,
            ),
        )
        assertTrue(rankOne.ok, "2x2 rank-1 solve failed: ${rankOne.error}")
        val rank1Plot = assertNotNull(rankOne.plot, "Expected 2x2 rank-1 span line plot")
        assertEquals("rank = 1", rank1Plot.markers.single().label)
        val rank1Png = renderCard(rank1Plot, LocaleDto.AR, ThemeMode.DARK, 640.dp, LayoutDirection.Rtl)
        assertTrue(rank1Png.size > 2_000)
    }
}
