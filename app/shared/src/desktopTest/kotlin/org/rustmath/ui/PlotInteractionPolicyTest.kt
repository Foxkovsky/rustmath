package org.rustmath.ui

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.width
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.layout.onGloballyPositioned
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.AlternativeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.PlotDataDto
import org.rustmath.model.PlotMarkerDto
import org.rustmath.model.PlotParamSliderDto
import org.rustmath.model.PlotParamSnapshotDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.VerifySummaryDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.screens.steps.plotForMethod
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

/**
 * Verifies plot security/sanitization invariants on slider snapshots, reduced-motion
 * rendering (`LocalMotionScale = 0f`), and clean state reset when switching plots.
 */
class PlotInteractionPolicyTest {
    @Test
    fun sliderSnapshotMarkerLinksAreSanitizedOnAlternativeMethodsAndUnverifiedSteps() {
        val snap0 = PlotParamSnapshotDto(
            paramValueLabel = "a = 0",
            markers = listOf(
                PlotMarkerDto(xMicros = 0, label = "x = 0", stepIndex = 0),
                PlotMarkerDto(xMicros = 1_000_000, label = "x = 1", stepIndex = 1),
            ),
        )
        val snap1 = PlotParamSnapshotDto(
            paramValueLabel = "a = 1",
            markers = listOf(PlotMarkerDto(xMicros = 2_000_000, label = "x = 2", stepIndex = 0)),
        )
        val resp = SolveResponse(
            ok = true,
            verified = true,
            verify = VerifySummaryDto(passed = true),
            steps = listOf(
                StepCardDto(index = 0, verified = true, confidence = "proved"),
                StepCardDto(index = 1, verified = false, confidence = "numeric"),
            ),
            alternatives = listOf(
                AlternativeDto(steps = listOf(StepCardDto(index = 0, verified = true, confidence = "proved"))),
            ),
            plot = PlotDataDto(
                title = "Parametric",
                paramSlider = PlotParamSliderDto(paramName = "a", defaultIndex = 0, snapshots = listOf(snap0, snap1)),
            ),
        )

        val primary = assertNotNull(resp.plotForMethod(0))
        val pSnaps = assertNotNull(primary.paramSlider).snapshots
        assertEquals(listOf(0, null), pSnaps[0].markers.map { it.stepIndex })
        assertEquals(listOf(0), pSnaps[1].markers.map { it.stepIndex })

        val alt = assertNotNull(resp.plotForMethod(1))
        val altSnaps = assertNotNull(alt.paramSlider).snapshots
        assertTrue(altSnaps.all { snap -> snap.markers.all { it.stepIndex == null } })

        assertNull(resp.copy(verified = false).plotForMethod(0))
    }

    @Test
    fun reducedMotionAndPlotSwitchingRenderCleanlyInRtlAndWideLayouts() {
        val ineqResp = NativeSolverClient.solve(
            SolveRequest(protocolInput = "{x^2>a}", targetVar = "x", locale = LocaleDto.AR),
        )
        val sysResp = NativeSolverClient.solve(
            SolveRequest(
                protocolInput = "system({a*x+y=2},{x+a*y=2})",
                systemVars = listOf("x", "y"),
                locale = LocaleDto.AR,
            ),
        )
        assertTrue(ineqResp.ok && sysResp.ok)
        val plotA = assertNotNull(ineqResp.plot)
        val plotB = assertNotNull(sysResp.plot)

        var activePlot by mutableStateOf(plotA)
        var measured = IntSize.Zero
        val scene = ImageComposeScene(width = 800, height = 760, density = Density(2f)) {
            CompositionLocalProvider(
                LocalLayoutDirection provides LayoutDirection.Rtl,
                LocalMotionScale provides 0f,
            ) {
                RustMathTheme(themeMode = ThemeMode.DARK) {
                    Box(modifier = Modifier.width(340.dp).onGloballyPositioned { measured = it.size }) {
                        InteractivePlotCard(
                            plot = activePlot,
                            strings = uiStringsFor(LocaleDto.AR),
                            activeStep = 0,
                            stepCount = 3,
                            onOpenStep = {},
                        )
                    }
                }
            }
        }
        try {
            val bytesA = scene.render(nanoTime = 0L).encodeToData()?.bytes ?: ByteArray(0)
            assertTrue(bytesA.size > 2_000 && measured.width > 0)
            activePlot = plotB
            val bytesB = scene.render(nanoTime = 16_000_000L).encodeToData()?.bytes ?: ByteArray(0)
            assertTrue(bytesB.size > 2_000 && !bytesA.contentEquals(bytesB))
        } finally {
            scene.close()
        }
    }
}
