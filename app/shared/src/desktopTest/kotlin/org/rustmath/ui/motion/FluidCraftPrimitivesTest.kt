package org.rustmath.ui.motion

import androidx.compose.material3.darkColorScheme
import androidx.compose.material3.lightColorScheme
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Outline
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import kotlin.math.abs
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.SmoothCornerShape
import org.rustmath.ui.theme.WCAG_AA_TEXT_CONTRAST
import org.rustmath.ui.theme.bestForeground
import org.rustmath.ui.theme.fluidPaletteFromSeed
import org.rustmath.ui.theme.toColor
import org.rustmath.ui.theme.toHsl
import org.rustmath.ui.theme.wcagContrastRatio
import org.rustmath.ui.theme.wcagRelativeLuminance
import org.rustmath.ui.theme.withGuaranteedContrast

/** Pure contract tests for motion physics, WCAG color math, and smooth-corner shapes. */
class FluidCraftPrimitivesTest {
    private fun assertNear(expected: Float, actual: Float, eps: Float = 1e-3f, msg: String = "") =
        assertTrue(abs(expected - actual) <= eps, "$msg expected=$expected actual=$actual")

    @Test
    fun wcagLuminanceAndContrastMatchSpecReferencePoints() {
        assertNear(1f, wcagRelativeLuminance(Color.White))
        assertNear(0f, wcagRelativeLuminance(Color.Black))
        assertNear(21f, wcagContrastRatio(Color.Black, Color.White), 1e-2f)
        assertNear(1f, wcagContrastRatio(Color(0xFF777777), Color(0xFF777777)))
        // Symmetric regardless of argument order.
        assertNear(wcagContrastRatio(Color(0xFFB3261E), Color.White), wcagContrastRatio(Color.White, Color(0xFFB3261E)))
        // Reference: #767676 on white is the classic 4.54:1 AA boundary grey.
        assertNear(4.54f, wcagContrastRatio(Color(0xFF767676), Color.White), 0.02f)
    }

    @Test
    fun bestForegroundAlwaysMeetsAaAcrossLightAndDarkTones() {
        for (step in 0..32) {
            val l = step / 32f
            for (hue in listOf(0f, 30f, 60f, 120f, 210f, 280f)) {
                val bg = org.rustmath.ui.theme.Hsl(hue, 0.7f, l).toColor()
                val fg = bestForeground(bg)
                assertTrue(
                    wcagContrastRatio(fg, bg) >= WCAG_AA_TEXT_CONTRAST,
                    "hue=$hue l=$l fg=$fg ratio=${wcagContrastRatio(fg, bg)}",
                )
            }
        }
        assertEquals(Color.Black, bestForeground(Color.White))
        assertEquals(Color.White, bestForeground(Color(0xFF121316)))
    }

    @Test
    fun seedPaletteOnColorsAndThemeSchemesPassAa() {
        val seeds = listOf(Color(0xFFB3261E), Color(0xFFFFB4AB), Color(0xFF808080), Color(0xFF00FF66), Color(0xFF1A237E))
        for (seed in seeds) {
            for (dark in listOf(false, true)) {
                val p = fluidPaletteFromSeed(seed, dark)
                assertTrue(wcagContrastRatio(p.onAccent, p.accent) >= WCAG_AA_TEXT_CONTRAST, "accent $seed dark=$dark")
                assertTrue(wcagContrastRatio(p.onContainer, p.container) >= WCAG_AA_TEXT_CONTRAST, "container $seed")
                assertTrue(wcagContrastRatio(p.onSurface, p.surface) >= WCAG_AA_TEXT_CONTRAST, "surface $seed")
                val sat = p.accent.toHsl().saturation
                assertTrue(sat in 0.24f..0.86f, "saturation clamp $sat for $seed")
            }
        }
        val weak = lightColorScheme(primary = Color(0xFFFFC107), onPrimary = Color.White)
        val fixed = weak.withGuaranteedContrast()
        assertTrue(wcagContrastRatio(fixed.onPrimary, fixed.primary) >= WCAG_AA_TEXT_CONTRAST)
        val tuned = darkColorScheme()
        assertEquals(tuned.onSurface, tuned.withGuaranteedContrast().onSurface, "passing pairs keep tuned values")
    }

    @Test
    fun hslRoundTripIsStable() {
        for (c in listOf(Color(0xFFB3261E), Color(0xFF146C2E), Color(0xFF5D5F5F), Color(0xFF93000A))) {
            val back = c.toHsl().toColor()
            assertNear(c.red, back.red, 0.01f)
            assertNear(c.green, back.green, 0.01f)
            assertNear(c.blue, back.blue, 0.01f)
        }
    }

    @Test
    fun rubberBandIsAsymptoticMonotonicAndSymmetric() {
        val reach = 48f
        assertEquals(0f, rubberBand(0f, reach))
        var previous = 0f
        for (over in listOf(1f, 10f, 100f, 1_000f, 1e6f)) {
            val v = rubberBand(over, reach)
            assertTrue(abs(v) < reach, "|rubberBand($over)| = $v must stay below reach")
            assertTrue(v > previous, "monotonic at $over")
            assertNear(-v, rubberBand(-over, reach), 1e-4f, "symmetry at $over")
            previous = v
        }
        assertTrue(rubberBand(10f, reach) < 10f, "resistance yields less than the raw drag")
        assertEquals(0f, rubberBand(10f, 0f))
    }

    @Test
    fun velocityMatchedSpringIsCriticallyDampedAndClamped() {
        val base = 18f
        val max = 60f
        val slow = velocityMatchedSpring(towardVelocityPxPerSec = 10f, remainingPx = 400f, baseOmega = base, maxOmega = max)
        assertEquals(1.0f, slow.dampingRatio)
        assertNear(base * base, slow.stiffness, 0.01f, "slow flick clamps to base omega")

        val fast = velocityMatchedSpring(towardVelocityPxPerSec = 50_000f, remainingPx = 100f, baseOmega = base, maxOmega = max)
        assertEquals(1.0f, fast.dampingRatio)
        assertNear(max * max, fast.stiffness, 0.01f, "violent flick clamps to max omega")

        val matched = velocityMatchedSpring(towardVelocityPxPerSec = 3_000f, remainingPx = 100f, baseOmega = base, maxOmega = max)
        assertNear(30f, sqrt(matched.stiffness), 0.01f, "omega = velocity / distance in matching units")

        val away = velocityMatchedSpring(towardVelocityPxPerSec = -5_000f, remainingPx = 100f, baseOmega = base, maxOmega = max)
        assertNear(base * base, away.stiffness, 0.01f, "motion away from target falls back to base")

        val zeroDistance = velocityMatchedSpring(towardVelocityPxPerSec = 40f, remainingPx = 0f, baseOmega = base, maxOmega = max)
        assertNear(40f, sqrt(zeroDistance.stiffness), 0.01f, "distance floors at 1 unit")
    }

    @Test
    fun frameDeltaClampCapsAt25Ms() {
        assertEquals(25L, FluidMotion.MAX_FRAME_DELTA_MS)
        assertEquals(8L, clampFrameDeltaMs(8L))
        assertEquals(25L, clampFrameDeltaMs(25L))
        assertEquals(25L, clampFrameDeltaMs(80L))
        assertEquals(0L, clampFrameDeltaMs(-5L))
        assertEquals(10L, clampFrameDeltaMs(80L, maxMs = 10L))
    }

    @Test
    fun motionTokensMatchCalibratedTable() {
        assertEquals(0.92f, FluidMotion.Sheet.dampingRatio)
        assertEquals(340f, FluidMotion.Sheet.stiffness)
        assertEquals(1.00f, FluidMotion.NavFade.dampingRatio)
        assertEquals(700f, FluidMotion.PillLead.stiffness)
        assertEquals(320f, FluidMotion.PillTrail.stiffness)
        assertTrue(FluidMotion.PillLead.stiffness > FluidMotion.PillTrail.stiffness, "lead outruns trail")
        assertEquals(450L, FluidMotion.CARET_HOLD_MS)
        assertEquals(480, FluidMotion.CARET_HALF_CYCLE_MS)
        assertEquals(0.28f, FluidMotion.ErrorShake.dampingRatio)
        assertEquals(70L, FluidMotion.PRESS_FEEDBACK_FLOOR_MS)
        val reduced = FluidMotion.Morph.float(motionScale = 0f)
        assertTrue(reduced is androidx.compose.animation.core.SnapSpec<*>, "reduced motion snaps")
    }

    @Test
    fun smoothCornerShapeIsImmutableAndStaysInBounds() {
        val shape = SmoothCornerShape(16.dp)
        val density = Density(2f)
        val sizeA = Size(300f, 120f)
        val sizeB = Size(180f, 64f)
        val first = shape.createOutline(sizeA, LayoutDirection.Ltr, density)
        val other = shape.createOutline(sizeB, LayoutDirection.Ltr, density)
        val second = shape.createOutline(sizeA, LayoutDirection.Ltr, density)
        assertEquals(first.bounds, second.bounds, "repeated calls for the same size produce identical bounds")
        assertTrue(other.bounds.right <= sizeB.width + 0.01f && other.bounds.bottom <= sizeB.height + 0.01f)
        val bounds = first.bounds
        assertTrue(bounds.left >= -0.01f && bounds.top >= -0.01f, "bounds=$bounds")
        assertTrue(bounds.right <= sizeA.width + 0.01f && bounds.bottom <= sizeA.height + 0.01f, "bounds=$bounds")
        assertTrue(first is Outline.Generic)
        assertEquals(SmoothCornerShape(16.dp), shape)
        assertSame(FluidShapes.cardForProgress(1f), FluidShapes.cardForProgress(1.2f))
        assertTrue(SmoothCornerShape(0.dp).createOutline(sizeA, LayoutDirection.Ltr, density) is Outline.Rectangle)
        val nanSpring = velocityMatchedSpring(Float.NaN, Float.NaN, 15f, 45f)
        assertTrue(nanSpring.stiffness.isFinite() && nanSpring.dampingRatio == 1f)
    }
}
