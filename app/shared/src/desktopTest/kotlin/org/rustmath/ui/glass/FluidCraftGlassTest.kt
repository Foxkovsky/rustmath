package org.rustmath.ui.glass

import androidx.compose.ui.graphics.Color
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FluidCraftGlassTest {
    @Test
    fun classifyGlassTierRespectsOsLowRamAndHardwareClass() {
        assertEquals(
            GlassTier.TINTED_TRANSLUCENT,
            classifyGlassTier(sdkInt = 30, isLowRam = false, mediaPerformanceClass = 31, socModel = "SM8650"),
        )
        assertEquals(
            GlassTier.TINTED_TRANSLUCENT,
            classifyGlassTier(sdkInt = 35, isLowRam = true, mediaPerformanceClass = 35, socModel = "SM8650"),
        )
        assertEquals(
            GlassTier.FULL_BLUR,
            classifyGlassTier(sdkInt = 33, isLowRam = false, mediaPerformanceClass = 31, socModel = "mid"),
        )
        assertEquals(
            GlassTier.FULL_BLUR,
            classifyGlassTier(sdkInt = 34, isLowRam = false, mediaPerformanceClass = 0, socModel = "Tensor G4"),
        )
        assertEquals(
            GlassTier.FULL_BLUR,
            classifyGlassTier(sdkInt = 35, isLowRam = false, mediaPerformanceClass = 0, socModel = "QTI SM8650"),
        )
        assertEquals(
            GlassTier.FULL_BLUR,
            classifyGlassTier(sdkInt = 34, isLowRam = false, mediaPerformanceClass = 0, socModel = "Exynos2400"),
        )
        assertEquals(
            GlassTier.FULL_BLUR,
            classifyGlassTier(sdkInt = 35, isLowRam = false, mediaPerformanceClass = 0, socModel = "Laguna"),
        )
        assertEquals(
            GlassTier.DOWNSCALED_BLUR,
            classifyGlassTier(sdkInt = 34, isLowRam = false, mediaPerformanceClass = 0, socModel = "Lagoon"),
        )
        assertEquals(
            GlassTier.DOWNSCALED_BLUR,
            classifyGlassTier(sdkInt = 34, isLowRam = false, mediaPerformanceClass = 0, socModel = "SM7325"),
        )
    }

    @Test
    fun quantizeBlurRadiusDropsIdleAndClampsApi31To34() {
        assertNull(quantizeBlurRadiusPx(0f, apiLevel = 35))
        assertNull(quantizeBlurRadiusPx(0.5f, apiLevel = 35))
        assertNull(quantizeBlurRadiusPx(-3f, apiLevel = 35))
        assertNull(quantizeBlurRadiusPx(Float.NaN, apiLevel = 35))
        assertNull(quantizeBlurRadiusPx(Float.POSITIVE_INFINITY, apiLevel = 35))

        assertEquals(8.5f, quantizeBlurRadiusPx(8.4f, apiLevel = 35))
        assertEquals(24f, quantizeBlurRadiusPx(23.7f, apiLevel = 35))
        assertEquals(48f, quantizeBlurRadiusPx(47.3f, apiLevel = 35))
        assertEquals(80f, quantizeBlurRadiusPx(79.1f, apiLevel = 35))

        // API 31-34 GPU stall guard caps routine blur radii at 54 px.
        assertEquals(ANDROID_12_TO_14_MAX_BLUR_PX, quantizeBlurRadiusPx(80f, apiLevel = 34))
        assertEquals(ANDROID_12_TO_14_MAX_BLUR_PX, quantizeBlurRadiusPx(60f, apiLevel = 31))
    }

    @Test
    fun smoothstepGradientStopsAreMonotonicAndPreserveHue() {
        val base = Color(0xFF1A2B3C)
        val stops = smoothstepGradientStops(base, maxAlpha = 0.9f, steps = 9, reverse = false)
        assertEquals(9, stops.size)
        assertEquals(0f, stops.first().second.alpha, 0.005f)
        assertEquals(0.9f, stops.last().second.alpha, 0.005f)
        for (i in 1 until stops.size) {
            assertTrue(stops[i].first > stops[i - 1].first)
            assertTrue(stops[i].second.alpha >= stops[i - 1].second.alpha)
            assertEquals(base.red, stops[i].second.red, 0.005f)
            assertEquals(base.green, stops[i].second.green, 0.005f)
            assertEquals(base.blue, stops[i].second.blue, 0.005f)
        }

        val reversed = smoothstepGradientStops(base, maxAlpha = 0.8f, steps = 5, reverse = true)
        assertEquals(0.8f, reversed.first().second.alpha, 0.005f)
        assertEquals(0f, reversed.last().second.alpha, 0.005f)
    }

    @Test
    fun grainTileIsDeterministicAndCreatesValidBitmap() {
        val a = generateGrainArgbPixels(size = 64)
        val b = generateGrainArgbPixels(size = 64)
        assertEquals(64 * 64, a.size)
        assertContentEquals(a, b)

        var bright = 0
        var dark = 0
        for (argb in a) {
            val luma = argb and 0xFF
            if (luma == 0xFF) bright++ else if (luma == 0x00) dark++
        }
        assertTrue(bright > 1000 && dark > 1000, "Expected balanced monochrome noise, got bright=$bright dark=$dark")

        val bitmap = createGrainBitmap(64, a)
        assertEquals(64, bitmap.width)
        assertEquals(64, bitmap.height)
    }
}
