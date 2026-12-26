package org.rustmath.ui.glass

import androidx.compose.runtime.Composable
import androidx.compose.runtime.staticCompositionLocalOf
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.unit.Dp
import kotlin.math.roundToInt
import org.rustmath.ui.theme.FluidGlass

/**
 * Hardware capability tier for optical glass and blur effects.
 * Every expensive effect degrades cleanly on mid-range GPUs, older Android versions, or low-RAM devices.
 */
enum class GlassTier {
    /** Full-resolution optical glass with live blur, hairline highlight, and anti-banding grain. */
    FULL_BLUR,

    /** Quantized / radius-clamped blur tuned for mid-range 90-120 Hz GPUs and Android 12-14. */
    DOWNSCALED_BLUR,

    /** Zero-live-blur fallback: translucent tonal tint + physical hairline + subtle grain. */
    TINTED_TRANSLUCENT,
}

/** Active hardware glass tier provided near the app root. */
val LocalGlassTier = staticCompositionLocalOf { GlassTier.TINTED_TRANSLUCENT }

/** Routine blur radius cap (px) on Android 12-14 (API 31-34) to avoid multi-pass GPU stalls. */
const val ANDROID_12_TO_14_MAX_BLUR_PX: Float = 54f

/** Blur radii at or below this threshold drop the offscreen render effect completely. */
const val BLUR_IDLE_THRESHOLD_PX: Float = 0.5f

/** Detects the appropriate [GlassTier] for the current device and OS level. */
@Composable
expect fun rememberPlatformGlassTier(): GlassTier

/** Discards cached platform GPU blur/backdrop objects (called on Android `Activity.onStop`). */
expect fun trimPlatformGlassCaches()

/** Re-enables platform GPU blur/backdrop effects after returning from background (`Activity.onStart`). */
expect fun resumePlatformGlassCaches()

/** Builds a tileable `size x size` ARGB anti-banding grain bitmap from [pixels]. */
expect fun createGrainBitmap(size: Int, pixels: IntArray): ImageBitmap

/**
 * Single stable layer fusing modal receding offscreen caching and tier-aware quantized backdrop
 * blur so sheet transitions never stack two full-screen offscreen FBOs or churn the modifier chain.
 */
@Composable
expect fun Modifier.modalBackdropLayer(
    inTransition: () -> Boolean,
    blurActive: Boolean,
    tier: GlassTier,
    fullRadius: Dp = FluidGlass.FullRadius,
    downscaledRadius: Dp = FluidGlass.ReducedRadius,
): Modifier

/**
 * Pure tier classifier shared across platforms and unit tests.
 * Uses Android `MEDIA_PERFORMANCE_CLASS` and known flagship SoC tokens when available.
 */
fun classifyGlassTier(
    sdkInt: Int,
    isLowRam: Boolean,
    mediaPerformanceClass: Int,
    socModel: String,
): GlassTier {
    if (isLowRam || sdkInt < 31) return GlassTier.TINTED_TRANSLUCENT
    if (mediaPerformanceClass >= 31 || isFlagshipSoc(socModel)) return GlassTier.FULL_BLUR
    return GlassTier.DOWNSCALED_BLUR
}

internal fun isFlagshipSoc(socModel: String): Boolean {
    val norm = socModel.trim().uppercase()
    if (norm.isEmpty()) return false
    val compact = norm.replace(" ", "").replace("-", "").replace("_", "")
    return FLAGSHIP_SOC_TOKENS.any { token -> compact.contains(token) }
}

private val FLAGSHIP_SOC_TOKENS = arrayOf(
    "SM8",
    "SM9",
    "MT69",
    "EXYNOS2",
    "TENSORG3",
    "TENSORG4",
    "TENSORG5",
    "ZUMA",
    "LAGUNA",
)

/**
 * Quantizes a blur radius into coarse cache buckets (`0.5 px` <= 16, `1 px` <= 32, `2 px` <= 64,
 * `4 px` above) so GPU scratch targets are reused instead of reallocated. Returns `null` when
 * [rawPx] is non-finite or `<= 0.5f`. Clamps routine radii to `<= 54 px` on API 31..34.
 */
fun quantizeBlurRadiusPx(rawPx: Float, apiLevel: Int = 35): Float? {
    if (!rawPx.isFinite() || rawPx <= BLUR_IDLE_THRESHOLD_PX) return null
    val clamped = if (apiLevel in 31..34) rawPx.coerceAtMost(ANDROID_12_TO_14_MAX_BLUR_PX) else rawPx
    val step = when {
        clamped <= 16f -> 0.5f
        clamped <= 32f -> 1f
        clamped <= 64f -> 2f
        else -> 4f
    }
    return ((clamped / step).roundToInt() * step).coerceAtLeast(step)
}

/** Hermite smoothstep `3t^2 - 2t^3` clamped to `[0, 1]`. */
fun smoothstep(t: Float): Float {
    val x = t.coerceIn(0f, 1f)
    return x * x * (3f - 2f * x)
}

/**
 * Generates a multi-stop smoothstep alpha gradient so partial scrims and blur ramps never show a
 * hard start or end seam. Keeps hue constant and modulates only alpha.
 */
fun smoothstepGradientStops(
    baseColor: Color,
    maxAlpha: Float,
    steps: Int = 9,
    reverse: Boolean = false,
): Array<Pair<Float, Color>> {
    val count = steps.coerceAtLeast(2)
    val peak = maxAlpha.coerceIn(0f, 1f)
    return Array(count) { i ->
        val frac = i.toFloat() / (count - 1).toFloat()
        val curved = smoothstep(if (reverse) 1f - frac else frac)
        frac to baseColor.copy(alpha = peak * curved)
    }
}

/**
 * Deterministic `size x size` monochrome noise tile (white/black pixels with random alpha) for
 * compositing over dark frosted glass at ~3.5% opacity to prevent 8-bit gradient banding.
 */
fun generateGrainArgbPixels(size: Int = 64, seed: Long = 0x51A7F3C9L): IntArray {
    val dim = size.coerceAtLeast(4)
    val out = IntArray(dim * dim)
    // xorshift64* gives fast, reproducible, platform-independent noise with zero allocations.
    var state = if (seed == 0L) 0x9E3779B97F4A7C15UL else seed.toULong()
    for (i in out.indices) {
        state = state xor (state shr 12)
        state = state xor (state shl 25)
        state = state xor (state shr 27)
        val mixed = state * 0x2545F4914F6CDD1DUL
        val bits = (mixed shr 32).toInt()
        val alpha = bits and 0xFF
        val luma = if ((bits and 0x100) != 0) 0xFF else 0x00
        out[i] = (alpha shl 24) or (luma shl 16) or (luma shl 8) or luma
    }
    return out
}
