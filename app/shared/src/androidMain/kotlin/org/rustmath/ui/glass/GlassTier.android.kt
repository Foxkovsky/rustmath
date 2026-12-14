package org.rustmath.ui.glass

import android.app.ActivityManager
import android.graphics.Bitmap
import android.graphics.RenderEffect as AndroidRenderEffect
import android.graphics.Shader
import android.os.Build
import androidx.annotation.RequiresApi
import androidx.compose.runtime.Composable
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.CompositingStrategy
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.graphics.RenderEffect
import androidx.compose.ui.graphics.asComposeRenderEffect
import androidx.compose.ui.graphics.asImageBitmap
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.Dp
import org.rustmath.ui.motion.LocalMotionScale
import java.util.concurrent.ConcurrentHashMap

@Composable
actual fun rememberPlatformGlassTier(): GlassTier {
    val context = LocalContext.current
    return remember(context) {
        val am = context.getSystemService(ActivityManager::class.java)
        val lowRam = am?.isLowRamDevice == true
        val perfClass = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S) {
            Api31GlassHelpers.mediaPerformanceClass()
        } else {
            0
        }
        val soc = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S) {
            Api31GlassHelpers.socModel()
        } else {
            ""
        }
        classifyGlassTier(
            sdkInt = Build.VERSION.SDK_INT,
            isLowRam = lowRam,
            mediaPerformanceClass = perfClass,
            socModel = soc,
        )
    }
}

actual fun trimPlatformGlassCaches() {
    AndroidBlurEffectCache.suspendAndClear()
}

actual fun resumePlatformGlassCaches() {
    AndroidBlurEffectCache.resume()
}

actual fun createGrainBitmap(size: Int, pixels: IntArray): ImageBitmap {
    val bitmap = Bitmap.createBitmap(pixels, size, size, Bitmap.Config.ARGB_8888)
    return bitmap.asImageBitmap()
}

@Composable
actual fun Modifier.modalBackdropLayer(
    inTransition: () -> Boolean,
    blurActive: Boolean,
    tier: GlassTier,
    fullRadius: Dp,
    downscaledRadius: Dp,
): Modifier {
    val motionScale = LocalMotionScale.current
    val radiusPx = with(LocalDensity.current) {
        (if (tier == GlassTier.FULL_BLUR) fullRadius else downscaledRadius).toPx()
    }
    val effect = if (blurActive && motionScale > 0f && tier != GlassTier.TINTED_TRANSLUCENT) {
        AndroidBlurEffectCache.blurEffectOrNull(radiusPx)
    } else {
        null
    }
    // Single stable graphicsLayer avoids nested full-screen FBOs and modifier-chain churn.
    // Reading AndroidBlurEffectCache.suspended inside graphicsLayer drops bound RenderEffects on onStop.
    return this.graphicsLayer {
        val activeEffect = if (AndroidBlurEffectCache.suspended.value) null else effect
        renderEffect = activeEffect
        compositingStrategy = if (activeEffect == null && inTransition()) {
            CompositingStrategy.Offscreen
        } else {
            CompositingStrategy.Auto
        }
    }
}

/**
 * Quantized Compose [RenderEffect] blur cache for Android 12+ (API 31+).
 * Values are stored as `Any` to avoid API-31 class verification issues on minSdk 24.
 */
object AndroidBlurEffectCache {
    private val cache = ConcurrentHashMap<Float, Any>()
    internal val suspended = mutableStateOf(false)

    fun blurEffectOrNull(radiusPx: Float): RenderEffect? {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.S || suspended.value) return null
        val quantized = quantizeBlurRadiusPx(radiusPx, Build.VERSION.SDK_INT) ?: return null
        return cache.computeIfAbsent(quantized) { q ->
            Api31GlassHelpers.createBlurEffect(q)
        } as RenderEffect
    }

    fun suspendAndClear() {
        suspended.value = true
        cache.clear()
    }

    fun resume() {
        suspended.value = false
    }

    fun clear() {
        cache.clear()
    }
}

@RequiresApi(Build.VERSION_CODES.S)
private object Api31GlassHelpers {
    fun mediaPerformanceClass(): Int = Build.VERSION.MEDIA_PERFORMANCE_CLASS

    fun socModel(): String = Build.SOC_MODEL.orEmpty()

    fun createBlurEffect(radiusPx: Float): RenderEffect =
        AndroidRenderEffect.createBlurEffect(radiusPx, radiusPx, Shader.TileMode.CLAMP).asComposeRenderEffect()
}
