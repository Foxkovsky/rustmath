package org.rustmath.ui.glass

import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.BlurEffect
import androidx.compose.ui.graphics.CompositingStrategy
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.graphics.TileMode
import androidx.compose.ui.graphics.asComposeImageBitmap
import androidx.compose.ui.graphics.graphicsLayer
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.Dp
import org.jetbrains.skia.Bitmap
import org.jetbrains.skia.ColorAlphaType
import org.jetbrains.skia.ImageInfo
import org.rustmath.ui.motion.LocalMotionScale

@Composable
actual fun rememberPlatformGlassTier(): GlassTier = GlassTier.FULL_BLUR

actual fun trimPlatformGlassCaches() = Unit

actual fun resumePlatformGlassCaches() = Unit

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
    val quantized = if (blurActive && motionScale > 0f && tier != GlassTier.TINTED_TRANSLUCENT) {
        quantizeBlurRadiusPx(radiusPx, apiLevel = 35)
    } else {
        null
    }
    val effect = remember(quantized) { quantized?.let { q -> BlurEffect(q, q, TileMode.Clamp) } }
    return this.graphicsLayer {
        renderEffect = effect
        compositingStrategy = if (effect == null && inTransition()) {
            CompositingStrategy.Offscreen
        } else {
            CompositingStrategy.Auto
        }
    }
}

actual fun createGrainBitmap(size: Int, pixels: IntArray): ImageBitmap {
    val bytes = ByteArray(pixels.size * 4)
    for (i in pixels.indices) {
        val argb = pixels[i]
        val alpha = (argb ushr 24) and 0xFF
        val luma = argb and 0xFF
        // Premultiply monochrome RGB channels for Skia N32 PREMUL (BGRA on little-endian hosts).
        val premul = ((luma * alpha + 127) / 255).toByte()
        val base = i * 4
        bytes[base] = premul
        bytes[base + 1] = premul
        bytes[base + 2] = premul
        bytes[base + 3] = alpha.toByte()
    }
    val skiaBitmap = Bitmap()
    skiaBitmap.allocPixels(ImageInfo.makeN32(size, size, ColorAlphaType.PREMUL))
    skiaBitmap.installPixels(bytes)
    skiaBitmap.setImmutable()
    return skiaBitmap.asComposeImageBitmap()
}
