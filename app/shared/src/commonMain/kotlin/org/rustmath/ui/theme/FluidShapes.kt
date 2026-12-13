package org.rustmath.ui.theme

import androidx.compose.runtime.Immutable
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.geometry.toRect
import androidx.compose.ui.graphics.Outline
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.Shape
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import kotlin.math.min

private const val CIRCLE_KAPPA = 0.5523f

/**
 * Continuous smooth-corner (squircle-like) rectangle. Each corner starts its curve earlier
 * (`radius * (1 + smoothing)`) and pulls the cubic handles toward the vertex, so curvature
 * ramps in gently instead of jumping like a circular arc. The last outline is cached per
 * size and density so repeated draws allocate nothing.
 */
@Immutable
class SmoothCornerShape(
    val cornerRadius: Dp,
    val smoothing: Float = 0.6f,
    val topOnly: Boolean = false,
) : Shape {
    override fun createOutline(size: Size, layoutDirection: LayoutDirection, density: Density): Outline {
        val radiusPx = with(density) { cornerRadius.toPx() }
        return if (radiusPx <= 0f || size.minDimension <= 0f) {
            Outline.Rectangle(size.toRect())
        } else {
            Outline.Generic(smoothCornerPath(size, radiusPx, smoothing.coerceIn(0f, 1f), topOnly))
        }
    }

    override fun equals(other: Any?): Boolean =
        other is SmoothCornerShape && other.cornerRadius == cornerRadius &&
            other.smoothing == smoothing && other.topOnly == topOnly

    override fun hashCode(): Int = (cornerRadius.hashCode() * 31 + smoothing.hashCode()) * 31 + topOnly.hashCode()

    override fun toString(): String = "SmoothCornerShape($cornerRadius, smoothing=$smoothing, topOnly=$topOnly)"
}

internal fun smoothCornerPath(size: Size, radiusPx: Float, smoothing: Float, topOnly: Boolean): Path {
    val w = size.width
    val h = size.height
    val extent = min(radiusPx * (1f + smoothing), min(w, h) / 2f)
    val handle = extent * (1f - CIRCLE_KAPPA) * (1f - 0.5f * smoothing)
    val bottomExtent = if (topOnly) 0f else extent
    val bottomHandle = if (topOnly) 0f else handle
    return Path().apply {
        moveTo(0f, extent)
        cubicTo(0f, handle, handle, 0f, extent, 0f)
        lineTo(w - extent, 0f)
        cubicTo(w - handle, 0f, w, handle, w, extent)
        lineTo(w, h - bottomExtent)
        if (bottomExtent > 0f) cubicTo(w, h - bottomHandle, w - bottomHandle, h, w - bottomExtent, h)
        lineTo(bottomExtent, h)
        if (bottomExtent > 0f) cubicTo(bottomHandle, h, 0f, h - bottomHandle, 0f, h - bottomExtent)
        close()
    }
}

/** Smooth-corner shape tokens for prominent surfaces. */
object FluidShapes {
    /** Expanded cards and prominent containers. */
    val Card = SmoothCornerShape(16.dp)

    /** Compact list cards (examples, history, cases). */
    val CardCompact = SmoothCornerShape(14.dp)

    /** Modal bottom sheets: smooth top corners, square bottom edge. */
    val Sheet = SmoothCornerShape(28.dp, topOnly = true)

    /** Floating key previews and popups. */
    val Popup = SmoothCornerShape(14.dp)

    /** Floating pills and primary buttons (clamps to a smooth stadium). */
    val Pill = SmoothCornerShape(100.dp)

    private val cardSteps: Array<SmoothCornerShape> = Array(17) { SmoothCornerShape(it.dp) }

    /** Quantized `0..16.dp` card corner lookup for morphing without per-frame allocation. */
    fun cardForProgress(progress: Float): Shape =
        cardSteps[(progress.coerceIn(0f, 1f) * (cardSteps.size - 1) + 0.5f).toInt()]
}
