package org.rustmath.ui.theme

import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.dp

internal object FluidGlass {
    val FullRadius = 6.dp
    val ReducedRadius = 3.dp
    const val Grain = 0.035f
    const val RimWidthPx = 2f
    const val LightRim = 0.14f
    const val DarkRim = 0.08f

    fun rim(dark: Boolean, alpha: Float) = if (dark) {
        Color.White.copy(alpha = alpha)
    } else {
        Color.Black.copy(alpha = alpha * 0.55f)
    }

    fun opacity(dark: Boolean, tintedOnly: Boolean): Float = when {
        tintedOnly -> 0.98f
        dark -> 0.90f
        else -> 0.96f
    }
}
