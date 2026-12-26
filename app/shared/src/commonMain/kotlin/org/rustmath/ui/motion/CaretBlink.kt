package org.rustmath.ui.motion

import androidx.compose.animation.core.Animatable
import androidx.compose.animation.core.tween
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.remember
import kotlinx.coroutines.delay
import org.rustmath.editor.model.Cursor
import org.rustmath.ui.theme.FluidEmphasis

/** A quiet period after input, then a periodic blink. No clock runs off focus or behind sheets. */
@Composable
internal fun rememberCaretBlinkAlpha(activeCursor: Cursor?): () -> Float {
    if (activeCursor == null) return { 0f }
    if (LocalMotionScale.current <= 0f || LocalBackgroundObscured.current) return { 1f }
    val alpha = remember { Animatable(1f) }
    LaunchedEffect(activeCursor) {
        alpha.snapTo(1f)
        delay(FluidMotion.CARET_HOLD_MS)
        val halfCycle = tween<Float>(durationMillis = FluidMotion.CARET_HALF_CYCLE_MS)
        while (true) {
            alpha.animateTo(FluidEmphasis.CaretDim, halfCycle)
            alpha.animateTo(1f, halfCycle)
        }
    }
    return { alpha.value }
}
