package org.rustmath.ui

import androidx.activity.BackEventCompat
import androidx.activity.compose.PredictiveBackHandler
import androidx.compose.animation.core.Animatable
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.graphicsLayer
import kotlin.math.abs
import kotlinx.coroutines.CoroutineStart
import kotlinx.coroutines.launch
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.theme.FluidShapes

@Composable
internal actual fun Modifier.platformBackHandler(onBack: (() -> Unit)?): Modifier {
    val currentBack by rememberUpdatedState(onBack)
    val motion by rememberUpdatedState(LocalMotionScale.current)
    val progress = remember { Animatable(0f) }
    val scope = rememberCoroutineScope()
    PredictiveBackHandler(enabled = onBack != null) { events ->
        val action = currentBack
        try {
            events.collect { event ->
                val sign = if (event.swipeEdge == BackEventCompat.EDGE_LEFT) 1f else -1f
                progress.snapTo(if (motion > 0f) sign * event.progress.coerceIn(0f, 1f) else 0f)
            }
        } finally {
            // Cancellation also ends the gesture coroutine. A new snap interrupts this spring.
            if (progress.value != 0f) {
                scope.launch(start = CoroutineStart.UNDISPATCHED) {
                    progress.animateTo(0f, FluidMotion.NavSlide.float(motion))
                }
            }
        }
        // Hardware Back completes with no events. Cancellation never reaches this point.
        if (action != null && action == currentBack) action()
    }
    return graphicsLayer {
        val delta = progress.value
        scaleX = 1f - FluidMotion.BackScale * abs(delta)
        scaleY = scaleX
        translationX = size.width * FluidMotion.BackShift * delta
        shape = FluidShapes.Panel
        clip = delta != 0f
    }
}
