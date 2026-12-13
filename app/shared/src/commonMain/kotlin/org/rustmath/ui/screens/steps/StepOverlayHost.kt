package org.rustmath.ui.screens.steps

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.core.MutableTransitionState
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.slideInHorizontally
import androidx.compose.animation.slideOutHorizontally
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.unit.IntOffset
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.ProvideBackgroundObscured
import org.rustmath.ui.motion.recedeWhileTransitioning

/**
 * Hosts a full-width slide-over [overlay] above a receding [background]. While the overlay
 * moves (`0 < progress < 1`) the background is cached in one offscreen texture; at rest it
 * returns to normal compositing. The background is marked obscured while the overlay shows.
 */
@Composable
internal fun SlideOverOverlayHost(
    overlayVisible: Boolean,
    modifier: Modifier = Modifier,
    background: @Composable () -> Unit,
    overlay: @Composable () -> Unit,
) {
    val visibleState = remember { MutableTransitionState(overlayVisible) }
    visibleState.targetState = overlayVisible
    val motionScale = LocalMotionScale.current
    val slide = FluidMotion.NavSlide.spec(motionScale, IntOffset.VisibilityThreshold)
    val fade = FluidMotion.NavFade.float(motionScale)

    Box(modifier = modifier.fillMaxSize()) {
        Box(modifier = Modifier.fillMaxSize().recedeWhileTransitioning { !visibleState.isIdle }) {
            ProvideBackgroundObscured(obscured = overlayVisible, content = background)
        }
        AnimatedVisibility(
            visibleState = visibleState,
            enter = slideInHorizontally(slide) { it } + fadeIn(fade),
            exit = slideOutHorizontally(slide) { it } + fadeOut(fade),
        ) {
            overlay()
        }
    }
}
