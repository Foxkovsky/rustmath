package org.rustmath.ui.motion

import androidx.compose.runtime.Composable
import androidx.compose.runtime.Immutable
import androidx.compose.runtime.remember
import androidx.compose.ui.hapticfeedback.HapticFeedback
import androidx.compose.ui.hapticfeedback.HapticFeedbackType
import androidx.compose.ui.platform.LocalHapticFeedback

/** Semantic tactile cues; each interaction class gets its own distinct feel. */
enum class FluidHaptic {
    /** Stepped selection, carousel detents, segment changes. */
    Tick,

    /** Dense scrubbing where many detents pass quickly. */
    FrequentTick,

    /** A drag or swipe crossed its commit threshold. */
    Threshold,

    /** An action committed or snapped into place. */
    Confirm,

    /** A hold gesture started. */
    LongPress,

    /** A hold or gesture was released without committing. */
    Release,

    /** A virtual keyboard key was typed. */
    KeyTap,
}

internal fun FluidHaptic.platformType(): HapticFeedbackType = when (this) {
    FluidHaptic.Tick -> HapticFeedbackType.SegmentTick
    FluidHaptic.FrequentTick -> HapticFeedbackType.SegmentFrequentTick
    FluidHaptic.Threshold -> HapticFeedbackType.GestureThresholdActivate
    FluidHaptic.Confirm -> HapticFeedbackType.Confirm
    FluidHaptic.LongPress -> HapticFeedbackType.LongPress
    FluidHaptic.Release -> HapticFeedbackType.GestureEnd
    FluidHaptic.KeyTap -> HapticFeedbackType.KeyboardTap
}

/** Thin semantic wrapper over the platform haptic engine. */
@Immutable
class FluidHaptics(private val feedback: HapticFeedback) {
    fun perform(cue: FluidHaptic) = feedback.performHapticFeedback(cue.platformType())

    fun tick() = perform(FluidHaptic.Tick)

    fun threshold() = perform(FluidHaptic.Threshold)

    fun confirm() = perform(FluidHaptic.Confirm)

    fun longPress() = perform(FluidHaptic.LongPress)

    fun release() = perform(FluidHaptic.Release)
}

@Composable
fun rememberFluidHaptics(): FluidHaptics {
    val feedback = LocalHapticFeedback.current
    return remember(feedback) { FluidHaptics(feedback) }
}
