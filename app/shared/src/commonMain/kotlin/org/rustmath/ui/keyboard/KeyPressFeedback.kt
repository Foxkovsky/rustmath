package org.rustmath.ui.keyboard

import androidx.compose.runtime.Stable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import org.rustmath.ui.motion.FluidMotion
import kotlin.time.TimeMark
import kotlin.time.TimeSource

/**
 * Visual-only pressed highlight with a minimum on-screen time, so a tap whose press and
 * release land in the same frame still flashes the key. Hit-testing and commits never read it.
 */
@Stable
internal class KeyPressFeedback(private val scope: CoroutineScope) {
    var highlightedSlot: Int? by mutableStateOf(null)
        private set

    private var pressMark: TimeMark? = null
    private var clearJob: Job? = null

    fun onActivePress(press: ActiveKeyPress?) {
        if (press == null) onRelease() else onPress(press.slotId)
    }

    fun clear() {
        clearJob?.cancel()
        clearJob = null
        highlightedSlot = null
        pressMark = null
    }

    private fun onPress(slotId: Int) {
        if (highlightedSlot == slotId && clearJob == null) return
        clearJob?.cancel()
        clearJob = null
        highlightedSlot = slotId
        pressMark = TimeSource.Monotonic.markNow()
    }

    private fun onRelease() {
        val slot = highlightedSlot ?: return
        if (clearJob != null) return
        val heldMs = pressMark?.elapsedNow()?.inWholeMilliseconds ?: FluidMotion.PRESS_FEEDBACK_FLOOR_MS
        val remaining = FluidMotion.PRESS_FEEDBACK_FLOOR_MS - heldMs
        if (remaining <= 0L) {
            highlightedSlot = null
            return
        }
        clearJob = scope.launch {
            delay(remaining)
            if (highlightedSlot == slot) highlightedSlot = null
            clearJob = null
        }
    }
}
