package org.rustmath.ui.motion

import kotlinx.coroutines.currentCoroutineContext
import kotlinx.coroutines.delay
import kotlinx.coroutines.isActive

/** Input timing follows real time even when visual motion is disabled. */
internal object KeyGestureTiming {
    val Trackpad = HoldRepeat(startMs = 320, intervalMs = 85)
    val Erase = HoldRepeat(startMs = 360, intervalMs = 95, fastMs = 45, accelerateAfter = 6)
    private const val VARIANT_HOLD_MS = 280L

    suspend fun awaitVariants() = delay(VARIANT_HOLD_MS)
}

internal class HoldRepeat(
    private val startMs: Long,
    private val intervalMs: Long,
    private val fastMs: Long = intervalMs,
    private val accelerateAfter: Int = Int.MAX_VALUE,
) {
    suspend fun run(action: () -> Unit) {
        delay(startMs)
        var count = 0
        while (currentCoroutineContext().isActive) {
            action()
            count++
            delay(if (count >= accelerateAfter) fastMs else intervalMs)
        }
    }
}
