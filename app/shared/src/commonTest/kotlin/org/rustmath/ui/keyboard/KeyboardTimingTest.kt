package org.rustmath.ui.keyboard

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.cancelAndJoin
import kotlinx.coroutines.launch
import kotlinx.coroutines.test.advanceTimeBy
import kotlinx.coroutines.test.currentTime
import kotlinx.coroutines.test.runTest
import org.rustmath.ui.motion.KeyGestureTiming

@OptIn(ExperimentalCoroutinesApi::class)
class KeyboardTimingTest {
    @Test
    fun onlyEraseAcceleratesAndBothStopAtRelease() = runTest {
        val erase = mutableListOf<Long>()
        val trackpad = mutableListOf<Long>()
        val deleteKey = launch { KeyGestureTiming.Erase.run { erase += currentTime } }
        val arrows = launch { KeyGestureTiming.Trackpad.run { trackpad += currentTime } }
        advanceTimeBy(950L)
        deleteKey.cancelAndJoin()
        arrows.cancelAndJoin()
        advanceTimeBy(500L)
        assertEquals(listOf(360L, 455L, 550L, 645L, 740L, 835L, 880L, 925L), erase)
        assertEquals(listOf(320L, 405L, 490L, 575L, 660L, 745L, 830L, 915L), trackpad)
    }
}
