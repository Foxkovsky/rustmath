package org.rustmath.editor

import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.headless.StrictKeyboardSession
import org.rustmath.model.LocaleDto
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class StrictKeyboardSessionTest {
    @Test
    fun rejectsOffTabTapsAndCheatTokens() {
        val s = StrictKeyboardSession(LocaleDto.EN)
        val offTab = s.executeSequence("TAP:SIN")
        assertFalse(offTab.ok)
        assertNotNull(offTab.error)

        val cheat = StrictKeyboardSession(LocaleDto.EN).executeSequence("hw:2x+3=7")
        assertFalse(cheat.ok)
    }

    @Test
    fun supportsTabsAutoReturnFlickLongPressAndMetrics() {
        val s = StrictKeyboardSession(LocaleDto.RU)
        // Enter `sin(x) = 1/2` strictly via real physical tabs & keys.
        val res = s.executeSequence(
            "TAB:FUNCTIONS TAP:SIN TAP:VAR_X CTRL:RIGHT TAP:EQ TAP:DIGIT_1 TAP:FRACTION TAP:DIGIT_2",
        )
        assertTrue(res.ok, res.error ?: "")
        assertEquals("{sin({x})=frac({1},{2})}", res.protocol)
        assertEquals(KeyboardTab.MAIN, res.activeTab)
        assertEquals(1, res.metrics.tabSwitches)
        assertTrue(res.metrics.taps >= 6)
    }

    @Test
    fun supportsAbcShiftGreekFlickAndLock() {
        val s = StrictKeyboardSession(LocaleDto.EN)
        val res = s.executeSequence("LOCK:ABC TAP_CHAR:a TAP:EQ FLICK_CHAR:t TAB:MAIN")
        assertTrue(res.ok, res.error ?: "")
        assertTrue(res.protocol.contains("a") && res.protocol.contains("θ"), res.protocol)
        assertEquals(1, res.metrics.flicks)
    }
}
