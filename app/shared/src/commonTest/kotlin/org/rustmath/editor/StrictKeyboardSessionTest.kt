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

    @Test
    fun supportsPercentAndNumberTheoryKeysInRuAndEn() {
        val pct = StrictKeyboardSession(LocaleDto.RU).executeSequence(
            "TAP:DIGIT_1 TAP:DIGIT_5 LP:DECIMAL:1 TAP:MUL TAP:DIGIT_2 TAP:DIGIT_4 TAP:DIGIT_0",
        )
        assertTrue(pct.ok, pct.error ?: "")
        assertEquals("{percent({15})*240}", pct.protocol)

        val gcd = StrictKeyboardSession(LocaleDto.RU).executeSequence(
            "TAB:FUNCTIONS LP:FACTORIAL:2 TAP:DIGIT_4 TAP:DIGIT_8 LP:DECIMAL:0 TAP:DIGIT_1 TAP:DIGIT_8",
        )
        assertTrue(gcd.ok, gcd.error ?: "")
        assertEquals("{gcd({48},{18})}", gcd.protocol)

        val lcm = StrictKeyboardSession(LocaleDto.EN).executeSequence(
            "TAB:FUNCTIONS LP:FACTORIAL:3 TAP:DIGIT_1 TAP:DIGIT_2 LP:DECIMAL:0 TAP:DIGIT_1 TAP:DIGIT_8 LP:DECIMAL:0 TAP:DIGIT_3 TAP:DIGIT_0",
        )
        assertTrue(lcm.ok, lcm.error ?: "")
        assertEquals("{lcm({12},{18},{30})}", lcm.protocol)

        val pf = StrictKeyboardSession(LocaleDto.RU).executeSequence(
            "TAB:FUNCTIONS LP:FACTORIAL:5 TAP:DIGIT_3 TAP:DIGIT_6 TAP:DIGIT_0",
        )
        assertTrue(pf.ok, pf.error ?: "")
        assertEquals("{prime_factor({360})}", pf.protocol)

        val lu = StrictKeyboardSession(LocaleDto.RU).executeSequence(
            "TAB:FUNCTIONS LP:MATRIX_2X2:1 TAB:FUNCTIONS TAP:MATRIX_2X2 TAP:DIGIT_2 CTRL:RIGHT TAP:DIGIT_3 CTRL:RIGHT TAP:DIGIT_4 CTRL:RIGHT TAP:DIGIT_7",
        )
        assertTrue(lu.ok, lu.error ?: "")
        assertEquals("{lu({mat({mat_row({2},{3})},{mat_row({4},{7})})})}", lu.protocol)

        val taylor = StrictKeyboardSession(LocaleDto.EN).executeSequence(
            "TAB:FUNCTIONS FLICK:SIGMA TAB:FUNCTIONS TAP:SIN TAP:VAR_X CTRL:RIGHT LP:DECIMAL:0 TAP:VAR_X LP:DECIMAL:0 TAP:DIGIT_0 LP:DECIMAL:0 TAP:DIGIT_5",
        )
        assertTrue(taylor.ok, taylor.error ?: "")
        assertEquals("{taylor({sin({x})},{x},{0},{5})}", taylor.protocol)
    }
}
