package org.rustmath.ui.math

import androidx.compose.foundation.layout.Column
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.sp
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.ui.UiScene

class FormulaScaleTest {
    private fun measure(script: String, scale: Float): Map<String, Rect> {
        val root = HeadlessEditorSession().apply { runScript(script) }.state.root
        val bounds = mutableMapOf<String, Rect>()
        UiScene(density = 2f, fontScale = scale, width = 720) {
            MathFormulaView(root, baseFontSize = 28.sp, onInspectBounds = { name, rect -> bounds[name] = rect })
        }.use { it.render() }
        return bounds
    }

    @Test
    fun slotsAndParensGrowWithTheGlyphs() {
        for ((script, tag) in listOf("" to "slot:root", "( x )" to "tok:root#0:(")) {
            val small = measure(script, 1f).getValue(tag)
            val large = measure(script, 1.8f).getValue(tag)
            assertEquals(1.8f, large.width / small.width, 0.1f, "$tag width")
            assertEquals(1.8f, large.height / small.height, 0.1f, "$tag height")
        }
    }

    @Test
    fun editorAndDisplayShareGlyphMetrics() {
        val x = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "x"))
        val two = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "2"))
        val cases = listOf(
            "x / 2" to DisplayNodeKindDto.Frac(x, two),
            "sqrt x" to DisplayNodeKindDto.Root(null, x),
            "x ^ 2" to DisplayNodeKindDto.Pow(x, two),
            "( x )" to DisplayNodeKindDto.Delimited(DelimKindDto.PAREN, x),
        )
        for (scale in listOf(1f, 1.8f)) {
            for ((script, display) in cases) {
                val root = HeadlessEditorSession().apply { runScript(script) }.state.root
                var edit = IntSize.Zero
                var read = IntSize.Zero
                UiScene(density = 2f, fontScale = scale, width = 720) {
                    Column {
                        MathFormulaView(root, baseFontSize = 28.sp, modifier = Modifier.onSizeChanged { edit = it })
                        DisplayFormulaView(DisplayNodeDto(display), 28.sp, Color.Black, Modifier.onSizeChanged { read = it })
                    }
                }.use { it.render() }
                assertTrue(edit.height > 0)
                assertEquals(edit.height, read.height, "$script at $scale")
                // Editable tokens have a small side bearing for caret stops.
                assertTrue(abs(edit.width - read.width) <= 5, "$script at $scale: $edit vs $read")
            }
        }
    }

    @Test
    fun nestedScriptsUseTheSameDepthAndStayReadable() {
        val style = DisplayStyle(28.sp, Color.Black, LocaleDto.EN)
        assertEquals(28 * FormulaLayoutMetrics.scaleFor(1, 1), style.nestedFraction.script.fontSize.value, 0.01f)
        assertEquals(style.nestedFraction.script.fontSize, style.script.nestedFraction.fontSize)
        assertTrue(style.script.script.script.script.fontSize.value >= 11f)
    }
}
