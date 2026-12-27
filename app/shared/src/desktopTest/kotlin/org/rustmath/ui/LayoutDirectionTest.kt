package org.rustmath.ui

import androidx.compose.foundation.layout.Column
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.layout.layout
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.sp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.keyboard.MathKeyboard
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.FormulaViewport
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.math.mathRunEnd

class LayoutDirectionTest {
    @Test
    fun selectedLanguageOverridesHostButMathSurfacesStayLeftToRight() {
        val editor = HeadlessEditorSession()
        val directions = mutableMapOf<String, LayoutDirection>()
        val keys = mutableMapOf<String, Rect>()
        fun probe(name: String) = Modifier.layout { measurable, constraints ->
            directions[name] = layoutDirection
            val child = measurable.measure(constraints)
            layout(child.width, child.height) { child.place(0, 0) }
        }

        val scene = ImageComposeScene(width = 480, height = 900, density = Density(1f)) {
            ProvideAppLocale(LocaleDto.AR) {
                Column(probe("app")) {
                    val locale = LocalFormulaLocale.current
                    assertEquals(LocaleDto.AR, locale)
                    DisplayFormulaView(
                        DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "12")),
                        20.sp, Color.Black, probe("answer"),
                    )
                    FormulaViewport(
                        editor.state.root, editor.state.cursor, editor.state.selection, false,
                        { _, _ -> }, { _, _ -> }, { _, _ -> }, editorModifier = probe("editor"),
                        statusHeader = { Column(probe("header")) {} },
                    )
                    MathKeyboard(
                        KeyboardTab.MAIN, locale, InputValidation.Empty, editor.capabilities(), true,
                        uiStringsFor(locale), {}, {}, {}, {}, probe("keyboard"),
                        onInspectKeyBounds = { name, bounds -> keys[name] = bounds },
                    )
                    CompositionLocalProvider(LocalLayoutDirection provides LayoutDirection.Rtl) {
                        ProvideAppLocale(LocaleDto.EN) { Column(probe("english")) {} }
                    }
                }
            }
        }
        try {
            scene.render(nanoTime = 0L)
            assertEquals(LayoutDirection.Rtl, directions["app"])
            assertEquals(LayoutDirection.Rtl, directions["header"])
            assertEquals(LayoutDirection.Rtl, directions["keyboard"])
            assertTrue(keys.getValue("DIGIT_7").right < keys.getValue("DIGIT_9").left)
            for (name in listOf("answer", "editor", "english")) {
                assertEquals(LayoutDirection.Ltr, directions[name], name)
            }
        } finally {
            scene.close()
        }
    }

    @Test
    fun freeVariableNotesWrapWithTheirClosingParenthesis() {
        val x = TextSpanDto.Math(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "x")))
        val y = TextSpanDto.Math(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, "y")))
        for (prefix in listOf(" (free: ", " (свободные: ", " (حرة: ", " (自由：")) {
            val free = listOf(x, TextSpanDto.Text(prefix), y, TextSpanDto.Text(")"), TextSpanDto.Text(", "), x)
            assertEquals(1, free.mathRunEnd(0))
            assertEquals(4, free.mathRunEnd(1), prefix)
            val pair = listOf(TextSpanDto.Text(prefix), x, TextSpanDto.Text(", "), y, TextSpanDto.Text(")"))
            assertEquals(5, pair.mathRunEnd(0))
            assertEquals(0, pair.dropLast(1).mathRunEnd(0))
        }
        // A running sentence is still breakable prose even when it contains a formula.
        val ordinary = listOf(TextSpanDto.Text("Assume ("), x, TextSpanDto.Text(")"))
        assertEquals(0, ordinary.mathRunEnd(0))
    }

    @Test
    fun rowOperationAndImplicationArrowsStayGroupedInOneLtrRun() {
        val m = { label: String ->
            TextSpanDto.Math(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, label)))
        }
        val rowOps = listOf(
            m("R1"), TextSpanDto.Text(" ← "), m("R1/4"),
            TextSpanDto.Text("; "),
            m("R2"), TextSpanDto.Text(" ← "), m("R2-2R1"),
        )
        assertEquals(3, rowOps.mathRunEnd(0))
        assertEquals(3, rowOps.mathRunEnd(3))
        assertEquals(7, rowOps.mathRunEnd(4))

        val eigen = listOf(
            m("λ=1"), TextSpanDto.Text(": "), m("(A-I)v=0"),
            TextSpanDto.Text(" ⇒ "), m("y=-x"), TextSpanDto.Text(", "), m("x=1"),
            TextSpanDto.Text("; "),
            m("λ=3"), TextSpanDto.Text(": "), m("(A-3I)v=0"),
        )
        assertEquals(7, eigen.mathRunEnd(0))
        assertEquals(11, eigen.mathRunEnd(8))

        val eigenPair = listOf(m("v"), TextSpanDto.Text(" = "), m("[1;-1]"))
        assertEquals(3, eigenPair.mathRunEnd(0))

        val intercept = listOf(TextSpanDto.Text("; f(0) = "), m("3"))
        assertEquals(2, intercept.mathRunEnd(0))

        val scene = ImageComposeScene(width = 420, height = 160, density = Density(1f)) {
            ProvideAppLocale(LocaleDto.AR) {
                TextSpansView(
                    spans = rowOps,
                    textStyle = androidx.compose.ui.text.TextStyle(fontSize = 14.sp),
                    mathFontSize = 14.sp,
                    textColor = Color.Black,
                )
            }
        }
        try {
            scene.render(nanoTime = 0L)
        } finally {
            scene.close()
        }
    }
}
