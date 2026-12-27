package org.rustmath.ui

import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.cancel
import kotlinx.coroutines.test.StandardTestDispatcher
import org.rustmath.model.LocaleDto
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.InputScreen

class AdaptiveInputTest {
    @Test
    fun shortWindowsShowTheFormulaAndAllKeyboardRowsTogether() {
        val scope = CoroutineScope(StandardTestDispatcher())
        try {
            verifyShortWindows(scope)
        } finally {
            scope.cancel()
        }
    }

    private fun verifyShortWindows(scope: CoroutineScope) {
        for (locale in listOf(LocaleDto.RU, LocaleDto.AR)) {
            val text = uiStringsFor(locale)
            val state = RustMathController(scope, systemLocale = locale, storage = object : StateStorage {
                override fun readText(key: String) = null
                override fun writeText(key: String, value: String) = Unit
            })
            for ((width, height) in listOf(640 to 320, 640 to 272, 600 to 248, 600 to 240)) {
                UiScene(width = width, height = height, fontScale = 2f, locale = locale) {
                    InputScreen(state, text, {}, {}, {}, {})
                }.use { ui ->
                    ui.render()
                    fun editor() = ui.nodes.single {
                        text.formulaEditorLabel in it.config.getOrNull(SemanticsProperties.ContentDescription).orEmpty()
                    }.boundsInRoot
                    val area = editor()
                    val first = ui.button("9").boundsInRoot
                    val last = ui.button(text.backspaceLabel).boundsInRoot
                    assertTrue(area.height >= 32f && area.width > 0, "Hidden editor $area at $height")
                    assertTrue(first.height >= 48f && first.width >= 48f && first.top >= 0, "Clipped first key $first")
                    assertTrue(last.height >= 48f && last.width >= 48f && last.bottom <= height, "Clipped last key $last")
                    assertTrue(if (locale == LocaleDto.AR) area.left >= first.right else area.right <= first.left)
                    assertTrue(ui.button("7").boundsInRoot.left < first.left)
                    ui.button("7").click()
                    ui.render()
                    assertTrue(editor().height >= 32f, "Clipped editor after typing at $height")
                    ui.button("9").click()
                    ui.render()
                    assertEquals(2, state.editorState.cursor.index)
                    ui.button(text.undoLabel).click()
                    ui.render()
                    assertTrue(state.editorState.isEmpty, "Undo the digit run")
                    ui.button(text.toggleKeyboardLabel).click()
                    ui.render()
                    assertFalse(state.keyboardVisible)
                    assertTrue(editor().height > 0)
                    ui.button(text.toggleKeyboardLabel).click()
                    ui.render()
                    assertTrue(state.keyboardVisible)
                    assertTrue(ui.button(text.backspaceLabel).boundsInRoot.height >= 48f)
                }
            }
        }
    }
}
