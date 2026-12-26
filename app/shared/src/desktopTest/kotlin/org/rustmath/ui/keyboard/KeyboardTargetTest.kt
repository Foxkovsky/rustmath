package org.rustmath.ui.keyboard

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.size
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.semantics.SemanticsActions
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import androidx.compose.ui.text.TextLayoutResult
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.TestCoroutineScheduler
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.headless.MathKeyboardLayouts
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.LocaleDto
import org.rustmath.ui.UiScene
import org.rustmath.ui.button
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

class KeyboardTargetTest {
    @Test
    fun largePrintKeysFitTheWholeGlyphAndItsFlickHint() {
        val samples = listOf("x", "□²", "d/dx", "sin⁻¹", "Тейлор", "arccos", "log₁₀", "∫ₐᵇ", "³√", "تايلور")
        UiScene(density = 2f, fontScale = 2f, width = 320, height = 600) {
            Column {
                for (label in samples) {
                    Box(Modifier.size(40.dp, 18.dp)) {
                        KeyText(label, Color.Black, 11.sp, FontWeight.Medium)
                    }
                    Box(Modifier.size(44.dp, 22.dp)) {
                        KeyText(label, Color.Black, 18.sp, FontWeight.SemiBold)
                    }
                }
            }
        }.use { ui ->
            ui.render()
            val labels = ui.nodes.filter { SemanticsActions.GetTextLayoutResult in it.config }
            assertEquals(samples.size * 2, labels.size)
            for ((index, node) in labels.withIndex()) {
                val layouts = mutableListOf<TextLayoutResult>()
                assertTrue(node.config[SemanticsActions.GetTextLayoutResult].action!!.invoke(layouts))
                val layout = layouts.single()
                val label = samples[index / 2]
                val width = if (index % 2 == 0) 40 else 44
                val height = if (index % 2 == 0) 18 else 22
                val bounds = node.boundsInRoot
                val note = "$label in $bounds, size ${layout.size}, left ${layout.getLineLeft(0)}, right ${layout.getLineRight(0)}"
                assertEquals(label.length, layout.getLineEnd(0, visibleEnd = true), note)
                assertTrue(layout.getLineRight(0) - layout.getLineLeft(0) <= layout.size.width + 1f, note)
                assertTrue(layout.getLineBottom(0) <= layout.size.height + 1f, note)
                assertTrue(bounds.height > 0 && bounds.height <= height * ui.density + 1f, note)
                assertTrue(bounds.width > 0 && bounds.width <= width * ui.density + 1f, note)
            }
        }
    }

    private val caps = MathEditorEngine.capabilities(EditorState.EMPTY).copy(canRedo = true, canUndo = true)

    private fun keyboard(
        locale: LocaleDto,
        tab: KeyboardTab,
        onCommand: (EditorCommand) -> Unit = {},
        onBound: (String, Rect) -> Unit = { _, _ -> },
    ) = UiScene(locale = locale, width = 320, height = 600, fontScale = 1.4f, density = 2f) {
        MathKeyboard(
            tab, locale, InputValidation.Empty, caps, false, uiStringsFor(locale),
            onSelectTab = {}, onCommand = onCommand, onJumpEmptySlot = {}, onEnterAction = {},
            onInspectKeyBounds = onBound,
        )
    }

    @Test
    fun narrowNumericAndFunctionSheetsHaveUnambiguousTargets() {
        for (tab in listOf(KeyboardTab.MAIN, KeyboardTab.FUNCTIONS)) {
            val rects = mutableListOf<Rect>()
            keyboard(LocaleDto.RU, tab, onBound = { _, rect -> rects.add(rect) }).use { ui ->
                ui.render()
                val keys = rects.distinct()
                assertEquals(29, keys.size)
                for ((i, key) in keys.withIndex()) {
                    assertTrue(key.width >= 48f * ui.density && key.height >= 48f * ui.density, "$tab key $i: $key")
                    assertTrue(keys.drop(i + 1).none { it.overlaps(key) })
                }
            }
        }
    }

    @Test
    fun appControlsMirrorButNumericPositionsRemainPhysical() {
        for (locale in listOf(LocaleDto.RU, LocaleDto.AR)) {
            val strings = uiStringsFor(locale)
            keyboard(locale, KeyboardTab.MAIN).use { ui ->
                ui.render()
                val buttons = listOf(strings.undoLabel, strings.redoLabel, strings.clearAllLabel)
                    .map { ui.button(it).boundsInRoot }
                for (bounds in buttons) {
                    assertTrue(bounds.height >= 48f * ui.density && bounds.width >= 48f * ui.density, "$locale: $bounds")
                }
                val rtl = locale == LocaleDto.AR
                assertTrue(buttons.zipWithNext().all { (a, b) -> if (rtl) b.right <= a.left else a.right <= b.left })
                assertTrue(ui.button("7").boundsInRoot.right < ui.button("9").boundsInRoot.left)
            }
        }
    }

    @OptIn(ExperimentalCoroutinesApi::class)
    @Test
    fun lastVariantIsReachableOnANarrowScreen() {
        val scheduler = TestCoroutineScheduler()
        val commands = mutableListOf<EditorCommand>()
        val bounds = mutableMapOf<String, Rect>()
        val scene = ImageComposeScene(640, 900, density = Density(2f), coroutineContext = StandardTestDispatcher(scheduler)) {
            RustMathTheme(ThemeMode.DARK) {
                MathKeyboard(
                    KeyboardTab.MAIN, LocaleDto.EN, InputValidation.Empty, caps, false, uiStringsFor(LocaleDto.EN),
                    onSelectTab = {}, onCommand = commands::add, onJumpEmptySlot = {}, onEnterAction = {},
                    onInspectKeyBounds = { name, rect -> bounds[name] = rect },
                )
            }
        }
        try {
            scene.render(0).close()
            scheduler.runCurrent()
            val xKey = bounds.getValue("VAR_X")
            val right = Offset(bounds.getValue("FRACTION").center.x, xKey.center.y)
            scene.sendPointerEvent(PointerEventType.Press, xKey.center, type = PointerType.Touch, timeMillis = 100L)
            scheduler.advanceTimeBy(340L)
            scheduler.runCurrent()
            scene.render(440_000_000L).close()
            scene.sendPointerEvent(PointerEventType.Move, right, type = PointerType.Touch, timeMillis = 470L)
            scene.sendPointerEvent(PointerEventType.Release, right, type = PointerType.Touch, timeMillis = 490L)
            scene.render(510_000_000L).close()
            assertEquals(listOf<EditorCommand>(EditorCommand.InsertVariable("n")), commands)
        } finally {
            scene.close()
        }
    }

    @Test
    fun screenReaderOffersEachVariantOnceIncludingFlickOnlyKeys() {
        val commands = mutableListOf<EditorCommand>()
        keyboard(LocaleDto.EN, KeyboardTab.MAIN, commands::add).use { ui ->
            ui.render()
            val specs = MathKeyboardLayouts.mainGrid.flatten().filter { it.longPressVariants().isNotEmpty() }
            for (spec in specs) {
                val key = ui.nodes.single { spec.contentDescription in it.config.getOrNull(SemanticsProperties.ContentDescription).orEmpty() }
                val actions = key.config.getOrNull(SemanticsActions.CustomActions).orEmpty()
                val expected = (listOfNotNull(spec.flickUp) + spec.variants).distinctBy { it.command() }
                assertEquals(expected.map { it.contentDescription }, actions.map { it.label }, spec.label)
                for ((variant, action) in expected.zip(actions)) {
                    commands.clear()
                    assertTrue(action.action())
                    assertEquals(listOf(variant.command()), commands)
                }
            }
        }
    }
}
