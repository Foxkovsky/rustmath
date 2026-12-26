package org.rustmath.ui

import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.SheetState
import androidx.compose.material3.SheetValue
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.SemanticsProperties
import androidx.compose.ui.semantics.getOrNull
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveResponse
import org.rustmath.state.BuiltinExamples
import org.rustmath.state.HistoryEntry
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.ExamplesSheet
import org.rustmath.ui.screens.HistorySheet
import org.rustmath.ui.screens.SettingsSheet
import org.rustmath.ui.screens.steps.MethodPickerSheet
import org.rustmath.ui.screens.steps.buildMethodOptions

@OptIn(ExperimentalMaterial3Api::class)
class SheetActionsTest {
    private val strings = uiStringsFor(LocaleDto.EN)
    private val example = BuiltinExamples.all.first()
    private val history = HistoryEntry(example.protocol, "42", "Method", TextToAstParser.parse(example.protocol))
    private val methods = buildMethodOptions(SolveResponse(ok = true, methodLabel = "Factoring", methodId = "factor"))

    @Test
    fun exampleWaitsForExitAndDoesNotApplyTwice() = choose(strings.examplesTitle, example.title(LocaleDto.EN))

    @Test
    fun historyWaitsForExitAndDoesNotApplyTwice() = choose(strings.historyTitle, "= 42")

    @Test
    fun methodWaitsForExitAndDoesNotApplyTwice() = choose(strings.chooseMethod, "Factoring")

    private fun choose(title: String, label: String) {
        for (motion in listOf(1f, 0f)) {
            lateinit var sheet: SheetState
            val selected = mutableListOf<SheetValue>()
            val dismissed = mutableListOf<SheetValue>()
            val select: () -> Unit = { selected.add(sheet.currentValue) }
            val dismiss: () -> Unit = { dismissed.add(sheet.currentValue) }
            UiScene(motionScale = motion) {
                sheet = rememberModalBottomSheetState(skipPartiallyExpanded = true)
                when (title) {
                    strings.examplesTitle -> ExamplesSheet(LocaleDto.EN, strings, { select() }, dismiss, sheet)
                    strings.historyTitle -> HistorySheet(listOf(history), strings, { select() }, {}, dismiss, sheet)
                    else -> MethodPickerSheet(methods, 0, strings, { select() }, dismiss, sheet)
                }
            }.use { ui ->
                val frames = if (motion > 0f) 90 else 8
                ui.renderUntil("sheet did not open", frames) { sheet.currentValue == SheetValue.Expanded }
                ui.render()
                val row = ui.button(label)
                row.click()
                row.click()
                if (motion > 0f) {
                    ui.render()
                    assertTrue(selected.isEmpty() && dismissed.isEmpty(), "A choice removed the visible sheet")
                }
                ui.renderUntil("selection lost", frames) { selected.isNotEmpty() }
                assertEquals(listOf(SheetValue.Hidden), selected)
                assertEquals(listOf(SheetValue.Hidden), dismissed)
            }
        }
    }

    @Test
    fun vetoKeepsTheSheetOpenAndAllowsAnotherChoice() {
        var allow = false
        var count = 0
        lateinit var sheet: SheetState
        UiScene {
            sheet = rememberModalBottomSheetState(
                skipPartiallyExpanded = true,
                confirmValueChange = { it != SheetValue.Hidden || allow },
            )
            MethodPickerSheet(methods, 0, strings, { count++ }, {}, sheet)
        }.use { ui ->
            ui.renderUntil("sheet did not open") { sheet.currentValue == SheetValue.Expanded }
            ui.render()
            val method = ui.button("Factoring")
            assertEquals(Role.RadioButton, method.config[SemanticsProperties.Role])
            assertTrue(method.config[SemanticsProperties.Selected])
            method.click()
            ui.render()
            assertEquals(0, count)
            assertTrue(sheet.isVisible)
            allow = true
            ui.button("Factoring").click()
            ui.renderUntil("second selection was ignored") { count == 1 }
            assertEquals(SheetValue.Hidden, sheet.currentValue)
        }
    }

    @Test
    fun desktopSettingsExposeRadioGroupsAndSupportedPreferencesOnly() {
        lateinit var sheet: SheetState
        var dismissed = false
        UiScene(width = 320, height = 1450, fontScale = 1.4f) {
            sheet = rememberModalBottomSheetState(skipPartiallyExpanded = true)
            val scope = rememberCoroutineScope()
            val controller = remember {
                RustMathController(scope, systemLocale = LocaleDto.EN, storage = object : StateStorage {
                    override fun readText(key: String) = null
                    override fun writeText(key: String, value: String) = Unit
                })
            }
            SettingsSheet(controller, strings, { dismissed = true }, sheet)
        }.use { ui ->
            ui.renderUntil("settings did not open") { sheet.currentValue == SheetValue.Expanded }
            ui.render()
            assertTrue(ui.nodes.none { it.hasText(strings.dynamicColorLabel) })
            assertTrue(ui.nodes.any { it.hasText(strings.settingsTitle) && SemanticsProperties.Heading in it.config })
            assertEquals(2, ui.nodes.count { SemanticsProperties.SelectableGroup in it.config })
            val radios = ui.nodes.filter { it.config.getOrNull(SemanticsProperties.Role) == Role.RadioButton }
            assertEquals(3 + 1 + LocaleDto.entries.size, radios.size)
            assertEquals(2, radios.count { it.config[SemanticsProperties.Selected] })
            assertTrue(radios.all { it.touchBoundsInRoot.height >= 48f })
            ui.button(strings.themeDark).click()
            ui.render()
            assertTrue(ui.button(strings.themeDark).config[SemanticsProperties.Selected])
            ui.button(strings.close).click()
            ui.renderUntil("close did not dismiss settings") { dismissed }
            assertEquals(SheetValue.Hidden, sheet.currentValue)
        }
    }
}
