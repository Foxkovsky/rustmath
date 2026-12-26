package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.selection.selectableGroup
import androidx.compose.foundation.selection.toggleable
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SheetState
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import org.rustmath.model.LocaleDto
import org.rustmath.state.RustMathController
import org.rustmath.state.StepDetailLevel
import org.rustmath.ui.components.ChoiceChip
import org.rustmath.ui.glass.FluidModalBottomSheet
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.ThemeMode
import org.rustmath.ui.theme.supportsDynamicColor

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun SettingsSheet(
    controller: RustMathController,
    strings: UiStrings,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    FluidModalBottomSheet(strings.settingsTitle, strings, onDismiss, sheetState) {
        Column(
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Standard),
            modifier = Modifier
                .fillMaxWidth()
                .verticalScroll(rememberScrollState())
                .padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Small),
        ) {
            LanguageOptions(controller, strings)
            ThemeOptions(controller, strings)
            if (supportsDynamicColor) {
                SettingToggle(strings.dynamicColorLabel, controller.useDynamicColor, controller::updateUseDynamicColor)
            }
            SettingToggle(EditorText.REDUCE_MOTION[controller.locale], controller.reduceMotion, controller::updateReduceMotion)
            SettingToggle(strings.expandAllSubstepsLabel, controller.expandAllSubstepsByDefault) { expand ->
                controller.updateStepDetailLevel(if (expand) StepDetailLevel.DETAILED else StepDetailLevel.STANDARD)
            }
            SettingToggle(
                strings.mixedFractionsInAnswersLabel, controller.mixedFractionsInAnswers, controller::updateMixedFractionsInAnswers,
            )

            Text(
                text = when (val version = controller.bridgeVersion) {
                    "unavailable", "unknown" -> EditorText.UNAVAILABLE[controller.locale]
                    else -> "${EditorText.ENGINE[controller.locale]} v$version"
                },
                style = MaterialTheme.typography.labelMedium,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )

            Spacer(Modifier.height(FluidSpacing.Section))
        }
    }
}

@Composable
private fun LanguageOptions(controller: RustMathController, strings: UiStrings) {
    Choices(strings.languageLabel, listOf(null) + LocaleDto.entries, controller.languageOverride, controller::updateLocale) {
        it?.nativeName ?: EditorText.DEVICE_LANGUAGE[controller.locale]
    }
}

@Composable
private fun ThemeOptions(controller: RustMathController, strings: UiStrings) {
    Choices(strings.themeLabel, ThemeMode.entries, controller.themeMode, controller::updateThemeMode) { mode ->
        when (mode) {
            ThemeMode.SYSTEM -> strings.themeSystem
            ThemeMode.LIGHT -> strings.themeLight
            ThemeMode.DARK -> strings.themeDark
        }
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun <T> Choices(
    title: String,
    options: List<T>,
    selected: T,
    onSelect: (T) -> Unit,
    label: (T) -> String,
) {
    Column(verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small)) {
        Text(title, style = MaterialTheme.typography.labelLarge, modifier = Modifier.semantics { heading() })
        FlowRow(
            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Tight),
            modifier = Modifier.selectableGroup(),
        ) {
            options.forEach { option ->
                ChoiceChip(label(option), selected = selected == option) { onSelect(option) }
            }
        }
    }
}

@Composable
private fun SettingToggle(label: String, checked: Boolean, onChange: (Boolean) -> Unit) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Medium),
        modifier = Modifier.fillMaxWidth().heightIn(min = FluidSize.TouchTarget)
            .toggleable(checked, role = Role.Switch, onValueChange = onChange),
    ) {
        Text(label, style = MaterialTheme.typography.bodyLarge, modifier = Modifier.weight(1f))
        Switch(checked = checked, onCheckedChange = null)
    }
}
