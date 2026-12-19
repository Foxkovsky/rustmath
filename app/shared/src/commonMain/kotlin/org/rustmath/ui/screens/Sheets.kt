package org.rustmath.ui.screens

import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.SheetState
import androidx.compose.material3.Surface
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.LocaleDto
import org.rustmath.state.BuiltinExamples
import org.rustmath.state.ExampleItem
import org.rustmath.state.HistoryEntry
import org.rustmath.state.RustMathController
import org.rustmath.ui.MathScroll
import org.rustmath.ui.glass.conditionalEdgeFade
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalMathFonts
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.ThemeMode

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun ExamplesSheet(
    locale: LocaleDto,
    strings: UiStrings,
    onSelect: (ExampleItem) -> Unit,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    val haptics = rememberFluidHaptics()
    ModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState, shape = FluidShapes.Sheet) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 20.dp),
        ) {
            Text(text = strings.examplesTitle, style = MaterialTheme.typography.titleLarge)
            Spacer(Modifier.height(12.dp))
            LazyColumn(
                verticalArrangement = Arrangement.spacedBy(8.dp),
                modifier = Modifier.fillMaxWidth(),
            ) {
                itemsIndexed(
                    BuiltinExamples.all,
                    key = { idx, item -> "example_${idx}_${item.protocol}" },
                    contentType = { _, _ -> "example" },
                ) { _, item ->
                    val ast = remember(item.protocol) { TextToAstParser.parse(item.protocol) }
                    Surface(
                        shape = FluidShapes.CardCompact,
                        color = MaterialTheme.colorScheme.surfaceContainerLow,
                        modifier = Modifier
                            .fillMaxWidth()
                            .pressBounce(pressedScale = PRESS_SCALE_ROW)
                            .clickable {
                                haptics.confirm()
                                onSelect(item)
                                onDismiss()
                            },
                    ) {
                        Column(
                            verticalArrangement = Arrangement.spacedBy(6.dp),
                            modifier = Modifier.padding(14.dp),
                        ) {
                            Text(
                                text = item.title(locale),
                                style = MaterialTheme.typography.labelLarge,
                                color = MaterialTheme.colorScheme.primary,
                            )
                            val formulaScroll = rememberScrollState()
                            val cardBg = MaterialTheme.colorScheme.surfaceContainerLow
                            MathScroll(
                                state = formulaScroll,
                                modifier = Modifier
                                    .fillMaxWidth()
                                    .conditionalEdgeFade(
                                        canScrollStart = { formulaScroll.canScrollBackward },
                                        canScrollEnd = { formulaScroll.canScrollForward },
                                        fadeColor = cardBg,
                                    ),
                            ) {
                                MathFormulaView(root = ast, baseFontSize = 18.sp)
                            }
                        }
                    }
                }
                item(key = "examples_tail", contentType = "spacer") { Spacer(Modifier.height(24.dp)) }
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun HistorySheet(
    entries: List<HistoryEntry>,
    strings: UiStrings,
    onSelect: (HistoryEntry) -> Unit,
    onClear: () -> Unit,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    val haptics = rememberFluidHaptics()
    ModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState, shape = FluidShapes.Sheet) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = 20.dp),
        ) {
            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.historyTitle, style = MaterialTheme.typography.titleLarge)
                if (entries.isNotEmpty()) {
                    TextButton(onClick = { haptics.confirm(); onClear() }) { Text(strings.clearHistory) }
                }
            }
            Spacer(Modifier.height(8.dp))
            if (entries.isEmpty()) {
                Text(
                    text = strings.historyEmpty,
                    style = MaterialTheme.typography.bodyMedium,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                    modifier = Modifier.padding(vertical = 24.dp),
                )
            } else {
                LazyColumn(
                    verticalArrangement = Arrangement.spacedBy(8.dp),
                    modifier = Modifier.fillMaxWidth(),
                ) {
                    items(entries, contentType = { "history_entry" }) { entry ->
                        Surface(
                            shape = FluidShapes.CardCompact,
                            color = MaterialTheme.colorScheme.surfaceContainerLow,
                            modifier = Modifier
                                .fillMaxWidth()
                                .pressBounce(pressedScale = PRESS_SCALE_ROW)
                                .clickable {
                                    haptics.confirm()
                                    onSelect(entry)
                                    onDismiss()
                                },
                        ) {
                            Column(
                                verticalArrangement = Arrangement.spacedBy(4.dp),
                                modifier = Modifier.padding(14.dp),
                            ) {
                                val formulaScroll = rememberScrollState()
                                val cardBg = MaterialTheme.colorScheme.surfaceContainerLow
                                MathScroll(
                                    state = formulaScroll,
                                    modifier = Modifier
                                        .fillMaxWidth()
                                        .conditionalEdgeFade(
                                            canScrollStart = { formulaScroll.canScrollBackward },
                                            canScrollEnd = { formulaScroll.canScrollForward },
                                            fadeColor = cardBg,
                                        ),
                                ) {
                                    MathFormulaView(root = entry.root, baseFontSize = 18.sp)
                                }
                                if (entry.answerSpans.isNotEmpty()) {
                                    val mathFonts = rememberMathFontSet()
                                    val answerScroll = rememberScrollState()
                                    CompositionLocalProvider(
                                        LocalMathFonts provides mathFonts,
                                        LocalLayoutDirection provides LayoutDirection.Ltr,
                                    ) {
                                        Row(
                                            verticalAlignment = Alignment.CenterVertically,
                                            horizontalArrangement = Arrangement.spacedBy(4.dp),
                                            modifier = Modifier
                                                .fillMaxWidth()
                                                .conditionalEdgeFade(
                                                    canScrollStart = { answerScroll.canScrollBackward },
                                                    canScrollEnd = { answerScroll.canScrollForward },
                                                    fadeColor = cardBg,
                                                )
                                                .horizontalScroll(answerScroll),
                                        ) {
                                            DisplayText("=", 16.sp, MaterialTheme.colorScheme.primary)
                                            TextSpansView(
                                                scrollMath = false,
                                                spans = entry.answerSpans,
                                                textStyle = MaterialTheme.typography.labelLarge,
                                                mathFontSize = 16.sp,
                                                textColor = MaterialTheme.colorScheme.primary,
                                                showDiffHighlights = false,
                                            )
                                        }
                                    }
                                } else {
                                    Text(
                                        text = "= ${entry.answer}",
                                        style = MaterialTheme.typography.labelLarge,
                                        color = MaterialTheme.colorScheme.primary,
                                    )
                                }
                            }
                        }
                    }
                    item(key = "history_tail", contentType = "spacer") { Spacer(Modifier.height(24.dp)) }
                }
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class, ExperimentalLayoutApi::class)
@Composable
fun SettingsSheet(
    controller: RustMathController,
    strings: UiStrings,
    onDismiss: () -> Unit,
    sheetState: SheetState = rememberModalBottomSheetState(),
) {
    ModalBottomSheet(onDismissRequest = onDismiss, sheetState = sheetState, shape = FluidShapes.Sheet) {
        Column(
            verticalArrangement = Arrangement.spacedBy(16.dp),
            modifier = Modifier
                .fillMaxWidth()
                .verticalScroll(rememberScrollState())
                .padding(horizontal = 20.dp, vertical = 8.dp),
        ) {
            Text(text = strings.settingsTitle, style = MaterialTheme.typography.titleLarge)

            Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
                Text(text = strings.languageLabel, style = MaterialTheme.typography.labelLarge)
                FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                    for (language in listOf(null) + LocaleDto.entries) {
                        FilterChip(
                            selected = controller.languageOverride == language,
                            onClick = { controller.updateLocale(language) },
                            label = { Text(language?.nativeName ?: EditorText.DEVICE_LANGUAGE[controller.locale]) },
                        )
                    }
                }
            }

            Column(verticalArrangement = Arrangement.spacedBy(6.dp)) {
                Text(text = strings.themeLabel, style = MaterialTheme.typography.labelLarge)
                FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                    FilterChip(
                        selected = controller.themeMode == ThemeMode.SYSTEM,
                        onClick = { controller.updateThemeMode(ThemeMode.SYSTEM) },
                        label = { Text(strings.themeSystem) },
                    )
                    FilterChip(
                        selected = controller.themeMode == ThemeMode.LIGHT,
                        onClick = { controller.updateThemeMode(ThemeMode.LIGHT) },
                        label = { Text(strings.themeLight) },
                    )
                    FilterChip(
                        selected = controller.themeMode == ThemeMode.DARK,
                        onClick = { controller.updateThemeMode(ThemeMode.DARK) },
                        label = { Text(strings.themeDark) },
                    )
                }
            }

            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.dynamicColorLabel, style = MaterialTheme.typography.bodyLarge, modifier = Modifier.weight(1f))
                Switch(
                    checked = controller.useDynamicColor,
                    onCheckedChange = { controller.updateUseDynamicColor(it) },
                )
            }

            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.expandAllSubstepsLabel, style = MaterialTheme.typography.bodyLarge, modifier = Modifier.weight(1f))
                Switch(
                    checked = controller.expandAllSubstepsByDefault,
                    onCheckedChange = { expand ->
                        controller.updateStepDetailLevel(
                            if (expand) org.rustmath.state.StepDetailLevel.DETAILED
                            else org.rustmath.state.StepDetailLevel.STANDARD,
                        )
                    },
                )
            }

            Row(
                verticalAlignment = Alignment.CenterVertically,
                horizontalArrangement = Arrangement.SpaceBetween,
                modifier = Modifier.fillMaxWidth(),
            ) {
                Text(text = strings.mixedFractionsInAnswersLabel, style = MaterialTheme.typography.bodyLarge, modifier = Modifier.weight(1f))
                Switch(
                    checked = controller.mixedFractionsInAnswers,
                    onCheckedChange = { controller.updateMixedFractionsInAnswers(it) },
                )
            }

            Text(
                text = when (val version = controller.bridgeVersion) {
                    "unavailable", "unknown" -> EditorText.UNAVAILABLE[controller.locale]
                    else -> "${EditorText.ENGINE[controller.locale]} v$version"
                },
                style = MaterialTheme.typography.labelMedium,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )

            Spacer(Modifier.height(20.dp))
        }
    }
}
