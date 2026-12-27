package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SheetState
import androidx.compose.material3.Surface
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
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.RowNode
import org.rustmath.model.LocaleDto
import org.rustmath.state.BuiltinExamples
import org.rustmath.state.ExampleItem
import org.rustmath.state.HistoryEntry
import org.rustmath.ui.MathLayout
import org.rustmath.ui.MathScroll
import org.rustmath.ui.glass.FluidModalBottomSheet
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.math.DisplayText
import org.rustmath.ui.math.LocalMathFonts
import org.rustmath.ui.math.MathFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.math.rememberMathFontSet
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.overflowScroll
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathTextSize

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
    FluidModalBottomSheet(strings.examplesTitle, strings, onDismiss, sheetState) { exit ->
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = FluidSpacing.Screen),
        ) {
            Spacer(Modifier.height(FluidSpacing.Medium))
            LazyColumn(
                verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
                modifier = Modifier.fillMaxWidth(),
            ) {
                itemsIndexed(
                    BuiltinExamples.all,
                    key = { idx, item -> "example_${idx}_${item.protocol}" },
                    contentType = { _, _ -> "example" },
                ) { _, item ->
                    val ast = remember(item.protocol) { TextToAstParser.parse(item.protocol) }
                    SheetCard(onClick = {
                        haptics.confirm()
                        exit.close { onSelect(item) }
                    }) {
                        Text(
                            text = item.title(locale),
                            style = MaterialTheme.typography.titleSmall,
                            color = MaterialTheme.colorScheme.onSurface,
                        )
                        SheetFormula(ast)
                    }
                }
                item(key = "examples_tail", contentType = "spacer") { Spacer(Modifier.height(FluidSpacing.Section)) }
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
    FluidModalBottomSheet(strings.historyTitle, strings, onDismiss, sheetState) { exit ->
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .padding(horizontal = FluidSpacing.Screen),
        ) {
            if (entries.isNotEmpty()) {
                TextButton(onClick = { haptics.confirm(); onClear() }, modifier = Modifier.align(Alignment.End)) {
                    Text(strings.clearHistory)
                }
            }
            if (entries.isEmpty()) {
                Text(
                    text = strings.historyEmpty,
                    style = MaterialTheme.typography.bodyMedium,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                    modifier = Modifier.padding(vertical = FluidSpacing.Section),
                )
            } else {
                HistoryList(entries) { entry ->
                    haptics.confirm()
                    exit.close { onSelect(entry) }
                }
            }
        }
    }
}

@Composable
private fun HistoryList(entries: List<HistoryEntry>, onSelect: (HistoryEntry) -> Unit) {
    // Count from the oldest row so prepending a duplicate preserves existing keys.
    val keys = remember(entries) {
        val counts = mutableMapOf<String, Int>()
        entries.asReversed().map { entry ->
            val occurrence = counts[entry.protocol] ?: 0
            counts[entry.protocol] = occurrence + 1
            "$occurrence:${entry.protocol}"
        }.asReversed()
    }
    LazyColumn(
        verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        modifier = Modifier.fillMaxWidth(),
    ) {
        itemsIndexed(
            entries,
            key = { index, _ -> keys[index] },
            contentType = { _, _ -> "history_entry" },
        ) { _, entry ->
            SheetCard(onClick = { onSelect(entry) }) {
                SheetFormula(entry.root)
                HistoryAnswer(entry)
            }
        }
        item(key = "history_tail", contentType = "spacer") { Spacer(Modifier.height(FluidSpacing.Section)) }
    }
}

@Composable
private fun SheetCard(onClick: () -> Unit, content: @Composable () -> Unit) {
    Surface(
        onClick = onClick,
        shape = FluidShapes.Card,
        color = LocalSemanticColors.current.raisedSurface,
        modifier = Modifier
            .fillMaxWidth()
            .heightIn(min = FluidSize.TouchTarget)
            .pressBounce(pressedScale = PRESS_SCALE_ROW),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            modifier = Modifier.padding(FluidSpacing.Card),
        ) { content() }
    }
}

@Composable
private fun SheetFormula(root: RowNode) {
    MathScroll(modifier = Modifier.fillMaxWidth()) {
        MathFormulaView(root = root, baseFontSize = MathTextSize.Explanation)
    }
}

@Composable
private fun HistoryAnswer(entry: HistoryEntry) {
    if (entry.answerSpans.isEmpty()) {
        MathLayout {
            Text(
                text = "= ${entry.answer}",
                style = MaterialTheme.typography.labelLarge,
                color = MaterialTheme.colorScheme.onSurface,
            )
        }
        return
    }
    val mathFonts = rememberMathFontSet()
    val answerScroll = rememberScrollState()
    CompositionLocalProvider(
        LocalMathFonts provides mathFonts,
        LocalLayoutDirection provides LayoutDirection.Ltr,
    ) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Tight),
            modifier = Modifier
                .fillMaxWidth()
                .overflowScroll(answerScroll),
        ) {
            DisplayText("=", MathTextSize.Inline, MaterialTheme.colorScheme.onSurface)
            TextSpansView(
                scrollMath = false,
                spans = entry.answerSpans,
                textStyle = MaterialTheme.typography.labelLarge,
                mathFontSize = MathTextSize.Inline,
                textColor = MaterialTheme.colorScheme.onSurface,
                showDiffHighlights = false,
            )
        }
    }
}
