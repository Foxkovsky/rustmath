package org.rustmath.ui.keyboard

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.Surface
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Rect
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.KeyboardTab
import org.rustmath.editor.headless.MathKeyboardLayouts
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.LocaleDto
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.theme.FluidElevation
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.KeyboardMetrics
import org.rustmath.ui.theme.LocalSemanticColors

/**
 * Three-sheet (`123` / `ƒ` / `abc`) zero-dead-zone mathematical keyboard with constant height
 * across all sheets, shared status strip, flick-up + press-slide-release popups,
 * 2D cursor trackpad, accelerating backspace, and contextual enter key.
 */
@Composable
fun MathKeyboard(
    activeTab: KeyboardTab,
    locale: LocaleDto,
    validation: InputValidation,
    capabilities: ContextCapabilities,
    isFormulaEmpty: Boolean,
    strings: UiStrings,
    onSelectTab: (KeyboardTab) -> Unit,
    onCommand: (EditorCommand) -> Unit,
    onJumpEmptySlot: () -> Unit,
    onEnterAction: () -> Unit,
    modifier: Modifier = Modifier,
    gridCollapsed: Boolean = false,
    onExpandGrid: (() -> Unit)? = null,
    errorStatusText: String? = null,
    enterShakeTick: Int = 0,
    onInspectKeyBounds: ((String, Rect) -> Unit)? = null,
    layout: (@Composable (strip: @Composable () -> Unit, grid: @Composable () -> Unit) -> Unit)? = null,
) {
    var sheetState by remember { mutableStateOf(KeyboardSheetState(activeTab = activeTab)) }

    // Synchronize external tab changes while keeping local lock/shift state coherent.
    LaunchedEffect(activeTab) {
        if (sheetState.activeTab != activeTab) {
            sheetState = sheetState.copy(activeTab = activeTab, sheetLocked = false)
        }
    }

    fun updateSheetState(next: KeyboardSheetState) {
        // A second key can arrive before the parent recomposes with the previous selection.
        val changedTab = sheetState.activeTab != next.activeTab
        sheetState = next
        if (changedTab) onSelectTab(next.activeTab)
    }

    val rows = remember(sheetState.activeTab, locale, sheetState.isUppercase) {
        MathKeyboardLayouts.rowsFor(
            tab = sheetState.activeTab,
            locale = locale,
            uppercase = sheetState.isUppercase,
        )
    }

    val strip: @Composable () -> Unit = {
        KeyboardTopStrip(
            validation = validation,
            capabilities = capabilities,
            isFormulaEmpty = isFormulaEmpty,
            errorStatusText = errorStatusText,
            strings = strings,
            showExpandKeyboard = gridCollapsed && onExpandGrid != null,
            onExpandKeyboard = onExpandGrid,
            onJumpEmptySlot = onJumpEmptySlot,
            onCommand = onCommand,
        )
    }
    val grid: @Composable () -> Unit = {
        BoxWithConstraints(Modifier.fillMaxWidth()) {
            // Compress only the four gaps. Key and control targets keep their full height.
            val gap = ((maxHeight - FluidSize.TouchTarget * 5) / 4).coerceIn(FluidSpacing.None, KeyboardMetrics.Gap)
            Column(Modifier.fillMaxWidth().padding(horizontal = KeyboardMetrics.Side)) {
                KeyboardTouchSurface(
                    rows = rows,
                    rowGap = gap,
                    selectionActive = capabilities.hasSelection,
                    shiftMode = sheetState.shiftMode,
                    onCommitKey = { spec, variant, nowMs ->
                        if (spec.keyId == KeyId.SHIFT && variant == null) {
                            updateSheetState(KeyboardGeometry.onShiftTap(sheetState, nowMs))
                        } else {
                            val cmd = variant?.command() ?: spec.primaryCommand()
                            onCommand(cmd)
                            updateSheetState(KeyboardGeometry.onContentKeyCommitted(sheetState, spec.autoReturnSheet))
                        }
                    },
                    onInspectKeyBounds = onInspectKeyBounds,
                )
                Spacer(Modifier.height(gap))
                KeyboardControlRow(
                    sheetState = sheetState,
                    validation = validation,
                    enterShakeTick = enterShakeTick,
                    strings = strings,
                    onSheetKeyTap = { owned, nowMs ->
                        updateSheetState(KeyboardGeometry.onSheetKeyTap(sheetState, owned, nowMs))
                    },
                    onSheetKeyLongPress = { owned ->
                        updateSheetState(KeyboardGeometry.onSheetKeyLongPress(sheetState, owned))
                    },
                    onCommand = onCommand,
                    onEnterAction = onEnterAction,
                    onInspectKeyBounds = onInspectKeyBounds,
                )
            }
        }
    }
    if (layout != null) {
        layout(strip, grid)
    } else {
        KeyboardDock(modifier) {
            strip()
            if (!gridCollapsed) PaddedGrid(grid)
        }
    }
}

@Composable
internal fun KeyboardDock(modifier: Modifier = Modifier, content: @Composable () -> Unit) {
    Surface(
        color = LocalSemanticColors.current.keyboardBase,
        tonalElevation = FluidElevation.Flat,
        modifier = modifier.fillMaxWidth(),
    ) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .navigationBarsPadding()
                .padding(bottom = FluidSpacing.Small),
        ) { content() }
    }
}

@Composable
internal fun PaddedGrid(content: @Composable () -> Unit) {
    Box(Modifier.fillMaxWidth().padding(vertical = KeyboardMetrics.Gap)) { content() }
}
