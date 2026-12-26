package org.rustmath.ui.keyboard

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.InputValidation
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.overflowScroll
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.LocalSemanticColors

/** Localized editor status and actions keep their order in the app's reading direction. */
@Composable
internal fun KeyboardTopStrip(
    validation: InputValidation,
    capabilities: ContextCapabilities,
    isFormulaEmpty: Boolean,
    errorStatusText: String?,
    strings: UiStrings,
    showExpandKeyboard: Boolean = false,
    onExpandKeyboard: (() -> Unit)? = null,
    onJumpEmptySlot: () -> Unit,
    onCommand: (EditorCommand) -> Unit,
    modifier: Modifier = Modifier,
) {
    val hasEmptySlot = validation is InputValidation.Incomplete && validation.firstEmptySlot != null
    val haptics = rememberFluidHaptics()
    val statusText = when {
        !errorStatusText.isNullOrBlank() -> errorStatusText
        hasEmptySlot -> strings.fillSlotShortHint
        validation is InputValidation.Incomplete -> strings.finishExpressionHint
        else -> ""
    }
    val statusColor = when {
        !errorStatusText.isNullOrBlank() -> MaterialTheme.colorScheme.error
        hasEmptySlot -> LocalSemanticColors.current.warning.ink
        else -> MaterialTheme.colorScheme.onSurfaceVariant
    }

    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = modifier
            .fillMaxWidth()
            .height(FluidSize.TouchTarget)
            .padding(horizontal = FluidSpacing.Tight),
    ) {
        val statusModifier = Modifier.weight(1f).fillMaxHeight()
        val message: @Composable () -> Unit = {
            Box(
                contentAlignment = Alignment.CenterStart,
                modifier = Modifier.fillMaxSize().padding(horizontal = FluidSpacing.Small),
            ) {
                if (statusText.isNotEmpty()) {
                    Text(
                        text = statusText,
                        style = MaterialTheme.typography.labelLarge,
                        color = statusColor,
                        maxLines = 1,
                        modifier = Modifier.overflowScroll(rememberScrollState()),
                    )
                }
            }
        }
        if (hasEmptySlot) {
            Surface(
                onClick = { haptics.confirm(); onJumpEmptySlot() },
                modifier = statusModifier.pressBounce(),
                color = Color.Transparent,
                shape = FluidShapes.Control,
                content = message,
            )
        } else {
            Box(statusModifier) { message() }
        }

        Row(verticalAlignment = Alignment.CenterVertically) {
            if (showExpandKeyboard && onExpandKeyboard != null) {
                TopStripIconButton(
                    enabled = true,
                    contentDesc = strings.toggleKeyboardLabel,
                    onClick = { haptics.confirm(); onExpandKeyboard() },
                ) {
                    Icon(RustMathIcons.KeyboardToggle, contentDescription = null, modifier = Modifier.size(FluidSize.IconMedium))
                }
            }
            TopStripIconButton(
                enabled = capabilities.canUndo,
                contentDesc = strings.undoLabel,
                onClick = { haptics.confirm(); onCommand(EditorCommand.Undo) },
            ) {
                Icon(RustMathIcons.Undo, contentDescription = null, modifier = Modifier.size(FluidSize.IconMedium))
            }
            TopStripIconButton(
                enabled = capabilities.canRedo,
                contentDesc = strings.redoLabel,
                onClick = { haptics.confirm(); onCommand(EditorCommand.Redo) },
            ) {
                Icon(RustMathIcons.Redo, contentDescription = null, modifier = Modifier.size(FluidSize.IconMedium))
            }
            TopStripIconButton(
                enabled = !isFormulaEmpty,
                contentDesc = strings.clearAllLabel,
                onClick = { haptics.confirm(); onCommand(EditorCommand.ClearAll) },
            ) {
                Icon(RustMathIcons.Close, contentDescription = null, modifier = Modifier.size(FluidSize.IconMedium))
            }
        }
    }
}

@Composable
private fun TopStripIconButton(
    enabled: Boolean,
    contentDesc: String,
    onClick: () -> Unit,
    icon: @Composable () -> Unit,
) {
    IconButton(
        onClick = onClick,
        enabled = enabled,
        modifier = Modifier.size(FluidSize.TouchTarget)
            .pressBounce(enabled = enabled)
            .semantics { contentDescription = contentDesc },
        content = icon,
    )
}
