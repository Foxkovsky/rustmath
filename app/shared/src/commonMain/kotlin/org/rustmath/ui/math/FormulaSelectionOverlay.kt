package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.sizeIn
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawWithContent
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.ContextCapabilities
import org.rustmath.editor.model.Cursor
import org.rustmath.editor.model.NormalizedRange
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.overflowScroll
import org.rustmath.ui.theme.EditorMetrics
import org.rustmath.ui.theme.FluidElevation
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing

/**
 * Pure overlay drawing teardrop selection handles (for touch selections) and the live
 * `MoveRange` drop caret indicator — strictly zero layout shift.
 */
internal fun Modifier.selectionHandlesAndDropOverlay(
    selection: NormalizedRange?,
    showTouchHandles: Boolean,
    dragDropTarget: Cursor?,
    caretMap: CaretMap?,
    primaryColor: Color,
    dropColor: Color,
): Modifier {
    if (caretMap == null) return this
    return drawWithContent {
        drawContent()
        if (selection != null && !selection.isEmpty && showTouchHandles && dragDropTarget == null) {
            val startA = caretMap.anchorFor(Cursor(selection.path, selection.start))
            val endA = caretMap.anchorFor(Cursor(selection.path, selection.end))
            val r = EditorMetrics.HandleRadius.toPx()
            val stemW = FluidSize.Stroke.toPx()
            if (startA != null) {
                drawLine(primaryColor, Offset(startA.x, startA.yTop), Offset(startA.x, startA.yBottom), stemW)
                drawCircle(primaryColor, radius = r, center = Offset(startA.x, startA.yBottom + r * EditorMetrics.HandleDropFactor))
            }
            if (endA != null) {
                drawLine(primaryColor, Offset(endA.x, endA.yTop), Offset(endA.x, endA.yBottom), stemW)
                drawCircle(primaryColor, radius = r, center = Offset(endA.x, endA.yBottom + r * EditorMetrics.HandleDropFactor))
            }
        }
        if (dragDropTarget != null) {
            val dropA = caretMap.anchorFor(dragDropTarget) ?: return@drawWithContent
            val barW = EditorMetrics.DropStroke.toPx()
            val rawH = (dropA.yBottom - dropA.yTop).coerceIn(EditorMetrics.DropMin.toPx(), EditorMetrics.CaretMax.toPx())
            val top = dropA.midY - rawH * 0.5f
            drawRoundRect(
                color = dropColor,
                topLeft = Offset(dropA.x - barW * 0.5f, top),
                size = Size(barW, rawH),
                cornerRadius = CornerRadius(barW / 2),
            )
            drawCircle(dropColor, radius = EditorMetrics.DropDotRadius.toPx(), center = Offset(dropA.x, top))
            drawCircle(dropColor, radius = EditorMetrics.DropDotRadius.toPx(), center = Offset(dropA.x, top + rawH))
        }
    }
}

/**
 * Floating contextual action bar anchored above an active formula selection:
 * `Cut | Copy | Delete` + contextual structural verbs (`Root degree` on `Root`, `Limits` on `IntegralNode`).
 */
@Composable
internal fun FloatingSelectionActionBar(
    capabilities: ContextCapabilities,
    strings: UiStrings,
    onCommand: (EditorCommand) -> Unit,
    modifier: Modifier = Modifier,
    onInspectBounds: ((String, Rect) -> Unit)? = null,
) {
    Surface(
        shape = FluidShapes.Control,
        color = MaterialTheme.colorScheme.surfaceContainerHigh,
        tonalElevation = FluidElevation.Flat,
        shadowElevation = FluidElevation.Raised,
        modifier = modifier.reportBounds("sel_bar", onInspectBounds),
    ) {
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Tight),
            modifier = Modifier
                .overflowScroll(rememberScrollState())
                .padding(horizontal = FluidSpacing.Tight),
        ) {
            ToolbarVerbButton(
                label = strings.cut,
                tag = "sel_bar:cut",
                onInspectBounds = onInspectBounds,
                onClick = { onCommand(EditorCommand.Cut) },
            )
            ToolbarVerbButton(
                label = strings.copy,
                tag = "sel_bar:copy",
                onInspectBounds = onInspectBounds,
                onClick = { onCommand(EditorCommand.Copy) },
            )
            // Backspace deletes the active selection cleanly in one undo step.
            ToolbarVerbButton(
                label = strings.deleteLabel,
                tag = "sel_bar:delete",
                onInspectBounds = onInspectBounds,
                onClick = { onCommand(EditorCommand.Backspace) },
            )
            if (capabilities.canConvertSqrtToNthRoot || capabilities.canConvertNthRootToSqrt) {
                ToolbarVerbButton(
                    label = strings.rootDegreeVerb,
                    tag = "sel_bar:root_degree",
                    accent = true,
                    onInspectBounds = onInspectBounds,
                    onClick = { onCommand(EditorCommand.ToggleRootDegree) },
                )
            }
            if (capabilities.canToggleIntegralBounds) {
                ToolbarVerbButton(
                    label = strings.integralLimitsVerb,
                    tag = "sel_bar:integral_limits",
                    accent = true,
                    onInspectBounds = onInspectBounds,
                    onClick = { onCommand(EditorCommand.ToggleIntegralBounds) },
                )
            }
        }
    }
}

@Composable
private fun ToolbarVerbButton(
    label: String,
    tag: String,
    accent: Boolean = false,
    onInspectBounds: ((String, Rect) -> Unit)?,
    onClick: () -> Unit,
) {
    Surface(
        onClick = onClick,
        shape = FluidShapes.Chip,
        color = Color.Transparent,
        modifier = Modifier
            .sizeIn(minWidth = FluidSize.TouchTarget, minHeight = FluidSize.TouchTarget)
            .semantics { role = Role.Button }
            .reportBounds(tag, onInspectBounds),
    ) {
        Box(
            modifier = Modifier.padding(horizontal = FluidSpacing.Small, vertical = FluidSpacing.Tight),
            contentAlignment = Alignment.Center,
        ) {
            Text(
                text = label,
                style = MaterialTheme.typography.labelLarge,
                fontWeight = if (accent) FontWeight.SemiBold else FontWeight.Medium,
                color = if (accent) MaterialTheme.colorScheme.primary else MaterialTheme.colorScheme.onSurface,
                maxLines = 1,
                softWrap = false,
            )
        }
    }
}
