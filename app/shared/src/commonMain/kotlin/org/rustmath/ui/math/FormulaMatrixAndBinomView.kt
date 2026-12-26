package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.material3.FilledTonalIconButton
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.NodeTarget
import org.rustmath.editor.model.BinomKind
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.LocaleDto
import org.rustmath.model.MatrixDelimDto
import org.rustmath.ui.icons.ActionIcons
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.mathLineHeight
import org.rustmath.ui.theme.mathMetrics

/**
 * Renders combinatorial `Binom` (`0 = n`, `1 = k`):
 * - RU locale: `C_n^k` (CHOOSE) / `A_n^k` (PERMUTATION)
 * - EN locale: `_n C_k` (CHOOSE) / `_n P_k` (PERMUTATION)
 */
@Composable
internal fun BinomNodeView(
    node: MathNode.Binom,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val isRu = ctx.locale == LocaleDto.RU
    val letter = when (node.kind) {
        BinomKind.CHOOSE -> "C"
        BinomKind.PERMUTATION -> if (isRu) "A" else "P"
    }
    val nPath = parentPath.child(nodeIndex, 0)
    val kPath = parentPath.child(nodeIndex, 1)
    val fonts = LocalMathFonts.current

    val metrics = mathMetrics(fontSize)
    if (isRu) {
        ScriptAttachLayout(
            metrics = metrics,
            modifier = Modifier
                .padding(horizontal = metrics.innerGap)
                .reportBounds("binom:$nodeTag", ctx.onInspectBounds),
            superscript = { MathRowView(node.k, kPath, depth, ctx, scriptLevel = nextScript) },
            subscript = { MathRowView(node.n, nPath, depth, ctx, scriptLevel = nextScript) },
        ) {
            Text(
                text = letter,
                color = ctx.textColor,
                fontSize = fontSize,
                lineHeight = fontSize.mathLineHeight(),
                fontFamily = fonts.roman,
                fontWeight = FontWeight.Normal,
            )
        }
    } else {
        MathAxisRowLayout(
            modifier = Modifier
                .padding(horizontal = metrics.innerGap)
                .reportBounds("binom:$nodeTag", ctx.onInspectBounds),
        ) {
            Box(modifier = Modifier.padding(top = metrics.binomialOffset, end = metrics.thinSpace)) {
                MathRowView(node.n, nPath, depth, ctx, scriptLevel = nextScript)
            }
            ScriptAttachLayout(
                metrics = metrics,
                subscript = { MathRowView(node.k, kPath, depth, ctx, scriptLevel = nextScript) },
            ) {
                Text(
                    text = letter,
                    color = ctx.textColor,
                    fontSize = fontSize,
                    lineHeight = fontSize.mathLineHeight(),
                    fontFamily = fonts.roman,
                    fontWeight = FontWeight.Normal,
                )
            }
        }
    }
}

/**
 * Renders a 2D [MathNode.MatrixNode] with aligned columns, crisp square brackets, and
 * optional editable `+` row/column pills excluded from `CaretMap`.
 */
@Composable
internal fun MatrixNodeView(
    node: MathNode.MatrixNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    nextDepth: Int,
    scriptLevel: Int,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val metrics = mathMetrics(ctx.fontSizeFor(nextDepth, scriptLevel))
    val showPills = ctx.editable && ctx.onStructureAction != null
    val canAddRow = showPills && node.rowCount < MathNode.MatrixNode.MAX_DIM
    val canAddCol = showPills && node.colCount < MathNode.MatrixNode.MAX_DIM

    Column(
        horizontalAlignment = Alignment.CenterHorizontally,
        modifier = Modifier
            .padding(horizontal = metrics.sideSpace)
            .reportBounds("mat:$nodeTag", ctx.onInspectBounds),
    ) {
        Row(verticalAlignment = Alignment.CenterVertically) {
            MatrixDelimitedGrid(
                rowCount = node.rowCount,
                colCount = node.colCount,
                delim = MatrixDelimDto.BRACKET,
                augmentedCol = null,
                strokeColor = ctx.textColor,
                metrics = metrics,
            ) {
                for (r in 0 until node.rowCount) {
                    for (c in 0 until node.colCount) {
                        val slotIdx = node.slotIndexOf(r, c)
                        MathRowView(
                            row = node.rows[r][c],
                            path = parentPath.child(nodeIndex, slotIdx),
                            depth = nextDepth,
                            ctx = ctx,
                            scriptLevel = scriptLevel,
                        )
                    }
                }
            }
            if (canAddCol) {
                Spacer(Modifier.width(FluidSpacing.Tight))
                CanvasAddPill(
                    contentDesc = ctx.addColumnLabel,
                    tag = "add_col:$nodeTag",
                    onInspectBounds = ctx.onInspectBounds,
                    onClick = { ctx.onStructureAction?.invoke(EditorCommand.AddMatrixCol(NodeTarget(parentPath, nodeIndex))) },
                )
            }
        }
        if (canAddRow) {
            Spacer(Modifier.height(FluidSpacing.Tight))
            CanvasAddPill(
                contentDesc = ctx.addRowLabel,
                tag = "add_row:$nodeTag",
                onInspectBounds = ctx.onInspectBounds,
                onClick = { ctx.onStructureAction?.invoke(EditorCommand.AddMatrixRow(NodeTarget(parentPath, nodeIndex))) },
            )
        }
    }
}

/**
 * Unobtrusive editable canvas `+` pill for appending rows/columns on `SystemNode` and `MatrixNode`.
 * Intentionally excluded from `CaretMap` and never rendered in read-only mode.
 */
@Composable
internal fun CanvasAddPill(
    contentDesc: String,
    tag: String,
    onInspectBounds: ((String, androidx.compose.ui.geometry.Rect) -> Unit)?,
    onClick: () -> Unit,
) {
    FilledTonalIconButton(
        onClick = onClick,
        modifier = Modifier.size(FluidSize.TouchTarget).reportBounds(tag, onInspectBounds),
    ) {
        Icon(ActionIcons.Add, contentDescription = contentDesc, modifier = Modifier.size(FluidSize.IconMedium))
    }
}
