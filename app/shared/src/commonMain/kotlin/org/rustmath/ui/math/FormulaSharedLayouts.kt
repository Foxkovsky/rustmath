package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import org.rustmath.model.MatrixDelimDto
import org.rustmath.model.StackDelimDto
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathMetrics
import org.rustmath.ui.theme.mathLineHeight
import org.rustmath.ui.theme.mathMetrics

/**
 * Read-only aligned grid with square brackets, determinant bars, or a dashed augmentation
 * separator placed after [augmentedCol] leading columns (`[A | b]` with `augmentedCol = 2`).
 */
@Composable
internal fun MatrixDelimitedGrid(
    rowCount: Int,
    colCount: Int,
    delim: MatrixDelimDto,
    augmentedCol: Int?,
    strokeColor: Color,
    metrics: MathMetrics,
    content: @Composable () -> Unit,
) {
    val rows = rowCount.coerceAtLeast(0)
    val cols = colCount.coerceAtLeast(0)
    val padX = if (delim == MatrixDelimDto.BAR) metrics.matrixBarWidth else metrics.matrixSide
    val lineX = remember(rows, cols) { floatArrayOf(-1f) }

    val policy = remember(rows, cols, padX, metrics, augmentedCol, lineX) {
        MeasurePolicy { measurables, constraints ->
            val loose = constraints.copy(minWidth = 0, minHeight = 0)
            val cells = measurables.map { it.measure(loose) }
            val colGap = metrics.columnGap.roundToPx()
            val rowGap = metrics.rowGap.roundToPx()
            val augGap = metrics.augmentationGap.roundToPx()
            val sidePad = padX.roundToPx()
            val padY = metrics.largeOperatorGap.roundToPx()
            val augCol = if (augmentedCol != null && augmentedCol in 1 until cols) augmentedCol else 0
            val hasAug = augCol > 0

            val colWidths = IntArray(cols)
            val rowHeights = IntArray(rows)
            for (r in 0 until rows) {
                for (c in 0 until cols) {
                    val p = cells.getOrNull(r * cols + c) ?: continue
                    colWidths[c] = maxOf(colWidths[c], p.width)
                    rowHeights[r] = maxOf(rowHeights[r], p.height)
                }
            }

            val gridW = colWidths.sum() + (cols - 1).coerceAtLeast(0) * colGap + if (hasAug) augGap else 0
            val gridH = rowHeights.sum() + (rows - 1).coerceAtLeast(0) * rowGap
            val totalW = gridW + sidePad * 2
            val totalH = gridH + padY * 2
            lineX[0] = if (hasAug) {
                sidePad + colWidths.take(augCol).sum() + (augCol - 1) * colGap + (colGap + augGap) / 2f
            } else {
                -1f
            }

            layout(totalW, totalH, alignmentLines = mapOf(MathAxis to totalH / 2)) {
                var y = padY
                for (r in 0 until rows) {
                    var x = sidePad
                    for (c in 0 until cols) {
                        val p = cells.getOrNull(r * cols + c)
                        if (p != null) {
                            val cellX = x + (colWidths[c] - p.width) / 2
                            val cellY = y + (rowHeights[r] - p.height) / 2
                            p.placeRelative(cellX, cellY)
                        }
                        x += colWidths[c] + colGap
                        if (hasAug && c == augCol - 1) x += augGap
                    }
                    y += rowHeights[r] + rowGap
                }
            }
        }
    }

    Layout(content = content, modifier = Modifier.drawBehind {
        val inset = metrics.innerGap.toPx()
        val w = size.width
        val h = size.height
        val edge = metrics.thinSpace.toPx()
        if (delim == MatrixDelimDto.BAR) {
            val stroke = metrics.rule.toPx()
            drawLine(strokeColor, Offset(inset, edge), Offset(inset, h - edge), stroke, StrokeCap.Round)
            drawLine(strokeColor, Offset(w - inset, edge), Offset(w - inset, h - edge), stroke, StrokeCap.Round)
        } else {
            drawSquareBrackets(strokeColor, metrics)
        }
        if (lineX[0] >= 0f) {
            drawLine(
                color = strokeColor.copy(alpha = FluidEmphasis.Outline),
                start = Offset(lineX[0], edge),
                end = Offset(lineX[0], h - edge),
                strokeWidth = metrics.rule.toPx(),
                pathEffect = PathEffect.dashPathEffect(floatArrayOf(MathMetrics.Dash.toPx(), MathMetrics.DashGap.toPx())),
            )
        }
    }, measurePolicy = policy)
}

private fun androidx.compose.ui.graphics.drawscope.DrawScope.drawSquareBrackets(strokeColor: Color, metrics: MathMetrics) {
    val stroke = metrics.radicalStroke.toPx()
    val hook = metrics.bracketHook.toPx()
    val inset = metrics.innerGap.toPx()
    val w = size.width
    val h = size.height
    drawLine(strokeColor, Offset(inset, inset), Offset(inset, h - inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(inset, inset), Offset(inset + hook, inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(inset, h - inset), Offset(inset + hook, h - inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(w - inset, inset), Offset(w - inset, h - inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(w - inset - hook, inset), Offset(w - inset, inset), stroke, StrokeCap.Round)
    drawLine(strokeColor, Offset(w - inset - hook, h - inset), Offset(w - inset, h - inset), stroke, StrokeCap.Round)
}

/** Vertical stack with a left brace, a left square bracket, or no delimiter. */
@Composable
internal fun SystemDelimitedStack(
    delim: StackDelimDto,
    strokeColor: Color,
    metrics: MathMetrics,
    content: @Composable () -> Unit,
) {
    val leftPad = when (delim) {
        StackDelimDto.BRACE -> metrics.braceWidth
        StackDelimDto.BRACKET -> metrics.bracketWidth
        StackDelimDto.NONE -> FluidSpacing.None
    }
    val policy = remember(metrics, leftPad) {
        MeasurePolicy { measurables, constraints ->
            val child = measurables.first().measure(constraints.copy(minWidth = 0, minHeight = 0))
            val padL = leftPad.roundToPx()
            val padY = metrics.innerGap.roundToPx()
            val totalH = child.height + padY * 2
            layout(child.width + padL, totalH, alignmentLines = mapOf(MathAxis to totalH / 2)) {
                child.placeRelative(padL, padY)
            }
        }
    }

    Layout(content = content, modifier = Modifier.drawBehind {
        val h = size.height
        val edge = metrics.thinSpace.toPx()
        when (delim) {
            StackDelimDto.BRACE -> drawTexLeftBrace(strokeColor, widthPx = (metrics.braceWidth - metrics.innerGap).toPx())

            StackDelimDto.BRACKET -> {
                val stroke = metrics.radicalStroke.toPx()
                val x = metrics.sideSpace.toPx()
                val hook = metrics.largeOperatorGap.toPx()
                drawLine(strokeColor, Offset(x, edge), Offset(x, h - edge), stroke, StrokeCap.Round)
                drawLine(strokeColor, Offset(x, edge), Offset(x + hook, edge), stroke, StrokeCap.Round)
                drawLine(strokeColor, Offset(x, h - edge), Offset(x + hook, h - edge), stroke, StrokeCap.Round)
            }

            StackDelimDto.NONE -> Unit
        }
    }, measurePolicy = policy)
}

/** Function head text with optional subscript/superscript content (for example `log_b` or `sin²`). */
@Composable
internal fun HeadWithSubscriptLayout(
    baseText: String,
    fontSize: TextUnit,
    textColor: Color,
    subscriptContent: (@Composable () -> Unit)? = null,
    superscriptContent: (@Composable () -> Unit)? = null,
) {
    val fonts = LocalMathFonts.current
    ScriptAttachLayout(
        metrics = mathMetrics(fontSize),
        superscript = superscriptContent,
        subscript = subscriptContent,
    ) {
        Text(
            text = baseText,
            color = textColor,
            fontSize = fontSize,
            lineHeight = fontSize.mathLineHeight(),
            fontFamily = fonts.roman,
            fontWeight = FontWeight.Normal,
        )
    }
}
