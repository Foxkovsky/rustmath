package org.rustmath.ui.math

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.drawscope.DrawScope
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.MeasurePolicy
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.NodeTarget
import org.rustmath.editor.model.LimitDirection
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.model.StackDelimDto
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.MathMetrics
import org.rustmath.ui.theme.limitSize
import org.rustmath.ui.theme.mathLineHeight
import org.rustmath.ui.theme.mathMetrics
import org.rustmath.ui.theme.sigmaSize

@Composable
internal fun FuncHeadView(
    node: MathNode.FuncHead,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val metrics = mathMetrics(fontSize)
    val display = MathNotation.displayFuncHead(node.name, ctx.locale)
    val subSize = ctx.fontSizeFor(depth, scriptLevel + 1)
    val fonts = LocalMathFonts.current
    ScriptAttachLayout(
        metrics = metrics,
        modifier = Modifier
            .padding(start = metrics.innerGap, end = metrics.rule)
            .reportBounds("fhead:$nodeTag:${display.base}", ctx.onInspectBounds),
        superscript = display.superscript?.let { sup ->
            {
                Text(
                    text = sup,
                    color = ctx.textColor,
                    fontSize = subSize,
                    lineHeight = subSize.mathLineHeight(),
                    fontFamily = fonts.roman,
                )
            }
        },
        subscript = display.subscript?.let { sub ->
            {
                Text(
                    text = sub,
                    color = ctx.textColor,
                    fontSize = subSize,
                    lineHeight = subSize.mathLineHeight(),
                    fontFamily = fonts.roman,
                )
            }
        },
    ) {
        Text(
            text = display.base,
            color = ctx.textColor,
            fontSize = fontSize,
            lineHeight = fontSize.mathLineHeight(),
            fontFamily = fonts.roman,
            fontWeight = FontWeight.Normal,
        )
    }
}

@Composable
internal fun DerivHeadView(
    node: MathNode.DerivHead,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    nextDepth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val metrics = mathMetrics(fontSize)
    val dSize = ctx.fontSizeFor(nextDepth, scriptLevel)
    val orderPath = parentPath.child(nodeIndex, 0)
    val varPath = parentPath.child(nodeIndex, 1)
    val showOrder = node.order != null && (!node.order.isEmpty || ctx.isCursorInSlot(orderPath))
    val mirrorCtx = ctx.copy(editable = false, selection = null, caretMap = null, onInspectBounds = null)
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    FractionAxisLayout(
        barColor = ctx.textColor,
        metrics = metrics,
        nodeTag = "${nodeTag}_d",
        onInspectBounds = ctx.onInspectBounds,
        numerator = {
            ScriptAttachLayout(
                metrics = metrics,
                superscript = if (showOrder) {
                    { MathRowView(node.order!!, orderPath, depth, ctx, scriptLevel = scriptLevel + 1) }
                } else {
                    null
                },
            ) {
                Text("d", color = ctx.textColor, fontSize = dSize, lineHeight = dSize.mathLineHeight(), fontFamily = fonts.roman)
            }
        },
        denominator = {
            MathAxisRowLayout {
                Text("d", color = ctx.textColor, fontSize = dSize, lineHeight = dSize.mathLineHeight(), fontFamily = fonts.roman)
                ScriptAttachLayout(
                    metrics = metrics,
                    superscript = if (showOrder && !node.order!!.isEmpty) {
                        // Read-only mirrored order in denominator (`d^n / dx^n`) excluded from CaretMap.
                        { MathRowView(node.order, orderPath, depth, mirrorCtx, scriptLevel = scriptLevel + 1) }
                    } else {
                        null
                    },
                ) {
                    MathRowView(node.variable, varPath, nextDepth, varCtx, scriptLevel = scriptLevel)
                }
            }
        },
    )
}

@Composable
internal fun LimitHeadView(
    node: MathNode.LimitHead,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val metrics = mathMetrics(fontSize)
    val limSize = fontSize.limitSize()
    val subSize = ctx.fontSizeFor(depth, nextScript)
    val dirSize = ctx.fontSizeFor(depth, nextScript + 1)
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    OperatorWithLimitsLayout(
        metrics = metrics,
        modifier = Modifier
            .padding(start = metrics.innerGap, end = metrics.largeOperatorGap)
            .reportBounds("lim:$nodeTag", ctx.onInspectBounds),
        lower = {
            MathAxisRowLayout {
                MathRowView(node.variable, parentPath.child(nodeIndex, 0), depth, varCtx, scriptLevel = nextScript)
                Text("→", color = ctx.textColor, fontSize = subSize, lineHeight = subSize.mathLineHeight(), fontFamily = fonts.roman)
                ScriptAttachLayout(
                    metrics = metrics,
                    superscript = when (node.direction) {
                        LimitDirection.LEFT -> {
                            { Text("−", color = ctx.textColor, fontSize = dirSize, lineHeight = dirSize.mathLineHeight(), fontFamily = fonts.roman) }
                        }
                        LimitDirection.RIGHT -> {
                            { Text("+", color = ctx.textColor, fontSize = dirSize, lineHeight = dirSize.mathLineHeight(), fontFamily = fonts.roman) }
                        }
                        LimitDirection.BOTH -> null
                    },
                ) {
                    MathRowView(node.target, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = nextScript)
                }
            }
        },
    ) {
        Text("lim", color = ctx.textColor, fontSize = limSize, lineHeight = limSize.mathLineHeight(), fontFamily = fonts.roman)
    }
}

@Composable
internal fun SigmaHeadView(
    node: MathNode.SigmaHead,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val metrics = mathMetrics(fontSize)
    val sigSize = fontSize.sigmaSize()
    val subSize = ctx.fontSizeFor(depth, nextScript)
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    OperatorWithLimitsLayout(
        metrics = metrics,
        modifier = Modifier
            .padding(start = metrics.innerGap, end = metrics.largeOperatorGap)
            .reportBounds("sigma:$nodeTag", ctx.onInspectBounds),
        upper = { MathRowView(node.upper, parentPath.child(nodeIndex, 2), depth, ctx, scriptLevel = nextScript) },
        lower = {
            MathAxisRowLayout {
                MathRowView(node.variable, parentPath.child(nodeIndex, 0), depth, varCtx, scriptLevel = nextScript)
                Text("=", color = ctx.textColor, fontSize = subSize, lineHeight = subSize.mathLineHeight(), fontFamily = fonts.roman)
                MathRowView(node.lower, parentPath.child(nodeIndex, 1), depth, ctx, scriptLevel = nextScript)
            }
        },
    ) {
        Text("Σ", color = ctx.textColor, fontSize = sigSize, lineHeight = sigSize.mathLineHeight(), fontFamily = fonts.roman)
    }
}

@Composable
internal fun SystemNodeView(
    node: MathNode.SystemNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    nextDepth: Int,
    scriptLevel: Int,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val metrics = mathMetrics(ctx.fontSizeFor(nextDepth, scriptLevel))
    val showAddPill = ctx.editable && ctx.onStructureAction != null && node.rows.size < 4
    Column(
        horizontalAlignment = Alignment.Start,
        modifier = Modifier
            .padding(horizontal = metrics.sideSpace)
            .reportBounds("sys:$nodeTag", ctx.onInspectBounds),
    ) {
        SystemDelimitedStack(delim = StackDelimDto.BRACE, strokeColor = ctx.textColor, metrics = metrics) {
            Column(verticalArrangement = Arrangement.spacedBy(metrics.rowGap)) {
                node.rows.forEachIndexed { rIdx, eqRow ->
                    MathRowView(eqRow, parentPath.child(nodeIndex, rIdx), nextDepth, ctx, scriptLevel = scriptLevel)
                }
            }
        }
        if (showAddPill) {
            Spacer(Modifier.height(FluidSpacing.Tight))
            Box(modifier = Modifier.padding(start = metrics.braceWidth)) {
                CanvasAddPill(
                    contentDesc = ctx.addRowLabel,
                    tag = "add_sys_row:$nodeTag",
                    onInspectBounds = ctx.onInspectBounds,
                    onClick = { ctx.onStructureAction?.invoke(EditorCommand.AddSystemRow(NodeTarget(parentPath, nodeIndex))) },
                )
            }
        }
    }
}

@Composable
internal fun IntegralNodeView(
    node: MathNode.IntegralNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    fontSize: TextUnit,
    ctx: FormulaRenderContext,
) {
    val nextScript = scriptLevel + 1
    val metrics = mathMetrics(fontSize)
    val lowerPath = parentPath.child(nodeIndex, 0)
    val upperPath = parentPath.child(nodeIndex, 1)
    val cursorInBounds = ctx.isCursorInSlot(lowerPath) || ctx.isCursorInSlot(upperPath)
    val showBounds = node.isDefinite && (!node.lower!!.isEmpty || !node.upper!!.isEmpty || cursorInBounds)
    val boundName = OdeScopeResolver.boundVarNameFor(node)
    val bodyCtx = if (boundName != null) ctx.copy(boundVars = ctx.boundVars + boundName) else ctx
    val varCtx = ctx.copy(inBoundVarSlot = true)
    val fonts = LocalMathFonts.current

    MathAxisRowLayout(modifier = Modifier.padding(horizontal = metrics.innerGap)) {
        TexIntegralGlyph(color = ctx.textColor, metrics = metrics)
        if (showBounds) {
            Column(verticalArrangement = Arrangement.SpaceBetween, modifier = Modifier.padding(end = metrics.sideSpace)) {
                MathRowView(node.upper!!, upperPath, depth, ctx, scriptLevel = nextScript)
                Spacer(Modifier.height(metrics.largeOperatorGap))
                MathRowView(node.lower!!, lowerPath, depth, ctx, scriptLevel = nextScript)
            }
        }
        MathRowView(node.body, parentPath.child(nodeIndex, 2), depth, bodyCtx, scriptLevel = scriptLevel)
        Spacer(Modifier.width(metrics.largeOperatorGap))
        Text("d", color = ctx.textColor, fontSize = fontSize, lineHeight = fontSize.mathLineHeight(), fontFamily = fonts.roman)
        MathRowView(node.variable, parentPath.child(nodeIndex, 3), depth, varCtx, scriptLevel = scriptLevel)
    }
}

@Composable
internal fun DelimitedBox(
    strokeColor: Color,
    isAbs: Boolean,
    metrics: MathMetrics,
    content: @Composable () -> Unit,
) {
    val sidePad = if (isAbs) metrics.absWidth else metrics.parenWidth
    val policy = remember(metrics, sidePad) {
        MeasurePolicy { measurables, constraints ->
            val padX = sidePad.roundToPx()
            val extraHeight = metrics.innerGap.roundToPx()
            val padY = extraHeight / 2
            val innerP = measurables.first().measure(constraints.copy(minWidth = 0, minHeight = 0))
            layout(
                innerP.width + padX * 2,
                innerP.height + extraHeight,
                alignmentLines = mapOf(MathAxis to padY + innerP.mathAxisOrCenter()),
            ) {
                innerP.placeRelative(padX, padY)
            }
        }
    }
    Layout(
        content = content,
        modifier = Modifier
            .drawBehind { drawDelimiterStrokes(strokeColor, isAbs, metrics) },
        measurePolicy = policy,
    )
}

private fun DrawScope.drawDelimiterStrokes(strokeColor: Color, isAbs: Boolean, metrics: MathMetrics) {
    val stroke = metrics.rule.toPx()
    val h = size.height
    val w = size.width
    if (isAbs) {
        val xInset = metrics.absInset.toPx()
        val yInset = metrics.thinSpace.toPx()
        drawLine(strokeColor, Offset(xInset, yInset), Offset(xInset, h - yInset), stroke, StrokeCap.Butt)
        drawLine(strokeColor, Offset(w - xInset, yInset), Offset(w - xInset, h - yInset), stroke, StrokeCap.Butt)
    } else {
        val curveW = metrics.parenWidth.toPx().coerceAtMost(w * 0.45f)
        drawTexParen(isOpen = true, color = strokeColor, leftX = 0f, widthPx = curveW, heightPx = h)
        drawTexParen(isOpen = false, color = strokeColor, leftX = w - curveW, widthPx = curveW, heightPx = h)
    }
}
