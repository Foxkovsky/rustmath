package org.rustmath.ui.math

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import org.rustmath.editor.analysis.OdeScopeResolver
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.TokenKind
import org.rustmath.ui.theme.MathMetrics
import org.rustmath.ui.theme.mathLineHeight
import org.rustmath.ui.theme.mathMetrics

@Composable
internal fun MathNodeView(
    node: MathNode,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    ctx: FormulaRenderContext,
    prevNode: MathNode? = null,
) {
    val fontSize = ctx.fontSizeFor(depth, scriptLevel)
    val metrics = mathMetrics(fontSize)
    val nextDepth = depth + 1
    val nodeTag = "${pathTag(parentPath)}#$nodeIndex"

    when (node) {
        is MathNode.Token -> TokenNodeView(node, prevNode, fontSize, metrics, nodeTag, ctx)
        is MathNode.Fraction -> FractionNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, metrics, nodeTag, ctx)
        is MathNode.MixedFraction -> MixedFractionNodeView(node, parentPath, nodeIndex, depth, nextDepth, scriptLevel, metrics, nodeTag, ctx)
        is MathNode.Sup -> Box(
            modifier = Modifier
                .padding(horizontal = metrics.thinSpace)
                .reportBounds("sup:$nodeTag", ctx.onInspectBounds),
        ) {
            MathRowView(node.exp, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel + 1)
        }

        is MathNode.Sub -> Box(
            modifier = Modifier
                .padding(horizontal = metrics.thinSpace)
                .reportBounds("sub:$nodeTag", ctx.onInspectBounds),
        ) {
            MathRowView(node.sub, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel + 1)
        }

        is MathNode.Root -> RootNodeView(node, parentPath, nodeIndex, depth, scriptLevel, metrics, nodeTag, ctx)
        is MathNode.Abs -> DelimitedBox(strokeColor = ctx.textColor, isAbs = true, metrics = metrics) {
            MathRowView(node.inner, parentPath.child(nodeIndex, 0), depth, ctx, scriptLevel = scriptLevel)
        }

        is MathNode.FuncHead -> FuncHeadView(node, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.DerivHead -> DerivHeadView(node, parentPath, nodeIndex, depth, nextDepth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.LimitHead -> LimitHeadView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.SigmaHead -> SigmaHeadView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.Binom -> BinomNodeView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, nodeTag, ctx)
        is MathNode.MatrixNode -> MatrixNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, nodeTag, ctx)
        is MathNode.SystemNode -> SystemNodeView(node, parentPath, nodeIndex, nextDepth, scriptLevel, nodeTag, ctx)
        is MathNode.IntegralNode -> IntegralNodeView(node, parentPath, nodeIndex, depth, scriptLevel, fontSize, ctx)
    }
}

@Composable
private fun RootNodeView(
    node: MathNode.Root,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    scriptLevel: Int,
    metrics: MathMetrics,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val degPath = parentPath.child(nodeIndex, 0)
    val radPath = parentPath.child(nodeIndex, 1)
    val showDegree = node.degree != null && (!node.degree.isEmpty || ctx.isCursorInSlot(degPath))
    RadicalAxisLayout(
        strokeColor = ctx.textColor,
        metrics = metrics,
        nodeTag = nodeTag,
        onInspectBounds = ctx.onInspectBounds,
        degree = if (showDegree) {
            { MathRowView(node.degree!!, degPath, depth, ctx, scriptLevel = scriptLevel + 1) }
        } else {
            null
        },
        radicand = { MathRowView(node.radicand, radPath, depth, ctx, scriptLevel = scriptLevel) },
    )
}

@Composable
private fun FractionNodeView(
    node: MathNode.Fraction,
    parentPath: SlotPath,
    nodeIndex: Int,
    nextDepth: Int,
    scriptLevel: Int,
    metrics: MathMetrics,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val numPath = parentPath.child(nodeIndex, 0)
    val denPath = parentPath.child(nodeIndex, 1)
    FractionAxisLayout(
        barColor = ctx.textColor,
        metrics = metrics,
        nodeTag = nodeTag,
        numPath = numPath,
        denPath = denPath,
        caretMap = ctx.caretMap,
        onInspectBounds = ctx.onInspectBounds,
        numerator = { MathRowView(node.num, numPath, nextDepth, ctx, scriptLevel = scriptLevel) },
        denominator = { MathRowView(node.den, denPath, nextDepth, ctx, scriptLevel = scriptLevel) },
    )
}

@Composable
private fun MixedFractionNodeView(
    node: MathNode.MixedFraction,
    parentPath: SlotPath,
    nodeIndex: Int,
    depth: Int,
    nextDepth: Int,
    scriptLevel: Int,
    metrics: MathMetrics,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    val wholePath = parentPath.child(nodeIndex, 0)
    val numPath = parentPath.child(nodeIndex, 1)
    val denPath = parentPath.child(nodeIndex, 2)
    MathAxisRowLayout(
        modifier = Modifier
            .padding(horizontal = metrics.innerGap)
            .reportBounds("mfrac:$nodeTag", ctx.onInspectBounds),
    ) {
        MathRowView(node.whole, wholePath, depth, ctx, scriptLevel = scriptLevel)
        FractionAxisLayout(
            barColor = ctx.textColor,
            metrics = metrics,
            nodeTag = "${nodeTag}_f",
            numPath = numPath,
            denPath = denPath,
            caretMap = ctx.caretMap,
            onInspectBounds = ctx.onInspectBounds,
            numerator = { MathRowView(node.num, numPath, nextDepth, ctx, scriptLevel = scriptLevel) },
            denominator = { MathRowView(node.den, denPath, nextDepth, ctx, scriptLevel = scriptLevel) },
        )
    }
}

@Composable
private fun TokenNodeView(
    node: MathNode.Token,
    prevNode: MathNode?,
    fontSize: TextUnit,
    metrics: MathMetrics,
    nodeTag: String,
    ctx: FormulaRenderContext,
) {
    if (node.kind == TokenKind.LPAREN || node.kind == TokenKind.RPAREN) {
        AutoParenGlyph(
            isOpen = node.kind == TokenKind.LPAREN,
            isGhost = false,
            color = ctx.textColor,
            metrics = metrics,
            modifier = Modifier.reportBounds("tok:$nodeTag:${node.text}", ctx.onInspectBounds),
        )
        return
    }
    val rawDisplay = if (node.kind == TokenKind.OPERATOR) {
        MathNotation.displayOperator(node.text, ctx.locale)
    } else {
        MathTypography.displayConstantGlyph(node.text)
    }
    val displayText = MathTypography.normalizeOperatorGlyph(rawDisplay)
    val isItalicVar = (OdeScopeResolver.isBoundOrFreeVariable(node, ctx.boundVars, ctx.inBoundVarSlot) &&
        displayText.length <= 2) ||
        (node.kind == TokenKind.CONSTANT && MathTypography.isItalicConst(displayText))
    val isUnarySign = node.kind == TokenKind.OPERATOR &&
        (displayText == "−" || displayText == "+" || displayText == "±") &&
        MathTypography.isUnaryPrefixContext(prevNode)
    val fonts = LocalMathFonts.current
    val padMod = when {
        node.kind == TokenKind.RELATION -> Modifier.padding(horizontal = metrics.relationGap)
        isUnarySign -> Modifier.padding(start = metrics.thinSpace, end = metrics.bearing)
        node.kind == TokenKind.OPERATOR -> Modifier.padding(horizontal = metrics.operatorGap)
        node.kind == TokenKind.COMMA -> Modifier.padding(start = metrics.bearing, end = metrics.operatorGap)
        node.kind == TokenKind.POSTFIX -> Modifier.padding(start = metrics.bearing, end = metrics.thinSpace)
        else -> Modifier.padding(horizontal = metrics.bearing)
    }
    Text(
        text = displayText,
        color = ctx.textColor,
        fontSize = fontSize,
        lineHeight = fontSize.mathLineHeight(),
        fontFamily = if (isItalicVar) fonts.mathItalic else fonts.roman,
        fontStyle = if (isItalicVar) FontStyle.Italic else FontStyle.Normal,
        fontWeight = FontWeight.Normal,
        modifier = padMod.reportBounds("tok:$nodeTag:$displayText", ctx.onInspectBounds),
    )
}
