package org.rustmath.ui.math

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DelimKindDto
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.UnaryOpDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathMetrics
import org.rustmath.ui.theme.mathLineHeight
import org.rustmath.ui.theme.mathMetrics

/** Font, color, depth, weight, diff mode, and locale threaded through the read-only renderer. */
internal data class DisplayStyle(
    val fontSize: TextUnit,
    val textColor: Color,
    val locale: LocaleDto,
    val depth: Int = 0,
    val fontWeight: FontWeight = FontWeight.Normal,
    val showDiffHighlights: Boolean = true,
    val scriptLevel: Int = 0,
    private val baseFontSize: TextUnit = fontSize,
) {
    val script get() = copy(
        fontSize = baseFontSize.atDepth(depth, scriptLevel + 1),
        scriptLevel = scriptLevel + 1,
    )

    val nestedFraction get() = copy(
        fontSize = baseFontSize.atDepth(depth + 1, scriptLevel),
        depth = depth + 1,
    )
}

/** Single-line math text rendered with the bundled TeX font set. */
@Composable
internal fun DisplayText(
    text: String,
    fontSize: TextUnit,
    color: Color,
    modifier: Modifier = Modifier,
    italic: Boolean = false,
    fontWeight: FontWeight = FontWeight.Normal,
) {
    val fonts = LocalMathFonts.current
    val normalized = MathTypography.normalizeOperatorGlyph(text)
    Text(
        text = normalized,
        color = color,
        fontSize = fontSize,
        lineHeight = fontSize.mathLineHeight(),
        modifier = modifier,
        fontFamily = if (italic) fonts.mathItalic else fonts.roman,
        fontStyle = if (italic) FontStyle.Italic else FontStyle.Normal,
        fontWeight = fontWeight,
    )
}

@Composable
internal fun DisplayText(
    text: String,
    style: DisplayStyle,
    modifier: Modifier = Modifier,
    italic: Boolean = false,
) {
    DisplayText(text, style.fontSize, style.textColor, modifier, italic, style.fontWeight)
}

/**
 * Read-only renderer for a [DisplayNodeDto] tree. Applies the optional [DiffRoleDto] semantic
 * Material 3 ink/wash styling when [showDiffHighlights] is enabled.
 */
@Composable
fun DisplayFormulaView(
    node: DisplayNodeDto,
    fontSize: TextUnit,
    textColor: Color,
    modifier: Modifier = Modifier,
    locale: LocaleDto = LocalFormulaLocale.current,
    fontWeight: FontWeight = FontWeight.Normal,
    showDiffHighlights: Boolean = true,
) = MathLayout {
    val mathFonts = rememberMathFontSet()
    CompositionLocalProvider(LocalMathFonts provides mathFonts) {
        Box(modifier = modifier) {
            DisplayNodeView(
                node,
                DisplayStyle(
                    fontSize = fontSize,
                    textColor = textColor,
                    locale = locale,
                    fontWeight = fontWeight,
                    showDiffHighlights = showDiffHighlights,
                ),
            )
        }
    }
}

@Composable
internal fun DisplayNodeView(node: DisplayNodeDto, style: DisplayStyle) {
    val role = node.diff.takeIf { style.showDiffHighlights }
    val tone = role?.let { LocalSemanticColors.current.highlight(it) }
    if (tone == null) {
        DisplayNodeKindView(node.node, style)
    } else {
        Box(Modifier.formulaHighlight(role, tone)) {
            DisplayNodeKindView(node.node, style.copy(textColor = tone.ink))
        }
    }
}

@Composable
private fun DisplayNodeKindView(kind: DisplayNodeKindDto, style: DisplayStyle) {
    when (kind) {
        is DisplayNodeKindDto.Atom -> {
            val glyph = when (kind.kind) {
                AtomKindDto.CONST -> MathTypography.displayConstantGlyph(kind.text)
                AtomKindDto.SYMBOL -> GREEK_GLYPHS[kind.text.removePrefix("\\")] ?: kind.text
                else -> kind.text
            }
            val italic = when (kind.kind) {
                AtomKindDto.SYMBOL -> MathTypography.isItalicSymbol(glyph)
                AtomKindDto.CONST -> MathTypography.isItalicConst(glyph)
                AtomKindDto.NUMBER -> false
            }
            DisplayText(glyph, style, Modifier.padding(horizontal = mathMetrics(style.fontSize).bearing), italic = italic)
        }

        is DisplayNodeKindDto.Sub -> ScriptAttachLayout(
            metrics = mathMetrics(style.fontSize),
            subscript = { DisplayNodeView(kind.index, style.script) },
        ) {
            DisplayNodeView(kind.base, style)
        }

        is DisplayNodeKindDto.Unary -> DisplayUnaryView(kind, style)

        is DisplayNodeKindDto.PlusMinus -> MathAxisRowLayout {
            DisplayNodeView(kind.left, style)
            DisplayText(" ± ", style)
            DisplayNodeView(kind.right, style)
        }

        is DisplayNodeKindDto.Add -> DisplayAddView(kind, style)

        is DisplayNodeKindDto.Mul -> MathAxisRowLayout {
            val isCrossProduct = kind.factors.size == 2 &&
                isColumnVector3(kind.factors[0].node) &&
                isColumnVector3(kind.factors[1].node)
            kind.factors.forEachIndexed { index, factor ->
                if (index > 0) {
                    if (isCrossProduct) {
                        DisplayText(" × ", style)
                    } else if (needsMulDot(kind.factors[index - 1].node, factor.node)) {
                        DisplayText(" ⋅ ", style)
                    }
                }
                DisplayNodeView(factor, style)
            }
        }

        is DisplayNodeKindDto.Frac -> {
            val childStyle = style.nestedFraction
            FractionAxisLayout(
                barColor = style.textColor,
                metrics = mathMetrics(style.fontSize),
                nodeTag = "display_frac",
                numerator = { DisplayNodeView(kind.num, childStyle) },
                denominator = { DisplayNodeView(kind.den, childStyle) },
            )
        }

        is DisplayNodeKindDto.Mixed -> {
            val childStyle = style.nestedFraction
            MathAxisRowLayout {
                DisplayNodeView(kind.whole, style)
                FractionAxisLayout(
                    barColor = style.textColor,
                    metrics = mathMetrics(style.fontSize),
                    nodeTag = "display_mixed",
                    numerator = { DisplayNodeView(kind.num, childStyle) },
                    denominator = { DisplayNodeView(kind.den, childStyle) },
                )
            }
        }

        is DisplayNodeKindDto.Pow -> ScriptAttachLayout(
            metrics = mathMetrics(style.fontSize),
            superscript = { DisplayNodeView(kind.exp, style.script) },
        ) {
            DisplayNodeView(kind.base, style)
        }

        is DisplayNodeKindDto.Root -> RadicalAxisLayout(
            strokeColor = style.textColor,
            metrics = mathMetrics(style.fontSize),
            nodeTag = "display_root",
            onInspectBounds = null,
            degree = kind.degree?.let { degree -> { DisplayNodeView(degree, style.script) } },
            radicand = { DisplayNodeView(kind.radicand, style) },
        )

        is DisplayNodeKindDto.Delimited -> DelimitedBox(
            strokeColor = style.textColor,
            isAbs = kind.kind == DelimKindDto.ABS,
            metrics = mathMetrics(style.fontSize),
        ) {
            DisplayNodeView(kind.inner, style)
        }

        is DisplayNodeKindDto.Rel -> MathAxisRowLayout {
            DisplayNodeView(kind.left, style)
            DisplayText(" ${kind.op.symbol()} ", style)
            DisplayNodeView(kind.right, style)
        }

        is DisplayNodeKindDto.Func -> DisplayFuncView(kind, style)
        is DisplayNodeKindDto.Deriv -> DisplayDerivView(kind, style)
        is DisplayNodeKindDto.Prime -> DisplayPrimeView(kind, style)
        is DisplayNodeKindDto.Limit -> DisplayLimitView(kind, style)
        is DisplayNodeKindDto.Integral -> DisplayIntegralView(kind, style)
        is DisplayNodeKindDto.EvalBar -> DisplayEvalBarView(kind, style)
        is DisplayNodeKindDto.Sigma -> DisplaySigmaView(kind, style)
        is DisplayNodeKindDto.Matrix -> DisplayMatrixView(kind, style)
        is DisplayNodeKindDto.Stack -> DisplayStackView(kind, style)
        is DisplayNodeKindDto.IntervalSet -> DisplayIntervalSetView(kind, style)
        is DisplayNodeKindDto.Binom -> DisplayBinomView(kind, style)
    }
}

@Composable
private fun DisplayUnaryView(kind: DisplayNodeKindDto.Unary, style: DisplayStyle) {
    when (kind.op) {
        UnaryOpDto.NEG -> MathAxisRowLayout {
            DisplayText("−", style)
            DisplayNodeView(kind.arg, style)
        }

        UnaryOpDto.PLUS_MINUS -> MathAxisRowLayout {
            DisplayText("±", style)
            DisplayNodeView(kind.arg, style)
        }

        UnaryOpDto.FACTORIAL -> MathAxisRowLayout {
            DisplayNodeView(kind.arg, style)
            DisplayText("!", style)
        }

        UnaryOpDto.OVERLINE -> Box(
            modifier = Modifier
                .padding(top = mathMetrics(style.fontSize).innerGap)
                .drawBehind {
                    val stroke = MathMetrics(style.fontSize.toDp()).rule.toPx()
                    drawLine(style.textColor, Offset(0f, stroke / 2f), Offset(size.width, stroke / 2f), stroke)
                },
        ) {
            DisplayNodeView(kind.arg, style)
        }

        UnaryOpDto.PERCENT -> MathAxisRowLayout {
            DisplayNodeView(kind.arg, style)
            DisplayText("%", style)
        }
    }
}

@Composable
private fun DisplayAddView(kind: DisplayNodeKindDto.Add, style: DisplayStyle) {
    MathAxisRowLayout {
        kind.terms.forEachIndexed { index, term ->
            val negated = if (index == 0) {
                null
            } else {
                (term.node as? DisplayNodeKindDto.Unary)?.takeIf { it.op == UnaryOpDto.NEG }
            }
            if (index > 0) DisplayText(if (negated != null) " − " else " + ", style)
            if (negated != null) {
                DisplayNodeView(negated.arg.copy(diff = term.diff ?: negated.arg.diff), style)
            } else {
                DisplayNodeView(term, style)
            }
        }
    }
}

private fun isColumnVector3(kind: DisplayNodeKindDto): Boolean =
    kind is DisplayNodeKindDto.Matrix &&
        kind.rows.size == 3 &&
        kind.rows.all { it.size == 1 }

private val GREEK_GLYPHS = mapOf(
    "alpha" to "α", "beta" to "β", "gamma" to "γ", "delta" to "δ",
    "epsilon" to "ε", "theta" to "θ", "lambda" to "λ", "mu" to "μ",
    "sigma" to "σ", "omega" to "ω", "phi" to "φ", "psi" to "ψ",
    "rho" to "ρ", "tau" to "τ",
)

private fun needsMulDot(prev: DisplayNodeKindDto, next: DisplayNodeKindDto): Boolean {
    val nextIsNum = when (next) {
        is DisplayNodeKindDto.Atom -> next.kind == org.rustmath.model.AtomKindDto.NUMBER
        is DisplayNodeKindDto.Pow -> (next.base.node as? DisplayNodeKindDto.Atom)?.kind == org.rustmath.model.AtomKindDto.NUMBER
        is DisplayNodeKindDto.Frac, is DisplayNodeKindDto.Mixed, is DisplayNodeKindDto.Unary,
        is DisplayNodeKindDto.Binom, is DisplayNodeKindDto.Matrix -> true
        else -> false
    }
    return nextIsNum || prev is DisplayNodeKindDto.Frac || prev is DisplayNodeKindDto.Mixed || prev is DisplayNodeKindDto.Matrix
}

private fun RelOpDto.symbol(): String = when (this) {
    RelOpDto.EQ -> "="
    RelOpDto.NEQ -> "≠"
    RelOpDto.LT -> "<"
    RelOpDto.LE -> "≤"
    RelOpDto.GT -> ">"
    RelOpDto.GE -> "≥"
}
