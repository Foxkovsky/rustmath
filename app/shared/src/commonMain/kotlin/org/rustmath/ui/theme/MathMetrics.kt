package org.rustmath.ui.theme

import androidx.compose.runtime.Composable
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlin.jvm.JvmInline

/** Convert the type size through Density, including the platform font scaling curve. */
@Composable
internal fun mathMetrics(size: TextUnit): MathMetrics =
    MathMetrics(with(LocalDensity.current) { size.toDp() })

/** A glyph is measured relative to its local em, with optical floors for thin strokes. */
@JvmInline
internal value class MathMetrics(val em: Dp) {
    val bearing get() = em / 56
    val thinSpace get() = em / 28
    val innerGap get() = em / 14
    val sideSpace get() = em * 0.11f
    val operatorGap get() = em * 0.12f
    val largeOperatorGap get() = em / 7
    val relationGap get() = em * 0.20f
    val fractionGap get() = (em * 0.09f).coerceAtLeast(1.5.dp)
    val fractionInset get() = (em * 0.17f).coerceAtLeast(2.dp)
    val rule get() = (em * 0.05f).coerceAtLeast(FluidSize.Hairline)
    val radicalHook get() = (em * 0.5f).coerceAtLeast(8.dp)
    val radicalGap get() = (em * 0.16f).coerceAtLeast(2.dp)
    val radicalStroke get() = (em * 0.057f).coerceAtLeast(FluidSize.Hairline)
    val parenWidth get() = (em * 0.30f).coerceAtLeast(5.dp)
    val parenHeight get() = (em * LINE_HEIGHT).coerceAtLeast(FluidSize.IconSmall)
    val absInset get() = em * 0.09f
    val absWidth get() = em * 0.22f
    val slotWidth get() = (em * 0.9f).coerceAtLeast(18.dp)
    val slotHeight get() = (em * 1.15f).coerceAtLeast(FluidSize.Icon)
    val baseWidth get() = (em * 0.78f).coerceAtLeast(FluidSize.IconSmall)
    val baseHeight get() = (em * 1.05f).coerceAtLeast(FluidSize.IconMedium)
    val binomialOffset get() = em * 0.33f
    val integralHeight get() = (em * 1.75f).coerceAtLeast(FluidSize.Logo)
    val integralWidth get() = integralHeight * 0.42f
    val integralStroke get() = (em * 0.055f).coerceAtLeast(FluidSize.Hairline)
    val rowGap get() = em * 0.22f
    val columnGap get() = em * 0.36f
    val bracketWidth get() = em * 0.43f
    val braceWidth get() = em * 0.54f
    val matrixBarWidth get() = em * 0.25f
    val matrixSide get() = em * 0.32f
    val augmentationGap get() = em * 0.29f
    val bracketHook get() = em * 0.18f

    companion object {
        const val LINE_HEIGHT = 1.18f
        val SlotCorner = 5.dp
        val SlotInset = 2.5.dp
        val SlotStroke = 1.2.dp
        val ActiveStroke = 1.5.dp
        val Dash = 5.dp
        val DashGap = 4.dp
        val HighlightStroke = 1.4.dp
        val HighlightCorner = 4.dp
        val MinParenStroke = 1.1.dp
        val MinParenTip = 0.65.dp
        val MinIntegralBulb = 1.4.dp
    }
}

internal fun TextUnit.mathLineHeight(): TextUnit = this * MathMetrics.LINE_HEIGHT

internal fun TextUnit.mathScale(ratio: Float): TextUnit =
    (value * ratio).coerceAtLeast(MathTextSize.Tick.value).sp

internal fun TextUnit.limitSize(): TextUnit = mathScale(0.90f)
internal fun TextUnit.sigmaSize(): TextUnit = mathScale(1.40f)
