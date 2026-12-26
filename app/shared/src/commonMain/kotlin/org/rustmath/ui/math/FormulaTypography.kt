package org.rustmath.ui.math

import androidx.compose.ui.unit.TextUnit
import org.rustmath.ui.theme.mathScale

/** Fraction nesting and script levels are independent in both renderers. */
internal fun TextUnit.atDepth(depth: Int, scriptLevel: Int): TextUnit =
    mathScale(FormulaLayoutMetrics.scaleFor(depth, scriptLevel))
