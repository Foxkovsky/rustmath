package org.rustmath.ui.theme

import androidx.compose.ui.unit.dp

/** Physical handles and minimum touch distances are independent of math script size. */
internal object EditorMetrics {
    val CaretMin = 11.dp
    val CaretMax = 48.dp
    val ScrollMargin = FluidSize.TouchTarget
    val EdgeZone = 40.dp
    val HandleRadius = 6.5.dp
    val CanvasInset = FluidSpacing.Small
    const val HandleDropFactor = 0.85f
    val HandleSlop = FluidSize.TouchTarget / 2
    val DropStroke = 3.dp
    val DropDotRadius = 3.8.dp
    val DropMin = 18.dp
}
