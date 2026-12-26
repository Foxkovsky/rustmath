package org.rustmath.ui.icons

import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.StrokeJoin
import androidx.compose.ui.graphics.vector.ImageVector
import androidx.compose.ui.graphics.vector.PathBuilder
import androidx.compose.ui.graphics.vector.path
import org.rustmath.ui.theme.FluidIcon
import org.rustmath.ui.theme.FluidSize

internal fun strokeIcon(
    name: String,
    autoMirror: Boolean = false,
    block: ImageVector.Builder.() -> Unit,
): ImageVector = ImageVector.Builder(
    name = name,
    autoMirror = autoMirror,
    defaultWidth = FluidSize.Icon,
    defaultHeight = FluidSize.Icon,
    viewportWidth = 24f,
    viewportHeight = 24f,
).apply(block).build()

internal fun lineIcon(name: String, autoMirror: Boolean = false, draw: PathBuilder.() -> Unit) =
    strokeIcon(name, autoMirror) {
        path(
            stroke = FluidIcon.Ink,
            strokeLineWidth = FluidIcon.StrokeWidth,
            strokeLineCap = StrokeCap.Round,
            strokeLineJoin = StrokeJoin.Round,
            pathBuilder = draw,
        )
    }

internal object ActionIcons {
    val Edit = lineIcon("Edit") {
        moveTo(4f, 16f)
        lineTo(16.5f, 3.5f)
        curveTo(17.2f, 2.8f, 18.3f, 2.8f, 19f, 3.5f)
        lineTo(20.5f, 5f)
        curveTo(21.2f, 5.7f, 21.2f, 6.8f, 20.5f, 7.5f)
        lineTo(8f, 20f)
        lineTo(3f, 21f)
        close()
        moveTo(14.5f, 5.5f)
        lineTo(18.5f, 9.5f)
    }

    val Add = lineIcon("Add") {
        moveTo(5f, 12f)
        lineTo(19f, 12f)
        moveTo(12f, 5f)
        lineTo(12f, 19f)
    }
}

internal object PlotIcons {
    val ZoomIn = ActionIcons.Add
    val ZoomOut = lineIcon("ZoomOut") {
        moveTo(5f, 12f)
        lineTo(19f, 12f)
    }
    val Reset = lineIcon("Reset") {
        moveTo(3f, 4f)
        lineTo(3f, 10f)
        lineTo(9f, 10f)
        moveTo(3.5f, 10f)
        curveTo(5f, 4f, 12f, 1f, 17f, 5f)
        curveTo(23f, 9f, 21f, 18f, 15f, 20f)
        curveTo(10f, 22f, 5f, 19f, 4f, 15f)
    }
    val Pan = lineIcon("Pan") {
        moveTo(2f, 12f)
        lineTo(22f, 12f)
        moveTo(12f, 2f)
        lineTo(12f, 22f)
        moveTo(5f, 9f)
        lineTo(2f, 12f)
        lineTo(5f, 15f)
        moveTo(19f, 9f)
        lineTo(22f, 12f)
        lineTo(19f, 15f)
        moveTo(9f, 5f)
        lineTo(12f, 2f)
        lineTo(15f, 5f)
        moveTo(9f, 19f)
        lineTo(12f, 22f)
        lineTo(15f, 19f)
    }
}
