package org.rustmath.desktop

import androidx.compose.runtime.DisposableEffect
import androidx.compose.ui.graphics.vector.rememberVectorPainter
import androidx.compose.ui.unit.dp
import androidx.compose.ui.window.Window
import androidx.compose.ui.window.application
import androidx.compose.ui.window.rememberWindowState
import java.awt.Dimension
import org.rustmath.ui.RustMathApp
import org.rustmath.ui.icons.RustMathIcons

fun main() = application {
    Window(
        onCloseRequest = ::exitApplication,
        title = "RustMath",
        icon = rememberVectorPainter(RustMathIcons.RustMathLogo),
        state = rememberWindowState(width = 430.dp, height = 880.dp),
    ) {
        DisposableEffect(window) {
            val original = window.minimumSize
            window.minimumSize = Dimension(320, 560)
            onDispose { window.minimumSize = original }
        }
        RustMathApp()
    }
}
