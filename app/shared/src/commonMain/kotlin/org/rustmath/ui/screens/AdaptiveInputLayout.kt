package org.rustmath.ui.screens

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.expandHorizontally
import androidx.compose.animation.expandVertically
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.shrinkHorizontally
import androidx.compose.animation.shrinkVertically
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.WindowInsets
import androidx.compose.foundation.layout.asPaddingValues
import androidx.compose.foundation.layout.consumeWindowInsets
import androidx.compose.foundation.layout.fillMaxHeight
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.safeDrawing
import androidx.compose.foundation.layout.safeDrawingPadding
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.IntSize
import org.rustmath.ui.keyboard.KeyboardDock
import org.rustmath.ui.keyboard.PaddedGrid
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.KeyboardMetrics
import org.rustmath.ui.theme.LocalSemanticColors

/** Keep the editor usable when the five key rows would consume the entire window. */
@Composable
internal fun AdaptiveInputLayout(
    modifier: Modifier,
    keyboardVisible: Boolean,
    collapsed: Boolean,
    strip: @Composable () -> Unit,
    grid: @Composable () -> Unit,
    topBar: @Composable () -> Unit,
    content: @Composable (modifier: Modifier, compact: Boolean) -> Unit,
) {
    val background = MaterialTheme.colorScheme.background
    val scale = LocalMotionScale.current
    val size = FluidMotion.Sheet.spec(scale, IntSize.VisibilityThreshold)
    val fade = FluidMotion.NavFade.float(scale)
    val safe = WindowInsets.safeDrawing.asPaddingValues()
    val direction = LocalLayoutDirection.current
    val scroll = rememberScrollState()
    BoxWithConstraints(modifier.fillMaxSize().background(background)) {
        val width = maxWidth - safe.calculateLeftPadding(direction) - safe.calculateRightPadding(direction)
        val height = maxHeight - safe.calculateTopPadding() - safe.calculateBottomPadding()
        val split = height < KeyboardMetrics.StackedHeight &&
            width >= KeyboardMetrics.SidePanelWidth + KeyboardMetrics.EditorPanelWidth
        val inline = !split && height < KeyboardMetrics.StackedHeight
        val panel = (width / 2).coerceIn(KeyboardMetrics.SidePanelWidth, KeyboardMetrics.SidePanelMaxWidth)

        @Composable
        fun BottomKeyboard() {
            AnimatedVisibility(
                visible = keyboardVisible,
                enter = expandVertically(size) + fadeIn(fade),
                exit = shrinkVertically(size) + fadeOut(fade),
            ) {
                KeyboardDock {
                    strip()
                    if (!split && !collapsed) PaddedGrid(grid)
                }
            }
        }

        Row(if (split) Modifier.fillMaxSize().safeDrawingPadding() else Modifier.fillMaxSize()) {
            Scaffold(
                modifier = Modifier.weight(1f).fillMaxHeight(),
                containerColor = background,
                topBar = topBar,
                bottomBar = { if (!inline) BottomKeyboard() },
            ) { padding ->
                Column(Modifier.fillMaxSize().padding(padding).consumeWindowInsets(padding).verticalScroll(scroll)) {
                    content(
                        Modifier.fillMaxWidth().padding(horizontal = FluidSpacing.Screen),
                        height < KeyboardMetrics.StackedHeight,
                    )
                    if (inline) BottomKeyboard()
                }
            }
            if (split) {
                AnimatedVisibility(
                    visible = keyboardVisible && !collapsed,
                    enter = expandHorizontally(size) + fadeIn(fade),
                    exit = shrinkHorizontally(size) + fadeOut(fade),
                ) {
                    Box(
                        Modifier.width(panel).fillMaxHeight().background(LocalSemanticColors.current.keyboardBase),
                        contentAlignment = Alignment.Center,
                    ) {
                        if (height >= FluidSize.TouchTarget * 5) grid() else {
                            Column(Modifier.verticalScroll(rememberScrollState())) {
                                Box(Modifier.height(FluidSize.TouchTarget * 5)) { grid() }
                            }
                        }
                    }
                }
            }
        }
    }
}
