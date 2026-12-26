package org.rustmath.ui

import androidx.compose.foundation.focusable
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.input.key.Key
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.input.key.key
import androidx.compose.ui.input.key.onPreviewKeyEvent
import androidx.compose.ui.input.key.type

@Composable
internal actual fun Modifier.platformBackHandler(onBack: (() -> Unit)?): Modifier {
    if (onBack == null) return this
    val focus = remember { FocusRequester() }
    LaunchedEffect(focus) { focus.requestFocus() }
    // Require a matching down event. A sheet may have consumed the first half of Escape.
    val escape = remember(onBack) { EscapePress() }
    return onPreviewKeyEvent {
        if (it.key != Key.Escape) return@onPreviewKeyEvent false
        when (it.type) {
            KeyEventType.KeyDown -> escape.pending = true
            KeyEventType.KeyUp -> if (escape.pending) {
                escape.pending = false
                onBack()
            }
        }
        true
    }.focusRequester(focus).focusable()
}

private class EscapePress(var pending: Boolean = false)
