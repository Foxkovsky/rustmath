package org.rustmath.ui

import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier

/** A null action yields Back to a modal window or to the incoming route. */
@Composable
internal expect fun Modifier.platformBackHandler(onBack: (() -> Unit)?): Modifier
