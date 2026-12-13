package org.rustmath.ui.motion

import androidx.compose.runtime.Composable

/** Desktop has no OS-wide animator scale; animations run at their natural speed. */
@Composable
actual fun rememberSystemMotionScale(): Float = 1f
