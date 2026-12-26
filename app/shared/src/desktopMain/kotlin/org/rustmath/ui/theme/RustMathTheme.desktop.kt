package org.rustmath.ui.theme

import androidx.compose.material3.ColorScheme
import androidx.compose.runtime.Composable

internal actual val supportsDynamicColor: Boolean get() = false

@Composable
actual fun platformDynamicColorScheme(darkTheme: Boolean): ColorScheme? = null

@Composable
internal actual fun SyncLaunchTheme(mode: ThemeMode) = Unit

@Composable
internal actual fun SyncSystemBars(dark: Boolean) = Unit
