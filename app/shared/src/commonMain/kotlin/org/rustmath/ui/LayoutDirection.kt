package org.rustmath.ui

import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.rememberScrollState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.LayoutDirection
import org.rustmath.model.LocaleDto
import org.rustmath.ui.math.LocalFormulaLocale

@Composable
internal fun ProvideAppLocale(locale: LocaleDto, content: @Composable () -> Unit) {
    val direction = if (locale == LocaleDto.AR) LayoutDirection.Rtl else LayoutDirection.Ltr
    CompositionLocalProvider(
        LocalFormulaLocale provides locale,
        LocalLayoutDirection provides direction,
        content = content,
    )
}

@Composable
internal fun MathLayout(content: @Composable () -> Unit) {
    CompositionLocalProvider(LocalLayoutDirection provides LayoutDirection.Ltr, content = content)
}

// Scope the scroll origin as well as the formula so long equations start at the left.
@Composable
internal fun MathScroll(
    modifier: Modifier = Modifier,
    state: ScrollState = rememberScrollState(),
    content: @Composable () -> Unit,
) = MathLayout {
    Box(modifier.horizontalScroll(state)) { content() }
}
