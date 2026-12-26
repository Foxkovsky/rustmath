package org.rustmath.ui.components

import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.RowScope
import androidx.compose.foundation.layout.size
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.material3.TopAppBar
import androidx.compose.material3.TopAppBarDefaults
import androidx.compose.material3.TopAppBarScrollBehavior
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.text.style.TextOverflow
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.theme.FluidSize

@OptIn(ExperimentalMaterial3Api::class)
@Composable
internal fun StepTopBar(
    title: String,
    strings: UiStrings,
    onBack: () -> Unit,
    scrollBehavior: TopAppBarScrollBehavior? = null,
    shortTitle: String? = null,
    actions: @Composable RowScope.() -> Unit,
) {
    TopAppBar(
        scrollBehavior = scrollBehavior,
        colors = TopAppBarDefaults.topAppBarColors(
            containerColor = MaterialTheme.colorScheme.background,
            scrolledContainerColor = MaterialTheme.colorScheme.surfaceContainer,
        ),
        navigationIcon = {
            IconButton(onClick = onBack, modifier = Modifier.size(FluidSize.TouchTarget)) {
                Icon(RustMathIcons.ArrowBack, contentDescription = strings.navigateBack)
            }
        },
        title = { StepBarTitle(title, shortTitle) },
        actions = actions,
    )
}

/** Use the space left by the actual set of actions, including at a large system font scale. */
@Composable
private fun StepBarTitle(title: String, shortTitle: String?) {
    val measurer = rememberTextMeasurer()
    val typography = MaterialTheme.typography
    BoxWithConstraints {
        fun fits(text: String, style: TextStyle) = measurer.measure(text, style).size.width <= constraints.maxWidth

        val short = shortTitle ?: title
        val (text, style) = when {
            shortTitle == null || fits(title, typography.titleLarge) -> title to typography.titleLarge
            fits(title, typography.titleMedium) -> title to typography.titleMedium
            fits(short, typography.titleLarge) -> short to typography.titleLarge
            fits(short, typography.titleMedium) -> short to typography.titleMedium
            else -> short to typography.titleSmall
        }
        Text(
            text,
            style = style,
            maxLines = 1,
            overflow = TextOverflow.Ellipsis,
            modifier = Modifier.semantics {
                heading()
                if (text != title) contentDescription = title
            },
        )
    }
}
