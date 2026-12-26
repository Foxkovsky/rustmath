package org.rustmath.ui.components

import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.size
import androidx.compose.material3.FilterChip
import androidx.compose.material3.FilterChipDefaults
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.role
import androidx.compose.ui.semantics.semantics
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize

/** A single choice inside a selectable group. Keep the selected mark visible in monochrome. */
@Composable
internal fun ChoiceChip(
    label: String,
    selected: Boolean,
    onSelect: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    FilterChip(
        selected = selected,
        onClick = onSelect,
        shape = FluidShapes.Chip,
        modifier = Modifier.heightIn(min = FluidSize.TouchTarget)
            .semantics { role = Role.RadioButton }
            .pressBounce(),
        colors = FilterChipDefaults.filterChipColors(
            selectedContainerColor = scheme.primaryContainer,
            selectedLabelColor = scheme.onPrimaryContainer,
            selectedLeadingIconColor = scheme.onPrimaryContainer,
        ),
        leadingIcon = if (selected) {
            { Icon(RustMathIcons.Check, contentDescription = null, modifier = Modifier.size(FluidSize.IconMedium)) }
        } else null,
        label = { Text(label) },
    )
}
