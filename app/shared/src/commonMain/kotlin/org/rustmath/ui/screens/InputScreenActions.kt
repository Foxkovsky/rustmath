package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.material3.Button
import androidx.compose.material3.ButtonDefaults
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.font.FontWeight
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing

@Composable
internal fun IncompleteHintBanner(
    reason: IncompleteReason,
    strings: UiStrings,
    onClick: () -> Unit,
) {
    Surface(
        onClick = onClick,
        shape = FluidShapes.CardCompact,
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = Modifier
            .fillMaxWidth()
            .heightIn(min = FluidSize.TouchTarget)
            .pressBounce(pressedScale = PRESS_SCALE_ROW),
    ) {
        Text(
            text = when (reason) {
                IncompleteReason.TOO_DEEP -> strings.tooDeepHint
                IncompleteReason.EMPTY_SLOT,
                IncompleteReason.MISSING_BASE,
                IncompleteReason.EMPTY_GROUP,
                -> strings.fillEmptySlotHint

                else -> strings.finishExpressionHint
            },
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
            modifier = Modifier.padding(horizontal = FluidSpacing.Standard, vertical = FluidSpacing.Medium),
        )
    }
}

@Composable
internal fun ShowStepsButton(
    label: String,
    enabled: Boolean,
    onClick: () -> Unit,
) {
    Box(
        contentAlignment = Alignment.Center,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Button(
            onClick = onClick,
            enabled = enabled,
            shape = FluidShapes.Pill,
            modifier = Modifier.heightIn(min = FluidSize.TouchTarget).pressBounce(enabled = enabled),
            contentPadding = PaddingValues(horizontal = FluidSpacing.Section, vertical = FluidSpacing.Medium),
            colors = ButtonDefaults.buttonColors(
                containerColor = MaterialTheme.colorScheme.primary,
                contentColor = MaterialTheme.colorScheme.onPrimary,
            ),
        ) {
            Text(
                text = label,
                style = MaterialTheme.typography.titleMedium,
                fontWeight = FontWeight.SemiBold,
            )
            Spacer(Modifier.width(FluidSpacing.Small))
            Icon(
                imageVector = RustMathIcons.ArrowForward,
                contentDescription = null,
                modifier = Modifier.size(FluidSize.IconMedium),
            )
        }
    }
}
