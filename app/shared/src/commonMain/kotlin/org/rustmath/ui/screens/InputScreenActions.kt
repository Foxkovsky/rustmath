package org.rustmath.ui.screens

import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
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
import androidx.compose.ui.unit.dp
import org.rustmath.editor.model.IncompleteReason
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.PRESS_SCALE_ROW
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.theme.FluidShapes

@Composable
internal fun IncompleteHintBanner(
    reason: IncompleteReason,
    strings: UiStrings,
    onClick: () -> Unit,
) {
    Surface(
        shape = FluidShapes.CardCompact,
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        modifier = Modifier
            .fillMaxWidth()
            .pressBounce(pressedScale = PRESS_SCALE_ROW)
            .clickable(onClick = onClick),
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
            modifier = Modifier.padding(horizontal = 14.dp, vertical = 10.dp),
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
            modifier = Modifier.pressBounce(enabled = enabled),
            contentPadding = PaddingValues(horizontal = 28.dp, vertical = 14.dp),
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
            Spacer(Modifier.width(8.dp))
            Icon(
                imageVector = RustMathIcons.ArrowForward,
                contentDescription = null,
                modifier = Modifier.size(18.dp),
            )
        }
    }
}
