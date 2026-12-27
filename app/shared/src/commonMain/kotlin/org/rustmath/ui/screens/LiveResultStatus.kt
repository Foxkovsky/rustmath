package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.size
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.needsAnswerNotice
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.icons.lineIcon
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.LocalSemanticColors

internal enum class LiveResultStatus {
    Idle, Loading, Previous, Answer, Candidates, Clarification, Error,
}

/** A stale error or variable choice belongs to the old expression and can never be applied. */
internal fun liveResultStatus(response: SolveResponse?, stale: Boolean, busy: Boolean): LiveResultStatus = when {
    stale && response?.ok == true -> LiveResultStatus.Previous
    stale || response == null -> if (busy) LiveResultStatus.Loading else LiveResultStatus.Idle
    response.ok && needsAnswerNotice(response.confidence, response.completeness) -> LiveResultStatus.Candidates
    response.ok -> LiveResultStatus.Answer
    response.error?.code == ErrorCodeDto.NEEDS_ASSUMPTION -> LiveResultStatus.Clarification
    else -> LiveResultStatus.Error
}

@Composable
internal fun LiveResultStatus.ink(): Color = when (this) {
    LiveResultStatus.Answer -> LocalSemanticColors.current.success.ink
    LiveResultStatus.Candidates, LiveResultStatus.Clarification -> LocalSemanticColors.current.warning.ink
    LiveResultStatus.Error -> LocalSemanticColors.current.error.ink
    else -> MaterialTheme.colorScheme.onSurfaceVariant
}

private val warningIcon by lazy {
    lineIcon("Warning") {
        moveTo(12f, 3f)
        lineTo(22f, 20f)
        lineTo(2f, 20f)
        close()
        moveTo(12f, 9f)
        lineTo(12f, 13f)
        moveTo(12f, 16.5f)
        lineTo(12f, 16.6f)
    }
}

@Composable
internal fun LiveResultHeading(status: LiveResultStatus, busy: Boolean, strings: UiStrings) {
    val label = when (status) {
        LiveResultStatus.Idle -> return
        LiveResultStatus.Loading -> strings.calculating
        LiveResultStatus.Answer, LiveResultStatus.Candidates -> strings.answerLabel
        LiveResultStatus.Previous -> strings.previousAnswer
        LiveResultStatus.Clarification -> strings.clarificationNeeded
        LiveResultStatus.Error -> strings.solveFailed
    }
    val icon = when (status) {
        LiveResultStatus.Answer -> RustMathIcons.Check
        LiveResultStatus.Previous -> RustMathIcons.History
        LiveResultStatus.Clarification -> RustMathIcons.QuestionMark
        LiveResultStatus.Error, LiveResultStatus.Candidates -> warningIcon
        else -> null
    }
    val color = status.ink()
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        modifier = Modifier.fillMaxWidth(),
    ) {
        if (icon != null) {
            Icon(icon, contentDescription = null, tint = color, modifier = Modifier.size(FluidSize.IconMedium))
        }
        Text(
            text = label,
            style = MaterialTheme.typography.labelLarge,
            color = color,
            modifier = Modifier.weight(1f).semantics {
                heading()
                liveRegion = LiveRegionMode.Polite
            },
        )
        if (busy) {
            if (LocalMotionScale.current > 0f) {
                CircularProgressIndicator(
                    modifier = Modifier.size(FluidSize.IconSmall),
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                    strokeWidth = FluidSize.Stroke,
                )
            } else if (status != LiveResultStatus.Loading) {
                Text(
                    text = strings.calculating,
                    style = MaterialTheme.typography.labelMedium,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                    modifier = Modifier.weight(1f, fill = false),
                )
            }
        }
    }
}
