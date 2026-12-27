package org.rustmath.ui.components

import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import org.rustmath.model.CompletenessDto
import org.rustmath.model.needsAnswerNotice
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.theme.LocalSemanticColors

/** Display the qualification alongside the answer, including in compact previews. */
@Composable
internal fun AnswerNotice(
    confidence: String,
    completeness: CompletenessDto?,
    label: String,
    strings: UiStrings,
) {
    if (!needsAnswerNotice(confidence, completeness)) return
    Text(
        text = label.ifBlank { strings.verifiedNumeric },
        style = MaterialTheme.typography.bodySmall,
        color = LocalSemanticColors.current.warning.ink,
        modifier = Modifier.semantics { liveRegion = LiveRegionMode.Polite },
    )
}
