package org.rustmath.ui.screens

import androidx.compose.animation.animateColorAsState
import androidx.compose.animation.animateContentSize
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.selection.selectableGroup
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.FilterChip
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.PlainTooltip
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TooltipAnchorPosition
import androidx.compose.material3.TooltipBox
import androidx.compose.material3.TooltipDefaults
import androidx.compose.material3.rememberTooltipState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.IntSize
import kotlinx.coroutines.launch
import org.rustmath.model.ActionHintDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.TextSpanDto
import org.rustmath.model.extractCandidateVariables
import org.rustmath.ui.components.AnswerNotice
import org.rustmath.ui.components.ChoiceChip
import org.rustmath.ui.components.DomainLine
import org.rustmath.ui.components.leadingAccent
import org.rustmath.ui.glass.opticalGlassChrome
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.isolateMath
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidGlass
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.LocalIsDarkTheme
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathTextSize

@Composable
internal fun LiveResultCard(
    response: SolveResponse?,
    selectedTargetVar: String?,
    isStale: Boolean,
    strings: UiStrings,
    onSelectTargetVar: (String) -> Unit,
    onApplyActionHint: ((ActionHintDto) -> Unit)? = null,
    modifier: Modifier = Modifier,
    isSolving: Boolean = false,
    onOpenExamples: (() -> Unit)? = null,
) {
    val status = liveResultStatus(response, isStale, isSolving)
    if (status == LiveResultStatus.Idle) return
    val motionScale = LocalMotionScale.current
    val accentColor by animateColorAsState(
        targetValue = status.ink(),
        animationSpec = FluidMotion.NavFade.spec(motionScale),
        label = "live_result_status",
    )
    val darkTheme = LocalIsDarkTheme.current
    val cardTint = MaterialTheme.colorScheme.surfaceContainerLow.copy(alpha = FluidGlass.opacity(darkTheme, false))
    // Preserve M3 Surface content-color scoping & TalkBack traversal group while drawing optical glass chrome.
    Surface(
        shape = FluidShapes.CardCompact,
        color = Color.Transparent,
        contentColor = MaterialTheme.colorScheme.onSurface,
        // Result changes morph height with a spring instead of jumping; the keyboard below is unaffected.
        modifier = modifier
            .fillMaxWidth()
            .animateContentSize(FluidMotion.Morph.spec(motionScale, IntSize.VisibilityThreshold)),
    ) {
        Column(
            modifier = Modifier
                .fillMaxWidth()
                .opticalGlassChrome(FluidShapes.CardCompact, cardTint, darkTheme, clip = false)
                .leadingAccent { accentColor }
                .padding(horizontal = FluidSpacing.Screen, vertical = FluidSpacing.Standard),
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
        ) {
            LiveResultHeading(status, isSolving, strings)
            if (response?.ok == true) {
                LiveAnswerBody(response, isStale, strings)
            } else if (response != null && !isStale) {
                LiveErrorBody(response, selectedTargetVar, strings, onSelectTargetVar)
            }
            if (!isStale && response != null) {
                if (onApplyActionHint != null && response.availableActions.isNotEmpty()) {
                    ActionHintChips(response.availableActions, onApplyActionHint)
                } else if (status == LiveResultStatus.Error && onOpenExamples != null) {
                    TextButton(onClick = onOpenExamples) { Text(strings.examplesTitle) }
                }
            }
        }
    }
}

@Composable
private fun LiveAnswerBody(
    response: SolveResponse,
    isStale: Boolean,
    strings: UiStrings,
) {
    if (response.answerSpans.isNotEmpty()) {
        TextSpansView(
            spans = response.answerSpans,
            textStyle = MaterialTheme.typography.titleMedium,
            mathFontSize = MathTextSize.Preview,
            textColor = MaterialTheme.colorScheme.onSurface,
        )
    } else {
        Text(
            text = response.answer,
            style = MaterialTheme.typography.titleMedium,
            color = MaterialTheme.colorScheme.onSurface,
        )
    }
    AnswerNotice(response.confidence, response.completeness, response.confidenceLabel, strings)
    if (!isStale) LiveAnswerMetadata(response = response, strings = strings)
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun ActionHintChips(
    actions: List<ActionHintDto>,
    onApplyActionHint: (ActionHintDto) -> Unit,
) {
    val haptics = rememberFluidHaptics()
    FlowRow(horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small)) {
        actions.forEach { action ->
            FilterChip(
                selected = action.active,
                onClick = { haptics.tick(); onApplyActionHint(action) },
                modifier = Modifier.heightIn(min = FluidSize.TouchTarget).pressBounce(),
                label = { Text(action.label) },
                trailingIcon = if (action.active) {
                    {
                        Icon(
                            imageVector = RustMathIcons.Close,
                            contentDescription = null,
                            modifier = Modifier.size(FluidSize.IconSmall),
                        )
                    }
                } else {
                    null
                },
            )
        }
    }
}

@Composable
private fun LiveAnswerMetadata(
    response: SolveResponse,
    strings: UiStrings,
) {
    if (response.alternativeFormSpans.isNotEmpty()) {
        val joined = buildList {
            add(TextSpanDto.Text(strings.labelPrefix(strings.alternateForms)))
            response.alternativeFormSpans.forEachIndexed { idx, form ->
                if (idx > 0) add(TextSpanDto.Text("  ·  "))
                addAll(form)
            }
        }
        TextSpansView(
            spans = joined,
            textStyle = MaterialTheme.typography.bodyMedium,
            mathFontSize = MathTextSize.Inline,
            textColor = MaterialTheme.colorScheme.onSurfaceVariant,
            showDiffHighlights = false,
        )
    } else if (response.alternativeForms.isNotEmpty()) {
        Text(
            text = "${strings.labelPrefix(strings.alternateForms)}${isolateMath(response.alternativeForms.joinToString("  ·  "))}",
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
    }
    DomainLine(response.domain, response.domainSpans, strings)
    val methodCount = maxOf(response.alternativeEligibleCount, 1 + response.alternatives.size)
    if (methodCount > 1) {
        Text(
            text = strings.methodsAvailable(methodCount),
            style = MaterialTheme.typography.labelMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun LiveErrorBody(
    response: SolveResponse,
    selectedTargetVar: String?,
    strings: UiStrings,
    onSelectTargetVar: (String) -> Unit,
) {
    val err = response.error
    val candidates = remember(err) { err?.extractCandidateVariables().orEmpty() }
    val haptics = rememberFluidHaptics()
    if (!err?.message.isNullOrBlank()) {
        Text(
            text = err.message,
            style = MaterialTheme.typography.bodyLarge,
            color = MaterialTheme.colorScheme.onSurface,
        )
    }
    if (candidates.isNotEmpty()) {
        Text(
            text = strings.solveForVar,
            style = MaterialTheme.typography.labelLarge,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        FlowRow(
            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            verticalArrangement = Arrangement.spacedBy(FluidSpacing.Tight),
            modifier = Modifier.selectableGroup(),
        ) {
            candidates.forEach { variable ->
                ChoiceChip(variable, selected = selectedTargetVar == variable) {
                    haptics.confirm()
                    onSelectTargetVar(variable)
                }
            }
        }
    }
}

/**
 * Discreet verification icon at the end of a solution showing proof status and step count
 * inside a Material 3 tooltip on tap, long-press, or hover.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun VerificationTooltipIcon(
    confidence: String,
    confidenceLabel: String,
    verifiedStepCount: Int,
    strings: UiStrings,
    modifier: Modifier = Modifier,
) {
    val tooltipText = buildList {
        val status = confidenceLabel.ifBlank {
            if (confidence == "numeric") strings.verifiedNumeric else strings.verifiedProved
        }
        if (status.isNotBlank()) add(status)
        if (verifiedStepCount > 0) add(strings.verifiedStepsCount(verifiedStepCount))
    }.joinToString(" · ")
    if (tooltipText.isBlank()) return

    val tooltipState = rememberTooltipState(isPersistent = false)
    val scope = rememberCoroutineScope()
    val tint = LocalSemanticColors.current.success.ink

    TooltipBox(
        positionProvider = TooltipDefaults.rememberTooltipPositionProvider(TooltipAnchorPosition.Above),
        tooltip = {
            PlainTooltip {
                Text(text = tooltipText, style = MaterialTheme.typography.bodySmall)
            }
        },
        state = tooltipState,
        modifier = modifier,
    ) {
        IconButton(
            onClick = { scope.launch { tooltipState.show() } },
            modifier = Modifier.size(FluidSize.TouchTarget),
        ) {
            Icon(
                imageVector = RustMathIcons.Verified,
                contentDescription = tooltipText,
                tint = tint,
                modifier = Modifier.size(FluidSize.IconSmall),
            )
        }
    }
}
