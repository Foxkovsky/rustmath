package org.rustmath.ui.plot

import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Slider
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.semantics.selected
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextDirection
import androidx.compose.ui.unit.dp
import org.rustmath.model.PlotParamSliderDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import kotlin.math.roundToInt

/**
 * Discrete parameter exploration controls backed solely by pre-verified snapshots.
 */
@OptIn(ExperimentalLayoutApi::class)
@Composable
internal fun PlotParamSliderControls(
    slider: PlotParamSliderDto,
    selectedIndex: Int,
    onSelectIndex: (Int) -> Unit,
    modifier: Modifier = Modifier,
) {
    val snapshots = slider.snapshots
    if (snapshots.size < 2) return
    val clamped = selectedIndex.coerceIn(0, snapshots.lastIndex)
    val current = snapshots[clamped]
    val scheme = MaterialTheme.colorScheme
    val haptics = rememberFluidHaptics()

    Column(
        verticalArrangement = Arrangement.spacedBy(6.dp),
        modifier = modifier.fillMaxWidth(),
    ) {
        FlowRow(
            modifier = Modifier.fillMaxWidth(),
            horizontalArrangement = Arrangement.spacedBy(8.dp),
            verticalArrangement = Arrangement.spacedBy(6.dp),
            itemVerticalAlignment = Alignment.CenterVertically,
        ) {
            Surface(
                shape = RoundedCornerShape(8.dp),
                color = scheme.primaryContainer,
            ) {
                MathLayout {
                    Text(
                        text = current.paramValueLabel,
                        style = MaterialTheme.typography.labelLarge,
                        fontWeight = FontWeight.SemiBold,
                        color = scheme.onPrimaryContainer,
                        modifier = Modifier.padding(horizontal = 10.dp, vertical = 4.dp),
                    )
                }
            }
            if (current.regimeLabel.isNotBlank()) {
                Surface(
                    shape = RoundedCornerShape(8.dp),
                    color = if (current.critical) scheme.tertiaryContainer else scheme.secondaryContainer,
                ) {
                    Text(
                        text = current.regimeLabel,
                        style = MaterialTheme.typography.labelMedium.copy(textDirection = TextDirection.ContentOrLtr),
                        color = if (current.critical) scheme.onTertiaryContainer else scheme.onSecondaryContainer,
                        modifier = Modifier.padding(horizontal = 10.dp, vertical = 4.dp),
                    )
                }
            }
        }

        Slider(
            value = clamped.toFloat(),
            onValueChange = { raw ->
                val next = raw.roundToInt().coerceIn(0, snapshots.lastIndex)
                if (next != clamped) {
                    haptics.tick()
                    onSelectIndex(next)
                }
            },
            valueRange = 0f..snapshots.lastIndex.toFloat(),
            steps = (snapshots.size - 2).coerceAtLeast(0),
            modifier = Modifier.fillMaxWidth(),
        )

        val chipIndices = snapshots.indices.filter { idx -> snapshots.size <= 7 || snapshots[idx].critical }
        if (chipIndices.isNotEmpty()) {
            FlowRow(
                horizontalArrangement = Arrangement.spacedBy(6.dp),
                verticalArrangement = Arrangement.spacedBy(6.dp),
            ) {
                chipIndices.forEach { idx ->
                    val snap = snapshots[idx]
                    val active = idx == clamped
                    Surface(
                        shape = RoundedCornerShape(8.dp),
                        color = if (active) scheme.primaryContainer else scheme.surfaceContainerHigh,
                        modifier = Modifier
                            .clip(RoundedCornerShape(8.dp))
                            .pressBounce()
                            .semantics { selected = active }
                            .clickable {
                                if (!active) {
                                    haptics.tick()
                                    onSelectIndex(idx)
                                }
                            },
                    ) {
                        MathLayout {
                            Text(
                                text = snap.paramValueLabel,
                                style = MaterialTheme.typography.labelSmall,
                                fontWeight = if (active) FontWeight.SemiBold else FontWeight.Normal,
                                color = if (active) scheme.onPrimaryContainer else scheme.onSurface,
                                modifier = Modifier.padding(horizontal = 8.dp, vertical = 4.dp),
                            )
                        }
                    }
                }
            }
        }
    }
}
