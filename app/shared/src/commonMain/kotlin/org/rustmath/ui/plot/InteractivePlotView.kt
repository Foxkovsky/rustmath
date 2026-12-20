package org.rustmath.ui.plot

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.gestures.detectTapGestures
import androidx.compose.foundation.gestures.detectTransformGestures
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.Icon
import androidx.compose.material3.IconToggleButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.drawscope.clipRect
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.text.style.TextDirection
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.dp
import org.rustmath.model.PlotDataDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics

/**
 * Interactive 2D mathematical plot card supporting pinch-zoom, drag-pan,
 * double-tap reset, and explicit `-` / `+` / `Reset` controls.
 */
@OptIn(ExperimentalLayoutApi::class)
@Composable
fun InteractivePlotCard(
    plot: PlotDataDto,
    strings: UiStrings,
    modifier: Modifier = Modifier,
    activeStep: Int? = null,
    stepCount: Int = 0,
    onOpenStep: ((Int) -> Unit)? = null,
    onCollapse: (() -> Unit)? = null,
) {
    val scheme = MaterialTheme.colorScheme
    val palette = remember(scheme) { PlotPalette.fromColorScheme(scheme) }
    val textMeasurer = rememberTextMeasurer()
    var viewport by remember(plot) { mutableStateOf(PlotViewport.fromPlot(plot)) }
    val paramSlider = plot.paramSlider
    val initialSnapshot = paramSlider?.let {
        if (it.snapshots.isEmpty()) 0 else it.defaultIndex.coerceIn(0, it.snapshots.lastIndex)
    } ?: 0
    var snapshotIndex by remember(plot) { mutableIntStateOf(initialSnapshot) }
    val activeSnapshot = paramSlider?.snapshots?.getOrNull(snapshotIndex)
    val activeSegments = activeSnapshot?.segments ?: plot.segments
    val activeShaded = activeSnapshot?.shaded ?: plot.shaded
    val activeMarkers = activeSnapshot?.markers ?: plot.markers
    var canvasSize by remember { mutableStateOf(IntSize.Zero) }
    val openStep by rememberUpdatedState(onOpenStep)
    val currentMarkers by rememberUpdatedState(activeMarkers)
    val haptics = rememberFluidHaptics()

    fun resetPlotState() {
        viewport = PlotViewport.fromPlot(plot)
        snapshotIndex = initialSnapshot
    }

    fun zoomAroundCenter(factor: Float) {
        val w = canvasSize.width.toFloat().coerceAtLeast(1f)
        val h = canvasSize.height.toFloat().coerceAtLeast(1f)
        viewport = viewport.zoom(factor, w / 2f, h / 2f, w, h)
    }

    Surface(
        shape = RoundedCornerShape(14.dp),
        color = scheme.surfaceContainerLow,
        modifier = modifier.fillMaxWidth(),
    ) {
        Column(
            verticalArrangement = Arrangement.spacedBy(10.dp),
            modifier = Modifier.fillMaxWidth().padding(14.dp),
        ) {
            FlowRow(
                modifier = Modifier.fillMaxWidth(),
                horizontalArrangement = Arrangement.SpaceBetween,
                itemVerticalAlignment = Alignment.CenterVertically,
            ) {
                Text(
                    text = plot.title,
                    style = MaterialTheme.typography.titleSmall.copy(textDirection = TextDirection.ContentOrLtr),
                    fontWeight = FontWeight.SemiBold,
                    color = scheme.onSurface,
                    modifier = Modifier.padding(end = 8.dp),
                )
                Row(horizontalArrangement = Arrangement.spacedBy(6.dp), verticalAlignment = Alignment.CenterVertically) {
                    PlotControlChip(
                        label = "\u2212",
                        description = strings.plotZoomOut,
                        onClick = { zoomAroundCenter(1.25f) },
                    )
                    PlotControlChip(
                        label = "+",
                        description = strings.plotZoomIn,
                        onClick = { zoomAroundCenter(0.8f) },
                    )
                    PlotControlChip(
                        label = strings.plotReset,
                        description = strings.plotReset,
                        onClick = ::resetPlotState,
                    )
                    if (onCollapse != null) {
                        IconToggleButton(
                            checked = true,
                            onCheckedChange = {
                                haptics.tick()
                                onCollapse()
                            },
                            modifier = Modifier.pressBounce(),
                        ) {
                            Icon(RustMathIcons.Close, contentDescription = strings.jumpToGraph)
                        }
                    }
                }
            }

            Canvas(
                modifier = Modifier
                    .fillMaxWidth()
                    .height(248.dp)
                    .clip(RoundedCornerShape(10.dp))
                    .background(scheme.surface)
                    .border(1.dp, scheme.outlineVariant.copy(alpha = 0.6f), RoundedCornerShape(10.dp))
                    .onSizeChanged { canvasSize = it }
                    .pointerInput(plot) {
                        detectTransformGestures { centroid, pan, zoom, _ ->
                            val w = size.width.toFloat().coerceAtLeast(1f)
                            val h = size.height.toFloat().coerceAtLeast(1f)
                            var next = viewport
                            if (pan.x != 0f || pan.y != 0f) {
                                next = next.pan(pan.x, pan.y, w, h)
                            }
                            if (zoom != 1f && zoom > 0.01f) {
                                next = next.zoom(1f / zoom, centroid.x, centroid.y, w, h)
                            }
                            viewport = next
                        }
                    }
                    .pointerInput(plot) {
                        detectTapGestures(
                            onDoubleTap = {
                                haptics.tick()
                                resetPlotState()
                            },
                            onTap = { tap ->
                                val hit = viewport.markerAt(currentMarkers, tap, size, 24.dp.toPx())
                                hit?.stepIndex?.let {
                                    haptics.tick()
                                    openStep?.invoke(it)
                                }
                            },
                        )
                    },
            ) {
                clipRect {
                    drawPlotGridAndAxes(plot, viewport, palette, textMeasurer)
                    drawPlotIntervals(plot.intervals, viewport, palette)
                    drawShadedRegions(activeShaded, viewport, palette)
                    drawPlotCircles(plot.circles, viewport, palette)
                    drawPlotSegments(activeSegments, viewport, palette)
                    drawArgandVectors(plot.vectors, viewport, palette, textMeasurer)
                    drawPlotMarkers(activeMarkers, viewport, palette, textMeasurer, activeStep)
                }
            }
            if (paramSlider != null && paramSlider.snapshots.size >= 2) {
                PlotParamSliderControls(
                    slider = paramSlider,
                    selectedIndex = snapshotIndex,
                    onSelectIndex = { snapshotIndex = it },
                )
            }
            if (onOpenStep != null && activeMarkers.any { it.stepIndex != null }) {
                FlowRow(horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                    activeMarkers.forEach { marker ->
                        val index = marker.stepIndex ?: return@forEach
                        TextButton(
                            onClick = {
                                haptics.tick()
                                onOpenStep(index)
                            },
                        ) {
                            Column(horizontalAlignment = Alignment.CenterHorizontally) {
                                MathLayout {
                                    Text(marker.label, fontWeight = if (index == activeStep) FontWeight.Bold else FontWeight.Normal)
                                }
                                Text(strings.stepOf(index + 1, stepCount), style = MaterialTheme.typography.labelSmall)
                            }
                        }
                    }
                }
            }
        }
    }
}

@Composable
private fun PlotControlChip(
    label: String,
    description: String,
    onClick: () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val haptics = rememberFluidHaptics()
    Surface(
        shape = RoundedCornerShape(8.dp),
        color = scheme.surfaceContainerHigh,
        modifier = Modifier
            .clip(RoundedCornerShape(8.dp))
            .pressBounce()
            .semantics { contentDescription = description }
            .clickable {
                haptics.tick()
                onClick()
            },
    ) {
        Text(
            text = label,
            style = MaterialTheme.typography.labelMedium,
            color = scheme.onSurface,
            modifier = Modifier.padding(horizontal = 9.dp, vertical = 4.dp),
        )
    }
}
