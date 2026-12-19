package org.rustmath.ui.screens

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.material3.TopAppBarDefaults
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.alpha
import androidx.compose.ui.input.nestedscroll.nestedScroll
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.launch
import org.rustmath.export.SolutionExporter
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.MathScroll
import org.rustmath.ui.math.DisplayFormulaView
import org.rustmath.ui.math.TextSpansView
import org.rustmath.state.StepDetailLevel
import org.rustmath.state.Panel
import org.rustmath.ui.PlatformBackHandler
import org.rustmath.ui.glass.LocalGlassTier
import org.rustmath.ui.glass.conditionalEdgeFade
import org.rustmath.ui.glass.modalBackdropLayer
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.motion.ProvideBackgroundObscured
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.SheetTransitionTracker
import org.rustmath.ui.motion.rememberTrackedSheetState
import org.rustmath.ui.plot.InteractivePlotCard
import org.rustmath.ui.screens.steps.ActiveSpineTarget
import org.rustmath.ui.screens.steps.ExportMenuButton
import org.rustmath.ui.screens.steps.MAX_DRILLDOWN_DEPTH
import org.rustmath.ui.screens.steps.MethodPickerSheet
import org.rustmath.ui.screens.steps.MethodStripRow
import org.rustmath.ui.screens.steps.SlideOverOverlayHost
import org.rustmath.ui.screens.steps.SolutionFooterRow
import org.rustmath.ui.screens.steps.SpineWalkState
import org.rustmath.ui.screens.steps.StepDrilldownOverlay
import org.rustmath.ui.screens.steps.StepDrilldownTarget
import org.rustmath.ui.screens.steps.StepGuideControls
import org.rustmath.ui.screens.steps.StepSpineMapper
import org.rustmath.ui.screens.steps.VerticalStepRow
import org.rustmath.ui.screens.steps.buildMethodOptions
import org.rustmath.ui.screens.steps.ensureItemComfortablyVisible
import org.rustmath.ui.screens.steps.plotForMethod

@OptIn(ExperimentalMaterial3Api::class)
@Composable
internal fun StepsScreen(
    response: SolveResponse,
    selectedMethodIndex: Int,
    strings: UiStrings,
    onSelectMethod: (Int) -> Unit,
    onCopySolution: (String) -> Unit,
    onBack: () -> Unit,
    modifier: Modifier = Modifier,
    expandAllSubstepsByDefault: Boolean = false,
    stepDetailLevel: StepDetailLevel = if (expandAllSubstepsByDefault) StepDetailLevel.DETAILED else StepDetailLevel.STANDARD,
    onStepDetailLevelChange: ((StepDetailLevel) -> Unit)? = null,
    onOpenInEditor: ((String) -> Unit)? = null,
    panel: Panel? = null,
    onShowPanel: (Panel) -> Unit = {},
    onDismissPanel: (Panel) -> Unit = {},
) {
    @Suppress("UNUSED_EXPRESSION")
    onStepDetailLevelChange

    val methods = remember(response) { buildMethodOptions(response) }
    val safeIdx = selectedMethodIndex.coerceIn(0, methods.lastIndex.coerceAtLeast(0))
    val method = methods[safeIdx]
    val plot = remember(response, safeIdx) { response.plotForMethod(safeIdx) }
    var plotExpanded by remember(response, safeIdx) { mutableStateOf(true) }
    val rows = remember(method, response.theoryCards) {
        StepSpineMapper.buildRows(method.steps, response.theoryCards)
    }
    val expandAll = expandAllSubstepsByDefault || stepDetailLevel == StepDetailLevel.DETAILED

    var walkState by remember(safeIdx, rows, expandAll) {
        mutableStateOf(SpineWalkState.initial(rows, expandAll))
    }
    var expandAllSlides by remember(safeIdx) { mutableStateOf<Map<Int, Int>>(emptyMap()) }
    var scrollRequest by remember(safeIdx, rows) { mutableIntStateOf(0) }
    var drilldownStack by remember(safeIdx) { mutableStateOf<List<StepDrilldownTarget>>(emptyList()) }
    val showPicker = panel == Panel.Methods
    var exportMenuOpen by remember { mutableStateOf(false) }
    val whyStep = (panel as? Panel.Why)?.step
    val openWhy: (StepCardDto) -> Unit = {
        if (hasSubstantiveWhy(it, response.theoryCards)) onShowPanel(Panel.Why(it))
    }
    val sheetTracker = remember { SheetTransitionTracker() }
    val retainedDrilldown = remember { arrayOfNulls<StepDrilldownTarget>(1) }

    val listState = rememberLazyListState()
    val scope = rememberCoroutineScope()
    val scrollBehavior = TopAppBarDefaults.pinnedScrollBehavior()
    val density = LocalDensity.current
    val bottomReservePx = with(density) { 112.dp.roundToPx() }
    val topMarginPx = with(density) { 8.dp.roundToPx() }

    val hasMethodStrip = methods.size > 1 || method.label.isNotBlank()
    val problem = response.problemDisplay?.takeIf { response.verify.passed }
    val headerOffset = (if (hasMethodStrip) 1 else 0) + (if (problem != null) 1 else 0)
    val extraBeforeFooter = (if (method.structuredSections.isNotEmpty()) 1 else 0) +
        (if (method.branches.isNotEmpty()) 1 else 0)
    val solutionItemIndex = headerOffset + rows.size + extraBeforeFooter
    val plotItemIndex = solutionItemIndex + 1
    val activeStep = (walkState.target as? ActiveSpineTarget.Step)?.index
    val motion = LocalMotionScale.current > 0f

    fun showPlot(index: Int?) {
        scrollRequest = 0
        if (index != null) walkState = walkState.openStep(index, rows)
        plotExpanded = true
        scope.launch {
            if (motion) listState.animateScrollToItem(plotItemIndex) else listState.scrollToItem(plotItemIndex)
        }
    }

    fun navigateWalk(next: SpineWalkState) {
        scrollRequest++
        walkState = next
    }

    LaunchedEffect(walkState.target, scrollRequest) {
        if (scrollRequest == 0) return@LaunchedEffect
        val targetIndex = when (val target = walkState.target) {
            is ActiveSpineTarget.Step -> headerOffset + target.index
            ActiveSpineTarget.Solution -> solutionItemIndex
            ActiveSpineTarget.None -> null
        }
        if (targetIndex != null && !motion) {
            listState.scrollToItem(targetIndex, -topMarginPx)
        } else if (targetIndex != null) {
            listState.ensureItemComfortablyVisible(
                targetIndex = targetIndex,
                bottomReservePx = bottomReservePx,
                topMarginPx = topMarginPx,
            )
        }
    }

    // System Back unwinds drill-down overlay -> active spotlighted step -> caller back navigation.
    PlatformBackHandler(enabled = true) {
        when {
            drilldownStack.isNotEmpty() -> drilldownStack = drilldownStack.dropLast(1)
            !expandAll && walkState.hasSpotlight() -> walkState = walkState.collapse()
            else -> onBack()
        }
    }

    val modalSheetOpen = showPicker || (whyStep?.let { hasSubstantiveWhy(it, response.theoryCards) } == true)
    val glassTier = LocalGlassTier.current
    ProvideBackgroundObscured(obscured = modalSheetOpen) {
        SlideOverOverlayHost(
            overlayVisible = drilldownStack.isNotEmpty(),
            modifier = modifier.modalBackdropLayer(
                inTransition = { sheetTracker.inTransition() },
                blurActive = modalSheetOpen,
                tier = glassTier,
            ),
            background = {
            Scaffold(
                modifier = Modifier.fillMaxSize().nestedScroll(scrollBehavior.nestedScrollConnection),
                containerColor = MaterialTheme.colorScheme.background,
                topBar = {
                    TopAppBar(
                        scrollBehavior = scrollBehavior,
                        colors = TopAppBarDefaults.topAppBarColors(
                            containerColor = MaterialTheme.colorScheme.background,
                            scrolledContainerColor = MaterialTheme.colorScheme.surfaceContainer,
                        ),
                        navigationIcon = {
                            IconButton(onClick = onBack, modifier = Modifier.size(48.dp)) {
                                Icon(RustMathIcons.ArrowBack, contentDescription = strings.previousStep)
                            }
                        },
                        title = { Text(strings.stepsTitle, maxLines = 1, overflow = TextOverflow.Ellipsis) },
                        actions = {
                            if (plot != null) {
                                IconButton(
                                    onClick = { showPlot(activeStep) },
                                    modifier = Modifier.size(48.dp),
                                ) {
                                    Icon(RustMathIcons.Graph, contentDescription = strings.jumpToGraph)
                                }
                            }
                            if (onOpenInEditor != null && (problem != null || response.editorProtocol.isNotBlank())) {
                                TextButton(onClick = {
                                    if (response.editorProtocol.isEmpty()) onBack() else onOpenInEditor(response.editorProtocol)
                                }) {
                                    Text(strings.openInEditor, style = MaterialTheme.typography.labelLarge)
                                }
                            }
                            ExportMenuButton(
                                expanded = exportMenuOpen,
                                strings = strings,
                                onExpand = { exportMenuOpen = true },
                                onDismiss = { exportMenuOpen = false },
                                onUnicode = {
                                    onCopySolution(SolutionExporter.exportUnicode(response, safeIdx, strings))
                                    exportMenuOpen = false
                                },
                                onMarkdown = {
                                    onCopySolution(SolutionExporter.exportMarkdown(response, safeIdx, strings))
                                    exportMenuOpen = false
                                },
                                onLatex = {
                                    onCopySolution(SolutionExporter.exportLatex(response, safeIdx, strings))
                                    exportMenuOpen = false
                                },
                            )
                        },
                    )
                },
            ) { padding ->
                Box(modifier = Modifier.fillMaxSize().padding(padding)) {
                    val listBg = MaterialTheme.colorScheme.background
                    LazyColumn(
                        state = listState,
                        contentPadding = PaddingValues(top = 4.dp, bottom = 104.dp),
                        modifier = Modifier
                            .fillMaxSize()
                            .conditionalEdgeFade(
                                canScrollStart = { listState.canScrollBackward },
                                canScrollEnd = { listState.canScrollForward },
                                fadeColor = listBg,
                                fadeLength = 16.dp,
                                vertical = true,
                            ),
                    ) {
                        if (problem != null) {
                            item(key = "problem") {
                                Column(Modifier.padding(horizontal = 16.dp, vertical = 8.dp)) {
                                    MathScroll {
                                        DisplayFormulaView(problem, 22.sp, MaterialTheme.colorScheme.onSurface)
                                    }
                                    val spans = method.domainSpans.ifEmpty { response.domainSpans }
                                    val domain = method.domain.ifBlank { response.domain }
                                    if (spans.isNotEmpty()) {
                                        TextSpansView(
                                            spans = listOf(TextSpanDto.Text("${strings.domainLabel}: ")) + spans,
                                            textStyle = MaterialTheme.typography.bodySmall,
                                            mathFontSize = 14.sp,
                                            textColor = MaterialTheme.colorScheme.onSurfaceVariant,
                                            showDiffHighlights = false,
                                        )
                                    } else if (domain.isNotBlank()) {
                                        Text("${strings.domainLabel}: $domain", style = MaterialTheme.typography.bodySmall)
                                    }
                                }
                            }
                        }
                        if (hasMethodStrip) {
                            item(key = "method_strip", contentType = "method_strip") {
                                val firstRowElevated = rows.isNotEmpty() && (expandAll || walkState.isStepExpanded(0))
                                MethodStripRow(
                                    methodLabel = method.label,
                                    methodCount = methods.size,
                                    selectedIndex = safeIdx,
                                    strings = strings,
                                    showBottomDivider = !firstRowElevated,
                                    onOpenPicker = { onShowPanel(Panel.Methods) },
                                )
                            }
                        }

                        items(rows, key = { "${method.methodId}_step_${it.index}" }, contentType = { "step_row" }) { row ->
                            val expanded = expandAll || walkState.isStepExpanded(row.index)
                            val slideIndex = if (expandAll) {
                                (expandAllSlides[row.index] ?: 0).coerceIn(0, row.slides.lastIndex.coerceAtLeast(0))
                            } else {
                                walkState.activeSubstepFor(row.index, row.slides.size)
                            }
                            VerticalStepRow(
                                row = row,
                                isExpanded = expanded,
                                isDimmed = !expandAll && walkState.hasSpotlight() && !expanded,
                                activeSlideIndex = slideIndex,
                                hasNextMainStep = row.index < rows.lastIndex,
                                showCloseButton = !expandAll,
                                strings = strings,
                                onExpand = { navigateWalk(walkState.openStep(row.index, rows)) },
                                onCollapse = { walkState = walkState.collapse() },
                                onSelectSlide = { sub ->
                                    if (expandAll) {
                                        expandAllSlides = expandAllSlides + (row.index to sub)
                                    } else {
                                        navigateWalk(walkState.selectSubstep(row.index, sub, rows))
                                    }
                                },
                                onAdvancePastLastSlide = {
                                    if (!expandAll) navigateWalk(walkState.advance(rows))
                                },
                                onOpenWhy = openWhy,
                                onOpenDrilldown = { target -> drilldownStack = listOf(target) },
                                onShowPlot = if (plot?.markers?.any { it.stepIndex == row.index } == true) {
                                    { showPlot(row.index) }
                                } else null,
                            )
                        }

                        if (method.structuredSections.isNotEmpty()) {
                            item(key = "structured_sections", contentType = "structured_sections") {
                                val sectionAlpha = if (!expandAll && walkState.hasSpotlight()) 0.38f else 1f
                                Box(modifier = Modifier.alpha(sectionAlpha).padding(horizontal = 12.dp, vertical = 8.dp)) {
                                    StructuredSectionsView(method.structuredSections, expandAll)
                                }
                            }
                        }

                        if (method.branches.isNotEmpty()) {
                            item(key = "conditional_branches", contentType = "conditional_branches") {
                                val branchAlpha = if (!expandAll && walkState.hasSpotlight()) 0.38f else 1f
                                Box(modifier = Modifier.alpha(branchAlpha).padding(horizontal = 12.dp, vertical = 8.dp)) {
                                    ConditionalBranchesView(
                                        branches = method.branches,
                                        strings = strings,
                                        expandAllByDefault = expandAll,
                                        theoryCards = response.theoryCards,
                                    ) { openWhy(it) }
                                }
                            }
                        }

                        item(key = "solution_footer", contentType = "solution_footer") {
                            val focused = !expandAll && walkState.isSolutionFocused()
                            SolutionFooterRow(
                                answer = method.answer,
                                answerSpans = method.answerSpans,
                                alternativeForms = method.alternativeForms,
                                alternativeFormSpans = method.alternativeFormSpans,
                                domain = method.domain.ifBlank { response.domain },
                                domainSpans = method.domainSpans.ifEmpty { response.domainSpans },
                                verified = method.verified,
                                confidence = method.confidence.ifBlank { response.verify.overallConfidence },
                                confidenceLabel = method.confidenceLabel,
                                verifiedStepCount = method.steps.size.coerceAtLeast(
                                    if (method.methodId == response.methodId) response.verify.stepCount else 0,
                                ),
                                isSpotlighted = focused,
                                isDimmed = !expandAll && walkState.hasSpotlight() && !focused,
                                strings = strings,
                                onClick = { if (!expandAll) navigateWalk(SpineWalkState(ActiveSpineTarget.Solution, 0)) },
                                onDismissSpotlight = { walkState = walkState.collapse() },
                            )
                        }

                        if (plot != null) {
                            item(key = "interactive_plot_${safeIdx}_${response.problem}", contentType = "interactive_plot") {
                                Box(modifier = Modifier.padding(horizontal = 12.dp, vertical = 4.dp)) {
                                    if (plotExpanded) {
                                        InteractivePlotCard(
                                            plot = plot,
                                            strings = strings,
                                            activeStep = activeStep,
                                            stepCount = rows.size,
                                            onOpenStep = { index -> navigateWalk(walkState.openStep(index, rows)) },
                                            onCollapse = { plotExpanded = false },
                                        )
                                    } else {
                                        TextButton(onClick = { showPlot(activeStep) }) {
                                            Icon(RustMathIcons.Graph, contentDescription = null)
                                            Text(strings.jumpToGraph, modifier = Modifier.padding(horizontal = 8.dp))
                                        }
                                    }
                                }
                            }
                        }
                    }

                    StepGuideControls(
                        mode = walkState.guideMode(rows, expandAll),
                        strings = strings,
                        onPrevious = { navigateWalk(walkState.retreat(rows)) },
                        onNext = { navigateWalk(walkState.advance(rows)) },
                        modifier = Modifier.align(Alignment.BottomCenter),
                    )
                }
            }
        },
        overlay = {
            // Keep the last target mounted while the overlay slides out after the stack empties.
            drilldownStack.lastOrNull()?.let { retainedDrilldown[0] = it }
            retainedDrilldown[0]?.let { activeTarget ->
                StepDrilldownOverlay(
                    target = activeTarget,
                    depth = drilldownStack.size.coerceAtLeast(1),
                    strings = strings,
                    onPop = { drilldownStack = drilldownStack.dropLast(1) },
                    onCloseAll = { drilldownStack = emptyList() },
                    onOpenWhy = openWhy,
                    onPushDrilldown = { next ->
                        if (drilldownStack.size < MAX_DRILLDOWN_DEPTH) drilldownStack = drilldownStack + next
                    },
                    branches = method.branches,
                    theoryCards = response.theoryCards,
                )
            }
        },
        )
    }

    if (showPicker) {
        MethodPickerSheet(
            methods = methods,
            selectedIndex = safeIdx,
            strings = strings,
            onSelect = { idx ->
                onSelectMethod(idx)
                onDismissPanel(Panel.Methods)
            },
            onDismiss = { onDismissPanel(Panel.Methods) },
            sheetState = rememberTrackedSheetState(sheetTracker),
        )
    }
    whyStep?.takeIf { hasSubstantiveWhy(it, response.theoryCards) }?.let {
        WhySheet(
            step = it,
            theoryCards = response.theoryCards,
            strings = strings,
            onDismiss = { onDismissPanel(Panel.Why(it)) },
            sheetState = rememberTrackedSheetState(sheetTracker, skipPartiallyExpanded = true),
        )
    }
}
