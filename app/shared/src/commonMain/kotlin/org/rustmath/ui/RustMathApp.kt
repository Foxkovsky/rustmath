package org.rustmath.ui

import androidx.compose.animation.AnimatedContent
import androidx.compose.animation.SizeTransform
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.slideInHorizontally
import androidx.compose.animation.slideOutHorizontally
import androidx.compose.animation.togetherWith
import androidx.compose.foundation.focusable
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.input.key.onPreviewKeyEvent
import androidx.compose.ui.platform.LocalClipboardManager
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.unit.IntOffset
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.state.ActiveScreen
import org.rustmath.state.Panel
import org.rustmath.state.RustMathController
import org.rustmath.ui.glass.LocalGlassTier
import org.rustmath.ui.glass.modalBackdropLayer
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.math.LocalFormulaLocale
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.motion.SheetTransitionTracker
import org.rustmath.ui.motion.recedeWhileTransitioning
import org.rustmath.ui.motion.rememberTrackedSheetState
import org.rustmath.ui.screens.ExamplesSheet
import org.rustmath.ui.screens.HistorySheet
import org.rustmath.ui.screens.InputScreen
import org.rustmath.ui.screens.SettingsSheet
import org.rustmath.ui.screens.StepsScreen
import org.rustmath.ui.theme.RustMathTheme

@OptIn(ExperimentalMaterial3Api::class)
@Suppress("DEPRECATION")
@Composable
fun RustMathApp(
    modifier: Modifier = Modifier,
) {
    val scope = rememberCoroutineScope()
    val controller = remember { RustMathController(scope) }
    val strings = uiStringsFor(controller.locale)
    val clipboard = LocalClipboardManager.current
    val focusRequester = remember { FocusRequester() }

    val panel = controller.panel
    val sheetTracker = remember { SheetTransitionTracker() }

    LaunchedEffect(controller.activeScreen, panel) {
        if (controller.activeScreen == ActiveScreen.INPUT && panel == null) {
            runCatching { focusRequester.requestFocus() }
        }
    }

    var lastStepsResponse by remember { mutableStateOf<org.rustmath.model.SolveResponse?>(null) }
    val currentSolve = controller.liveSolve
    if (currentSolve != null && currentSolve.ok && !currentSolve.isPreview) {
        lastStepsResponse = currentSolve
    }

    RustMathTheme(
        themeMode = controller.themeMode,
        useDynamicColor = controller.useDynamicColor,
    ) {
        val modalOpen = controller.activeScreen == ActiveScreen.INPUT && panel != null
        ProvideFluidMotion(obscured = modalOpen) {
            val glassTier = LocalGlassTier.current
            CompositionLocalProvider(LocalFormulaLocale provides controller.locale) {
                Box(
                    modifier = modifier
                        .fillMaxSize()
                        .focusRequester(focusRequester)
                        .focusable()
                        .onPreviewKeyEvent { event ->
                            handleHardwareKeyEvent(
                                event = event,
                                controller = controller,
                                readClipboard = { clipboard.getText()?.text },
                            )
                        },
                ) {
                    ScreenHost(
                        activeScreen = controller.activeScreen,
                        // Single stable layer fuses receding texture cache and quantized backdrop blur.
                        modifier = Modifier.modalBackdropLayer(
                            inTransition = { sheetTracker.inTransition() },
                            blurActive = modalOpen,
                            tier = glassTier,
                        ),
                    ) { screen ->
                        when (screen) {
                            ActiveScreen.INPUT -> InputScreen(
                                controller = controller,
                                strings = strings,
                                onOpenExamples = { controller.showPanel(Panel.Examples) },
                                onOpenHistory = { controller.showPanel(Panel.History) },
                                onOpenSettings = { controller.showPanel(Panel.Settings) },
                                onPasteFromSystemClipboard = {
                                    val text = clipboard.getText()?.text
                                    if (!text.isNullOrBlank()) {
                                        controller.dispatch(EditorCommand.PasteText(text))
                                    }
                                },
                            )

                            ActiveScreen.STEPS -> {
                                val live = controller.liveSolve
                                val response = when {
                                    live != null && live.ok && !live.isPreview -> live
                                    controller.activeScreen != ActiveScreen.STEPS -> lastStepsResponse
                                    else -> null
                                }
                                if (response != null) {
                                    StepsScreen(
                                        response = response,
                                        selectedMethodIndex = controller.selectedMethodIndex,
                                        strings = strings,
                                        onSelectMethod = { controller.selectedMethodIndex = it },
                                        onCopySolution = { text -> clipboard.setText(AnnotatedString(text)) },
                                        onBack = { controller.closeSteps() },
                                        expandAllSubstepsByDefault = controller.expandAllSubstepsByDefault,
                                        stepDetailLevel = controller.stepDetailLevel,
                                        onStepDetailLevelChange = { controller.updateStepDetailLevel(it) },
                                        onOpenInEditor = { proto -> controller.openInEditor(proto) },
                                        panel = panel,
                                        onShowPanel = controller::showPanel,
                                        onDismissPanel = controller::dismissPanel,
                                    )
                                }
                            }
                        }
                    }

                    if (panel == Panel.Examples) {
                        ExamplesSheet(
                            locale = controller.locale,
                            strings = strings,
                            onSelect = { controller.loadExample(it) },
                            onDismiss = { controller.dismissPanel(Panel.Examples) },
                            sheetState = rememberTrackedSheetState(sheetTracker),
                        )
                    }
                    if (panel == Panel.History) {
                        HistorySheet(
                            entries = controller.history,
                            strings = strings,
                            onSelect = { controller.loadHistoryEntry(it) },
                            onClear = { controller.clearHistory() },
                            onDismiss = { controller.dismissPanel(Panel.History) },
                            sheetState = rememberTrackedSheetState(sheetTracker),
                        )
                    }
                    if (panel == Panel.Settings) {
                        SettingsSheet(
                            controller = controller,
                            strings = strings,
                            onDismiss = { controller.dismissPanel(Panel.Settings) },
                            sheetState = rememberTrackedSheetState(sheetTracker),
                        )
                    }
                }
            }
        }
    }
}

/**
 * Screen push/pop with locked `NavSlide` + `NavFade` springs. Both screens are cached in
 * offscreen layers only while the transition runs, returning to normal compositing at rest.
 */
@Composable
private fun ScreenHost(
    activeScreen: ActiveScreen,
    modifier: Modifier = Modifier,
    content: @Composable (ActiveScreen) -> Unit,
) {
    val motionScale = LocalMotionScale.current
    AnimatedContent(
        targetState = activeScreen,
        modifier = modifier.fillMaxSize(),
        transitionSpec = {
            val forward = targetState.ordinal > initialState.ordinal
            val slide = FluidMotion.NavSlide.spec(motionScale, IntOffset.VisibilityThreshold)
            val fade = FluidMotion.NavFade.float(motionScale)
            val enterFrom = { w: Int -> if (forward) w / 4 else -w / 4 }
            val exitTo = { w: Int -> if (forward) -w / 4 else w / 4 }
            (slideInHorizontally(slide, enterFrom) + fadeIn(fade))
                .togetherWith(slideOutHorizontally(slide, exitTo) + fadeOut(fade))
                .using(SizeTransform(clip = false))
        },
        label = "screen_host",
    ) { screen ->
        val running = transition
        Box(
            modifier = Modifier
                .fillMaxSize()
                .recedeWhileTransitioning { running.currentState != running.targetState },
        ) {
            content(screen)
        }
    }
}
