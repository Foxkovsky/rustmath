package org.rustmath.ui.screens

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.core.VisibilityThreshold
import androidx.compose.animation.expandVertically
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.shrinkVertically
import androidx.compose.foundation.border
import androidx.compose.foundation.focusable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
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
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.focus.onFocusChanged
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.input.InputMode
import androidx.compose.ui.input.key.onPreviewKeyEvent
import androidx.compose.ui.platform.LocalClipboardManager
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalInputModeManager
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.unit.IntSize
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.InputValidation
import org.rustmath.state.ActiveScreen
import org.rustmath.state.RustMathController
import org.rustmath.ui.components.CloseIconButton
import org.rustmath.ui.handleHardwareKeyEvent
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.icons.RustMathIcons
import org.rustmath.ui.keyboard.MathKeyboard
import org.rustmath.ui.math.FormulaViewport
import org.rustmath.ui.motion.FluidMotion
import org.rustmath.ui.motion.LocalMotionScale
import org.rustmath.ui.motion.pressBounce
import org.rustmath.ui.motion.rememberFluidHaptics
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing

@Composable
fun InputScreen(
    controller: RustMathController,
    strings: UiStrings,
    onOpenExamples: () -> Unit,
    onOpenHistory: () -> Unit,
    onOpenSettings: () -> Unit,
    onPasteFromSystemClipboard: () -> Unit,
    modifier: Modifier = Modifier,
) {
    Scaffold(
        modifier = modifier.fillMaxSize(),
        containerColor = MaterialTheme.colorScheme.background,
        topBar = {
            InputTopBar(
                strings = strings,
                keyboardVisible = controller.keyboardVisible && !controller.keyboardCollapsedByHardware,
                showFallbackClear = !controller.keyboardVisible && !controller.editorState.isEmpty,
                onClearAll = { controller.dispatch(EditorCommand.ClearAll) },
                onToggleKeyboard = { controller.toggleOnScreenKeyboard() },
                onOpenExamples = onOpenExamples,
                onOpenHistory = onOpenHistory,
                onOpenSettings = onOpenSettings,
            )
        },
        bottomBar = { InputKeyboard(controller, strings) },
    ) { innerPadding ->
        InputContentBody(
            controller = controller,
            strings = strings,
            onOpenExamples = onOpenExamples,
            onPasteFromSystemClipboard = onPasteFromSystemClipboard,
            modifier = Modifier
                .fillMaxSize()
                .padding(innerPadding)
                .verticalScroll(rememberScrollState())
                .padding(horizontal = FluidSpacing.Screen),
        )
    }
}

@Composable
private fun InputKeyboard(controller: RustMathController, strings: UiStrings) {
    val motionScale = LocalMotionScale.current
    AnimatedVisibility(
        visible = controller.keyboardVisible,
        enter = expandVertically(FluidMotion.Sheet.spec(motionScale, IntSize.VisibilityThreshold)) +
            fadeIn(FluidMotion.NavFade.float(motionScale)),
        exit = shrinkVertically(FluidMotion.Sheet.spec(motionScale, IntSize.VisibilityThreshold)) +
            fadeOut(FluidMotion.NavFade.float(motionScale)),
    ) {
        MathKeyboard(
            activeTab = controller.activeTab,
            locale = controller.locale,
            validation = controller.validation,
            capabilities = controller.capabilities,
            isFormulaEmpty = controller.editorState.isEmpty,
            strings = strings,
            onSelectTab = { controller.activeTab = it },
            onCommand = { controller.dispatch(it) },
            onJumpEmptySlot = { controller.jumpToFirstEmptySlot() },
            onEnterAction = { controller.onEnterPressed() },
            gridCollapsed = controller.keyboardCollapsedByHardware,
            onExpandGrid = { controller.keyboardCollapsedByHardware = false },
            errorStatusText = controller.enterErrorStatus,
            enterShakeTick = controller.enterShakeTick,
        )
    }
}

@Composable
private fun InputContentBody(
    controller: RustMathController,
    strings: UiStrings,
    onOpenExamples: () -> Unit,
    onPasteFromSystemClipboard: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val editorState = controller.editorState
    val validation = controller.validation
    val liveSolve = controller.liveSolve
    val haptics = rememberFluidHaptics()

    Column(modifier = modifier) {
        InputFormulaRow(controller, strings) {
            InputStatusHeader(
                isEmpty = editorState.isEmpty,
                nodeKind = controller.liveParse?.nodeKind,
                strings = strings,
                onPasteFromSystemClipboard = onPasteFromSystemClipboard,
            )
        }
        Spacer(Modifier.height(FluidSpacing.Small))

        if (validation is InputValidation.Incomplete && !controller.keyboardVisible) {
            IncompleteHintBanner(validation.reason, strings) { haptics.tick(); controller.jumpToFirstEmptySlot() }
        }
        if (liveSolve != null || controller.isSolving) {
            LiveResultCard(
                response = liveSolve,
                selectedTargetVar = controller.selectedTargetVar,
                isStale = controller.isLiveSolveStale,
                strings = strings,
                onSelectTargetVar = { controller.selectTargetVariable(it) },
                onApplyActionHint = { controller.applyActionHint(it) },
                isSolving = controller.isSolving,
                onOpenExamples = onOpenExamples,
            )
        }
        if (liveSolve != null && liveSolve.ok) {
            Spacer(Modifier.height(FluidSpacing.Large))
            ShowStepsButton(
                label = strings.showSteps,
                enabled = !controller.isOpeningSteps &&
                    (!controller.isLiveSolveStale || validation is InputValidation.Ready),
                onClick = { haptics.confirm(); controller.openSteps() },
            )
        }
        Spacer(Modifier.height(FluidSpacing.Standard))
    }
}

@Composable
private fun InputStatusHeader(
    isEmpty: Boolean,
    nodeKind: String?,
    strings: UiStrings,
    onPasteFromSystemClipboard: () -> Unit,
) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        horizontalArrangement = Arrangement.SpaceBetween,
        modifier = Modifier.fillMaxWidth(),
    ) {
        Text(
            text = if (isEmpty) strings.problemPlaceholder else strings.nodeKindLabel(nodeKind),
            modifier = Modifier.weight(1f, fill = false),
            style = MaterialTheme.typography.bodyMedium,
            color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
        if (isEmpty) {
            TextButton(
                onClick = onPasteFromSystemClipboard,
                modifier = Modifier.heightIn(min = FluidSize.TouchTarget).pressBounce(),
            ) {
                Text(text = strings.paste, style = MaterialTheme.typography.labelLarge)
            }
        }
    }
}

@Composable
private fun InputFormulaRow(
    controller: RustMathController,
    strings: UiStrings,
    statusHeader: @Composable () -> Unit,
) {
    val editorState = controller.editorState
    val focus = remember { FocusRequester() }
    val clipboard = LocalClipboardManager.current
    var focused by remember { mutableStateOf(false) }
    val keyboardFocus = LocalInputModeManager.current.inputMode == InputMode.Keyboard
    val active = controller.activeScreen == ActiveScreen.INPUT && controller.panel == null
    LaunchedEffect(active) {
        if (active) focus.requestFocus()
    }
    FormulaViewport(
        root = editorState.root,
        statusHeader = statusHeader,
        showCaret = focused && active,
        cursor = editorState.cursor,
        selection = editorState.selection,
        highlightEmptySlots = controller.validation is InputValidation.Incomplete,
        locale = controller.locale,
        capabilities = controller.capabilities,
        strings = strings,
        editorContentDescription = strings.formulaEditorLabel,
        addRowLabel = strings.addRowLabel,
        addColumnLabel = strings.addColumnLabel,
        onTapSlot = { path, idx ->
            focus.requestFocus()
            controller.dispatch(EditorCommand.TapSlot(path, idx))
        },
        onDoubleTapSlot = { _, _ -> controller.dispatch(EditorCommand.ExpandSelection) },
        onLongPressNode = { _, _ -> controller.dispatch(EditorCommand.ExpandSelection) },
        onBalancedSelect = { a, f -> controller.dispatch(EditorCommand.SetBalancedSelection(a, f)) },
        onMoveRange = { from, to -> controller.dispatch(EditorCommand.MoveRange(from, to)) },
        onStructureAction = { cmd -> controller.dispatch(cmd) },
        modifier = Modifier.fillMaxWidth(),
        // Only the canvas contributes to the focusable editor. The floating tools stay siblings.
        editorModifier = Modifier
            .semantics(mergeDescendants = true) {}
            .focusRequester(focus)
            .onFocusChanged { focused = it.isFocused }
            .onPreviewKeyEvent { event ->
                focused && active && handleHardwareKeyEvent(event, controller) { clipboard.getText()?.text }
            }
            .focusable()
            .then(
                if (keyboardFocus && focused && active) {
                    Modifier.border(FluidSize.Hairline, MaterialTheme.colorScheme.primary, FluidShapes.Control)
                } else Modifier,
            ),
    )
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
private fun InputTopBar(
    strings: UiStrings,
    keyboardVisible: Boolean,
    showFallbackClear: Boolean,
    onClearAll: () -> Unit,
    onToggleKeyboard: () -> Unit,
    onOpenExamples: () -> Unit,
    onOpenHistory: () -> Unit,
    onOpenSettings: () -> Unit,
) {
    TopAppBar(
        colors = TopAppBarDefaults.topAppBarColors(containerColor = MaterialTheme.colorScheme.background),
        title = {
            InputTitle(strings.appName)
        },
        actions = {
            if (showFallbackClear) {
                CloseIconButton(strings.clearAllLabel, onClearAll)
            }
            IconButton(onClick = onOpenExamples) {
                Icon(RustMathIcons.Examples, contentDescription = strings.examplesTitle)
            }
            IconButton(
                onClick = onToggleKeyboard,
                modifier = Modifier.semantics { stateDescription = if (keyboardVisible) strings.expanded else strings.collapsed },
            ) {
                Icon(
                    RustMathIcons.KeyboardToggle,
                    contentDescription = strings.toggleKeyboardLabel,
                    tint = if (keyboardVisible) {
                        MaterialTheme.colorScheme.primary
                    } else {
                        MaterialTheme.colorScheme.onSurfaceVariant
                    },
                )
            }
            IconButton(onClick = onOpenHistory) {
                Icon(RustMathIcons.History, contentDescription = strings.historyTitle)
            }
            IconButton(onClick = onOpenSettings) {
                Icon(RustMathIcons.Settings, contentDescription = strings.settingsTitle)
            }
        },
    )
}

/** Keep all actions visible at phone widths, even when the system font is large. */
@Composable
private fun InputTitle(name: String) {
    val style = MaterialTheme.typography.titleLarge
    val measurer = rememberTextMeasurer()
    val width = remember(name, style, measurer) { measurer.measure(name, style).size.width }
    BoxWithConstraints {
        val showName = maxWidth >= with(LocalDensity.current) { width.toDp() } + FluidSize.Logo + FluidSpacing.Small
        Row(
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(FluidSpacing.Small),
            modifier = Modifier.semantics(mergeDescendants = true) { heading() },
        ) {
            Icon(
                imageVector = RustMathIcons.RustMathLogo,
                contentDescription = if (showName) null else name,
                tint = Color.Unspecified,
                modifier = Modifier.size(FluidSize.Logo),
            )
            if (showName) Text(name, style = style, color = MaterialTheme.colorScheme.onBackground, maxLines = 1)
        }
    }
}
