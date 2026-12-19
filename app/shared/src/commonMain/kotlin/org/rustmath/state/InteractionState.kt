package org.rustmath.state

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.model.EditorState
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto

internal sealed interface Panel {
    data object Examples : Panel
    data object History : Panel
    data object Settings : Panel
    data object Methods : Panel
    data class Why(val step: StepCardDto) : Panel
}

internal sealed interface Interaction {
    data class Edit(val command: EditorCommand) : Interaction
    data class Schedule(val key: SolveRequestKey?) : Interaction
    data class Result(val key: SolveRequestKey, val parsed: ParseResponse, val solved: SolveResponse?) : Interaction
    data object OpenSteps : Interaction
    data object CloseSteps : Interaction
    data class SelectMethod(val index: Int) : Interaction
    data class Show(val panel: Panel) : Interaction
    data class Dismiss(val panel: Panel) : Interaction
}

/** Pure transitions. Timers, storage, rendering and native calls stay with the controller. */
internal data class InteractionState(
    val editor: EditorState = EditorState.EMPTY,
    val screen: ActiveScreen = ActiveScreen.INPUT,
    val panel: Panel? = null,
    val method: Int = 0,
    val expected: SolveRequestKey? = null,
    val displayed: SolveRequestKey? = null,
    val parsed: ParseResponse? = null,
    val solved: SolveResponse? = null,
    val opening: Boolean = false,
) {
    val stale get() = solved != null && displayed != expected

    fun reduce(event: Interaction): InteractionState = when (event) {
        is Interaction.Edit -> {
            val next = MathEditorEngine.reduce(editor, event.command)
            when {
                next.root == editor.root && event.command !is EditorCommand.LoadAst -> copy(editor = next)
                next.isEmpty -> InteractionState(editor = next)
                else -> InteractionState(editor = next, displayed = displayed, parsed = parsed, solved = solved)
            }
        }
        is Interaction.Schedule -> copy(
            expected = event.key, method = 0, opening = false,
            panel = panel.takeIf { screen == ActiveScreen.INPUT },
        )
        is Interaction.Result -> accept(event)
        Interaction.OpenSteps -> when {
            expected == null -> this
            !stale && solved?.ok == true && !solved.isPreview ->
                copy(screen = ActiveScreen.STEPS, method = 0, opening = false, panel = null)
            else -> copy(opening = true, panel = null)
        }
        Interaction.CloseSteps -> copy(screen = ActiveScreen.INPUT, method = 0, opening = false, panel = null)
        is Interaction.SelectMethod -> if (screen == ActiveScreen.STEPS && !stale &&
            solved != null && event.index in 0..solved.alternatives.size
        ) copy(method = event.index, panel = null) else this
        is Interaction.Show -> {
            val stepsPanel = event.panel is Panel.Why || event.panel == Panel.Methods
            if (opening || stepsPanel != (screen == ActiveScreen.STEPS) || (stepsPanel && stale)) this
            else copy(panel = event.panel)
        }
        is Interaction.Dismiss -> if (panel == event.panel) copy(panel = null) else this
    }

    private fun accept(result: Interaction.Result): InteractionState {
        if (result.key != expected) return this
        val response = result.solved
        if (!stale && solved?.isPreview == false && response?.isPreview == true) return this
        val next = copy(displayed = result.key, parsed = result.parsed, solved = response)
        return when {
            response?.ok != true || response.isPreview && screen == ActiveScreen.STEPS ->
                if (screen == ActiveScreen.STEPS) next.reduce(Interaction.CloseSteps) else next.copy(opening = false)
            opening && !response.isPreview -> next.reduce(Interaction.OpenSteps)
            solved != response && screen == ActiveScreen.STEPS -> next.copy(method = 0, panel = null)
            else -> next
        }
    }
}
