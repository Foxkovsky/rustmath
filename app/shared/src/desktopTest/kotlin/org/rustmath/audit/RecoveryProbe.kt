package org.rustmath.audit

import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.test.TestScope
import kotlinx.coroutines.test.StandardTestDispatcher
import kotlinx.coroutines.test.advanceUntilIdle
import kotlinx.coroutines.test.runTest
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.ActionHintDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveModePatchDto
import org.rustmath.model.SolveResponse
import org.rustmath.state.ActiveScreen
import org.rustmath.state.RustMathController
import org.rustmath.state.StateStorage
import org.rustmath.ui.i18n.uiStringsFor

/** Drive the real controller without reading or overwriting desktop history. */
@OptIn(ExperimentalCoroutinesApi::class)
internal fun checkRecovery(case: BankCase, locale: LocaleDto): SolveResponse {
    lateinit var initial: SolveResponse
    runTest { initial = recover(case, locale) }
    return initial
}

@OptIn(ExperimentalCoroutinesApi::class)
private fun TestScope.recover(case: BankCase, locale: LocaleDto): SolveResponse {
    val storage = object : StateStorage {
        override fun readText(key: String): String? = null
        override fun writeText(key: String, value: String) = Unit
    }
    val app = RustMathController(this, computeDispatcher = StandardTestDispatcher(testScheduler), storage = storage)
    app.updateLocale(locale)
    app.dispatch(EditorCommand.PasteText(case.latex))
    if (case.action == "analyze") {
        app.applyActionHint(ActionHintDto(patch = SolveModePatchDto(analysisMode = "function")))
    }
    app.openSteps()
    advanceUntilIdle()
    check(app.activeScreen == ActiveScreen.INPUT && !app.isOpeningSteps && app.liveSolve?.ok != true) {
        "${case.id} $locale: invalid input opened steps or retained an answer"
    }
    val initial = app.liveSolve ?: editorFeedback(app)
    val expected = when (case.id) {
        "err_11_analyze_eq" -> {
            app.applyActionHint(ActionHintDto(patch = SolveModePatchDto(clearAnalysisMode = true)))
            "2"
        }
        "err_05_ambiguous_linear" -> {
            app.selectTargetVariable("x")
            null
        }
        "err_06_ambiguous_physics" -> {
            // Choosing v cannot establish the sign of 2gh; supply concrete positive data.
            app.selectTargetVariable("v")
            app.openSteps()
            advanceUntilIdle()
            check(app.activeScreen == ActiveScreen.INPUT &&
                app.liveSolve?.error?.code == ErrorCodeDto.NEEDS_ASSUMPTION)
            app.dispatch(EditorCommand.SelectAll)
            app.dispatch(EditorCommand.PasteText("""v = \sqrt{2*9*2}"""))
            "6"
        }
        else -> {
            app.dispatch(EditorCommand.ClearAll)
            app.dispatch(EditorCommand.PasteText("2+3"))
            "5"
        }
    }
    app.openSteps()
    advanceUntilIdle()
    check(app.activeScreen == ActiveScreen.STEPS && !app.isLiveSolveStale && app.liveSolve?.verify?.passed == true) {
        "${case.id} $locale: recovery failed: ${app.liveSolve?.error}"
    }
    if (expected != null) check(app.liveSolve?.answer == expected) {
        "${case.id} $locale: expected $expected, got ${app.liveSolve?.answer}"
    }
    return initial
}

private fun editorFeedback(app: RustMathController): SolveResponse {
    val strings = uiStringsFor(app.locale)
    val error = when (val input = app.validation) {
        InputValidation.Empty -> app.enterErrorStatus?.let {
            SolveErrorDto(message = it, detail = "editor_paste_rejected")
        } ?: SolveErrorDto(message = strings.problemPlaceholder, detail = "editor_empty")
        is InputValidation.Incomplete -> SolveErrorDto(
            message = if (input.firstEmptySlot != null) strings.fillSlotShortHint else strings.finishExpressionHint,
            detail = "editor_incomplete: ${input.reason}",
        )
        is InputValidation.Ready -> error("Ready input did not receive a solver response")
    }
    return SolveResponse(error = error)
}
