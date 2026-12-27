package org.rustmath.ui

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.SemanticsProperties
import org.rustmath.model.CompletenessDto
import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveResponse
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.LiveResultCard
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LiveResultStateTest {
    private val error = SolveResponse(error = SolveErrorDto(ErrorCodeDto.OUT_OF_SCOPE, "Unsupported input"))
    private val question = SolveResponse(error = SolveErrorDto(
        ErrorCodeDto.NEEDS_ASSUMPTION, "Select a variable", "ambiguous_target_var: x, y",
    ))
    private val answer = SolveResponse(ok = true, answer = "42")

    @Test
    fun candidateWarningIsVisibleWithoutOpeningATooltipAndClearsWithTheClaim() {
        val strings = uiStringsFor(LocaleDto.EN)
        val warning = "Listed solutions proven correct. Others may exist."
        var result by mutableStateOf(answer.copy(
            confidence = "proved",
            confidenceLabel = warning,
            verified = true,
            completeness = CompletenessDto.SOUND_ONLY,
        ))
        UiScene(locale = LocaleDto.EN, fontScale = 1.4f, width = 320) {
            LiveResultCard(result, null, false, strings, {})
        }.use { ui ->
            ui.render()
            assertTrue(ui.nodes.any { it.hasText(warning) })
            result = result.copy(completeness = CompletenessDto.COMPLETE, confidenceLabel = strings.verifiedProved)
            ui.render()
            assertTrue(ui.nodes.none { it.hasText(warning) })
        }
    }

    @Test
    fun errorsAndClarificationsHaveDistinctLocalizedHeadingsAndActions() {
        for (locale in LocaleDto.entries) {
            val strings = uiStringsFor(locale)
            var response by mutableStateOf(error)
            var variable = ""
            var opened = false
            UiScene(locale = locale, fontScale = 1.4f, width = 320) {
                LiveResultCard(response, "y", false, strings, { variable = it }, onOpenExamples = { opened = true })
            }.use { ui ->
                fun headed(label: String) = ui.nodes.any { it.hasText(label) && SemanticsProperties.Heading in it.config }
                ui.render()
                assertTrue(headed(strings.solveFailed))
                ui.button(strings.examplesTitle).click()
                assertTrue(opened)
                response = question
                ui.render()
                assertTrue(headed(strings.clarificationNeeded))
                assertEquals(Role.RadioButton, ui.button("x").config[SemanticsProperties.Role])
                assertTrue(ui.button("y").config[SemanticsProperties.Selected])
                ui.button("x").click()
                assertEquals("x", variable)
                response = answer
                ui.render()
                assertTrue(headed(strings.answerLabel))
                assertTrue(ui.nodes.none { it.hasText(strings.clarificationNeeded) })
            }
        }
    }

    @Test
    fun previousAnswersAreLabelledAndOldErrorsNeverDescribeTheNewProblem() {
        val strings = uiStringsFor(LocaleDto.EN)
        var response by mutableStateOf<SolveResponse?>(null)
        var busy by mutableStateOf(true)
        UiScene {
            LiveResultCard(response, null, true, strings, {}, isSolving = busy)
        }.use { ui ->
            ui.render()
            assertTrue(ui.nodes.any { it.hasText(strings.calculating) })
            response = question
            ui.render()
            assertTrue(ui.nodes.none { it.hasText("Select a variable") || it.hasText("x") })
            response = answer
            ui.render()
            assertTrue(ui.nodes.any { it.hasText(strings.previousAnswer) })
            assertTrue(ui.nodes.any { it.hasText("42") })
            assertTrue(ui.nodes.none { it.hasText(strings.answerLabel) })
            busy = false
            response = error
            ui.render()
            assertTrue(ui.nodes.none { it.hasText(strings.solveFailed) || it.hasText(strings.calculating) })
        }
    }
}
