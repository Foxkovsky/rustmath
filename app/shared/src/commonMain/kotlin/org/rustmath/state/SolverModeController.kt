package org.rustmath.state

import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveModePatchDto
import org.rustmath.model.SolveRequest
import org.rustmath.editor.model.InputValidation

/** Identity of a solve request including every mode field that can change its result. */
internal typealias SolveRequestKey = SolveRequest

internal fun SolveRequest.toKey(): SolveRequestKey = copy(previewOnly = false)

/** Compose-backed solver mode fields shared by the live preview and step requests. */
internal class SolverModeController {
    var selectedTargetVar by mutableStateOf<String?>(null)
        private set
    var selectedMethod by mutableStateOf<String?>(null)
        private set
    var allowComplex by mutableStateOf(false)
        private set
    var analysisMode by mutableStateOf<String?>(null)
        private set
    var areaMode by mutableStateOf(false)
        private set
    var derivOrder by mutableStateOf<Int?>(null)
        private set
    var selectedMethodIndex by mutableStateOf(0)

    fun selectTarget(varName: String) {
        selectedTargetVar = varName
        analysisMode = null
        selectedMethodIndex = 0
    }

    fun applyPatch(patch: SolveModePatchDto) {
        if (patch.clearMethod) selectedMethod = null
        patch.method?.let { selectedMethod = it.ifBlank { null } }
        patch.allowComplex?.let { allowComplex = it }
        if (patch.clearAnalysisMode) analysisMode = null
        patch.analysisMode?.let { analysisMode = it.ifBlank { null } }
        patch.areaMode?.let { areaMode = it }
        patch.derivOrder?.let { derivOrder = it }
        if (patch.clearTargetVar) selectedTargetVar = null
        selectedMethodIndex = 0
    }

    fun reset(targetVar: String? = null) {
        selectedTargetVar = targetVar
        selectedMethod = null
        allowComplex = false
        analysisMode = null
        areaMode = false
        derivOrder = null
        selectedMethodIndex = 0
    }

    fun buildRequest(input: InputValidation.Ready, locale: LocaleDto, previewOnly: Boolean, mixedAnswers: Boolean = false): SolveRequest =
        SolveRequest(
            protocolInput = input.protocol,
            editorAst = input.ast,
            targetVar = selectedTargetVar,
            method = selectedMethod,
            locale = locale,
            areaMode = areaMode,
            derivOrder = derivOrder,
            allowComplex = allowComplex,
            analysisMode = analysisMode,
            previewOnly = previewOnly,
            mixedAnswers = mixedAnswers,
        )

}
