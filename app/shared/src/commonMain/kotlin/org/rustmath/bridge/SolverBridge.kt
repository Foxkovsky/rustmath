@file:Suppress("EXPECT_ACTUAL_CLASSIFIERS_ARE_IN_BETA_WARNING")

package org.rustmath.bridge

import org.rustmath.model.ErrorCodeDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.FfiJson
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.i18n.currentSystemLocale

expect object SolverBridge {
    fun solveJson(requestJson: String): String
    fun parseJson(protocolInput: String): String
    fun bridgeVersion(): String
}

interface SolverClient {
    fun parse(protocolInput: String): ParseResponse
    fun solve(request: SolveRequest): SolveResponse
    fun version(): String = "unknown"
}

object NativeSolverClient : SolverClient {
    override fun parse(protocolInput: String): ParseResponse {
        val locale = currentSystemLocale()
        val raw = runCatching { SolverBridge.parseJson(protocolInput) }
            .getOrElse { err ->
                return ParseResponse(
                    ok = false,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.PARSE_ERROR,
                        message = EditorText.UNAVAILABLE[locale],
                        detail = err.message ?: err::class.simpleName.orEmpty(),
                    ),
                )
            }
        return runCatching { FfiJson.codec.decodeFromString<ParseResponse>(raw) }
            .getOrElse { err ->
                ParseResponse(
                    ok = false,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.INTERNAL_RENDER_ERROR,
                        message = EditorText.INVALID_RESPONSE[locale],
                        detail = err.message ?: raw.take(120),
                    ),
                )
            }
    }

    override fun solve(request: SolveRequest): SolveResponse {
        return routeLesson(request, ::invokeSolver)
    }

    private fun invokeSolver(request: SolveRequest): SolveResponse {
        val encoded = FfiJson.codec.encodeToString(SolveRequest.serializer(), request)
        val raw = runCatching { SolverBridge.solveJson(encoded) }
            .getOrElse { err ->
                return SolveResponse(
                    ok = false,
                    problem = request.protocolInput,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.INTERNAL_RENDER_ERROR,
                        message = EditorText.UNAVAILABLE[request.locale],
                        detail = err.message ?: err::class.simpleName.orEmpty(),
                    ),
                )
            }
        return runCatching { FfiJson.codec.decodeFromString<SolveResponse>(raw) }
            .getOrElse { err ->
                SolveResponse(
                    ok = false,
                    problem = request.protocolInput,
                    error = SolveErrorDto(
                        code = ErrorCodeDto.INTERNAL_RENDER_ERROR,
                        message = EditorText.INVALID_RESPONSE[request.locale],
                        detail = err.message ?: raw.take(120),
                    ),
                )
            }
    }

    override fun version(): String = runCatching { SolverBridge.bridgeVersion() }.getOrDefault("unavailable")
}

/** Send exactly one representation per call. Replay errors are terminal. */
internal fun routeLesson(request: SolveRequest, solve: (SolveRequest) -> SolveResponse): SolveResponse {
    val hasEditorInput = request.editorAst != null
    if (!hasEditorInput) return solve(request)
    val defaults = request.targetVar == null && request.method == null && request.systemVars == null &&
        request.derivOrder == null && request.analysisMode == null && !request.areaMode &&
        !request.allowComplex && !request.mixedAnswers
    if (defaults && request.latex != null) {
        val lesson = solve(request.copy(protocolInput = "", editorAst = null))
        val error = lesson.error
        if (lesson.ok || error?.code != ErrorCodeDto.OUT_OF_SCOPE || error.detail != "tutor_not_applicable") {
            return lesson
        }
    }
    return solve(request.copy(protocolInput = "", latex = null))
}
