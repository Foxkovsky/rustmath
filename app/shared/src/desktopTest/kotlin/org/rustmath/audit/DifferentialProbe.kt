package org.rustmath.audit

import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.jsonObject
import kotlinx.serialization.json.jsonPrimitive
import kotlinx.serialization.json.put
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.model.FfiJson
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest

/** JSON lines over the real editor and release bridge. No reference answer enters the process. */
object DifferentialProbe {
    @JvmStatic
    fun main(args: Array<String>) {
        System.`in`.bufferedReader().forEachLine { line ->
            val input = FfiJson.codec.parseToJsonElement(line).jsonObject
            val ast = input["editor_ast"]?.jsonObject ?: run {
                val command = EditorCommand.PasteText(input.getValue("latex").jsonPrimitive.content)
                val row = MathEditorEngine.reduce(EditorState.EMPTY, command).root
                (ProtocolSerializer.validate(row) as? InputValidation.Ready)?.ast
            }
            val result = NativeSolverClient.solve(SolveRequest("", locale = LocaleDto.EN, editorAst = ast))
            println(buildJsonObject {
                put("verified", result.ok && result.verify.passed)
                put("problem", result.problem)
                put("answer", result.answer)
                put("domain", result.domain)
                put("error", result.error?.code?.name)
            })
        }
    }
}
