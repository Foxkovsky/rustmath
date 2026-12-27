package org.rustmath.editor.io

import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put

/** One traversal keeps clipboard spelling, visual structure and a lossless school LaTeX subset. */
internal class EditorWire private constructor(
    val text: String,
    val ast: JsonObject,
    val latex: String?,
    val jsonDepth: Int = 1,
) {
    override fun toString() = text

    fun spelled(text: String) = EditorWire(text, ast, latex, jsonDepth)

    fun envelope() = buildJsonObject {
        put("version", 1)
        put("root", ast)
    }

    companion object {
        private val decimal = Regex("""[0-9]+(?:\.[0-9]+)?""")
        private val letter = Regex("[a-zA-Z]")

        fun leaf(kind: String, text: String): EditorWire {
            val latex = when (kind) {
                "number" -> text.takeIf(decimal::matches)
                "symbol" -> text.takeIf(letter::matches)
                "sign" -> when (text) {
                    "*" -> "\\cdot"
                    "+", "-", "=" -> text
                    else -> null
                }
                else -> null
            }
            return EditorWire(text, JsonObject(mapOf(kind to JsonPrimitive(text))), latex)
        }

        fun row(items: List<EditorWire>): EditorWire {
            if (items.size == 1) return items.single()
            return EditorWire(
                items.joinToString(""),
                JsonObject(mapOf("row" to JsonArray(items.map { it.ast }))),
                latexRow(items),
                2 + (items.maxOfOrNull { it.jsonDepth } ?: 0),
            )
        }

        private fun latexRow(items: List<EditorWire>): String? {
            if (items.isEmpty()) return null
            var previousOperand = false
            return buildString {
                for (item in items) {
                    val latex = item.latex ?: return null
                    val operand = "sign" !in item.ast
                    if (isNotEmpty()) append(if (operand && previousOperand) " \\cdot " else " ")
                    append(latex)
                    previousOperand = operand
                }
            }
        }

        fun call(name: String, vararg args: EditorWire) = EditorWire(
            args.joinToString(",", "$name(", ")") { "{$it}" },
            buildJsonObject {
                put("call", buildJsonObject {
                    put("name", name)
                    put("args", JsonArray(args.map { it.ast }))
                })
            },
            latexCall(name, args),
            3 + (args.maxOfOrNull { it.jsonDepth } ?: 0),
        )

        private fun latexCall(name: String, args: Array<out EditorWire>): String? {
            val values = args.map { it.latex?.takeUnless { arg -> '=' in arg } ?: return null }
            return when {
                name == "group" && values.size == 1 -> "(" + values.single() + ")"
                name == "frac" && values.size == 2 -> "\\frac{" + values[0] + "}{" + values[1] + "}"
                else -> null
            }
        }
    }
}
