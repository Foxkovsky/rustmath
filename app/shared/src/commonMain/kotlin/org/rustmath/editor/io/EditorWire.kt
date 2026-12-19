package org.rustmath.editor.io

import kotlinx.serialization.json.JsonArray
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.JsonPrimitive
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put

/** One traversal produces the solve tree and a separate legacy clipboard/history spelling. */
internal class EditorWire private constructor(val text: String, val ast: JsonObject, val jsonDepth: Int = 1) {
    override fun toString() = text

    fun spelled(text: String) = EditorWire(text, ast, jsonDepth)

    fun envelope() = buildJsonObject {
        put("version", 1)
        put("root", ast)
    }

    companion object {
        fun leaf(kind: String, text: String) = EditorWire(text, JsonObject(mapOf(kind to JsonPrimitive(text))))

        fun row(items: List<EditorWire>): EditorWire {
            if (items.size == 1) return items.single()
            return EditorWire(
                items.joinToString(""),
                JsonObject(mapOf("row" to JsonArray(items.map { it.ast }))),
                2 + (items.maxOfOrNull { it.jsonDepth } ?: 0),
            )
        }

        fun call(name: String, vararg args: EditorWire) = EditorWire(
            args.joinToString(",", "$name(", ")") { "{$it}" },
            buildJsonObject {
                put("call", buildJsonObject {
                    put("name", name)
                    put("args", JsonArray(args.map { it.ast }))
                })
            },
            3 + (args.maxOfOrNull { it.jsonDepth } ?: 0),
        )
    }
}
