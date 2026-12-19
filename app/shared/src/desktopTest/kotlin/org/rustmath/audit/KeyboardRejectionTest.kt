package org.rustmath.audit

import java.nio.file.Files
import kotlinx.serialization.decodeFromString
import kotlinx.serialization.json.Json
import kotlin.test.Test
import kotlin.test.assertEquals

class KeyboardRejectionTest {
    @Test
    fun incompletePasteReportsEditorFeedbackInsteadOfParsingAnEmptyRequest() {
        val dir = Files.createTempDirectory("editor-feedback").toFile()
        try {
            val bank = dir.resolve("feedback.jsonl")
            bank.writeText("""{"id":"incomplete","domain":"error-ux","latex":"2x + "}""")
            HeadlessAuditCli.main(arrayOf("--mode", "batch", "--bank", bank.path, "--out-dir", dir.path))
            for (locale in listOf("en", "ru")) {
                val transcript = dir.resolve("transcripts/incomplete_$locale.md").readText()
                assertEquals(false, transcript.contains("empty_input"), transcript)
                assertEquals(true, transcript.contains("editor_"), transcript)
            }
        } finally {
            dir.deleteRecursively()
        }
    }

    @Test
    fun matchingErrorsRequireTheSameStructuralInput() {
        val dir = Files.createTempDirectory("keyboard-rejection").toFile()
        try {
            val bank = dir.resolve("reject.jsonl")
            bank.writeText(listOf(3, 5).joinToString("\n") {
                """{"id":"reject$it","latex":"\\sqrt{-3}","actions":"TAP:SQRT TAP:SUB TAP:DIGIT_$it CTRL:RIGHT"}"""
            })
            HeadlessAuditCli.main(arrayOf("--mode", "batch", "--bank", bank.path,
                "--out-dir", dir.path, "--locales", "en", "--render-pngs", "false"))
            val rows = Json.decodeFromString<List<BatchCaseResult>>(dir.resolve("batch_summary.json").readText())
            assertEquals(listOf("OUT_OF_SCOPE", "OUT_OF_SCOPE"), rows.map { it.error_code })
            assertEquals(listOf(true, false), rows.map { it.keyboard?.semantic_match })
        } finally {
            dir.deleteRecursively()
        }
    }
}
