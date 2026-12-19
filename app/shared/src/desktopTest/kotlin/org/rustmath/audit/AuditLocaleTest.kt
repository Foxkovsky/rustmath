package org.rustmath.audit

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertTrue
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.SolveErrorDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StackDelimDto

class AuditLocaleTest {
    @Test
    fun distinguishStatementsAndExplicitProductsFromBareValuesAndRedundantZeros() {
        val one = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "1"))
        val equality = DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, one, one))
        fun system(vararg rows: DisplayNodeDto) =
            DisplayNodeDto(DisplayNodeKindDto.Stack(StackDelimDto.BRACE, rows.toList()))
        assertTrue(StepsAutoLinter.isStatement(system(equality, equality)))
        assertTrue(!StepsAutoLinter.isStatement(system(equality, one)))
        assertTrue(!StepsAutoLinter.isStatement(one))
        val findings = mutableListOf<LintFinding>()
        StepsAutoLinter.checkSignArtifact("3 \\cdot 0 + 2", "product", findings)
        StepsAutoLinter.checkSignArtifact("0 + 2", "sum", findings)
        assertEquals(listOf("sum"), findings.map { it.location })
    }

    @Test
    fun canonicalTagsAndStrictSelection() {
        assertEquals(listOf(LocaleDto.RU, LocaleDto.EN), HeadlessAuditCli.batchLocales(null))
        val tags = "en,ru,es,fr,de,ar,zh-Hans,pt-BR"
        assertEquals(tags, HeadlessAuditCli.batchLocales(tags).joinToString(",") { it.tag })
        assertEquals(tags.split(',').toSet(), HeadlessAuditCli.batchLocales("all").map { it.tag }.toSet())
        assertFails { HeadlessAuditCli.batchLocales("en,unsupported") }
        assertFails { HeadlessAuditCli.batchLocales("zh,zh-Hans") }
    }

    @Test
    fun errorProseIsCheckedWithoutTranscriptMetadata() {
        val response = SolveResponse(error = SolveErrorDto(message = "Solve the equation"))
        assertEquals("Solve the equation", StepsAutoLinter.visibleProse(response, LocaleDto.EN)["error"])
        for (locale in LocaleDto.entries) {
            val leaks = StepsAutoLinter.lint(response, locale)
            assertEquals(locale != LocaleDto.EN, leaks.any { it.code == "LINT_LOCALE_LEAK" })
        }
        val localized = SolveResponse(error = SolveErrorDto(message = "解方程"))
        assertTrue(StepsAutoLinter.lint(localized, LocaleDto.ZH).isEmpty())
    }
}
