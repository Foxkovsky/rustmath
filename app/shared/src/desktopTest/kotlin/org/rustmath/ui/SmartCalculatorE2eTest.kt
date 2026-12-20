package org.rustmath.ui

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.width
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import org.rustmath.audit.StepsAutoLinter
import org.rustmath.bridge.NativeSolverClient
import org.rustmath.editor.headless.StrictKeyboardSession
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.ui.i18n.uiStringsFor
import org.rustmath.ui.screens.LiveResultCard
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * End-to-end verification of RustMath as a smart step-by-step numerical calculator
 * (variable-free expressions): LaTeX paste, physical 3-sheet keyboard entry, live preview
 * with exact + decimal/scientific forms, 8-locale step linting, and Skia rendering (incl. AR RTL).
 */
class SmartCalculatorE2eTest {
    private val allLocales = listOf(
        LocaleDto.EN,
        LocaleDto.RU,
        LocaleDto.ES,
        LocaleDto.FR,
        LocaleDto.DE,
        LocaleDto.AR,
        LocaleDto.ZH,
        LocaleDto.PT,
    )

    private fun pasteProtocol(latex: String): String =
        ProtocolSerializer.serialize(TextToAstParser.parse(latex))

    @Test
    fun variableFreeCalculatorExpressionsSolveCleanlyAcrossAllEightLocales() {
        val cases = listOf(
            Triple("""120 \cdot (1 + 15\%)""", "138", false),
            Triple("""3.2 \cdot 10^{-4} + 5 \cdot 10^{-5}""", "37/100000", false),
            Triple("""0.(3) + 0.(6)""", "1", false),
            Triple("""1.2\overline{3} - \frac{1}{30}""", "6/5", false),
            Triple("""\left(\frac{8}{27}\right)^{-\frac{2}{3}}""", "9/4", false),
            Triple("""\sqrt{7 + 4\sqrt{3}}""", "2 + sqrt(3)", true),
            Triple("""\sin^2\left(\frac{\pi}{5}\right) + \cos^2\left(\frac{\pi}{5}\right)""", "1", false),
            Triple("""\cosh^2(1) - \sinh^2(1)""", "1", false),
            Triple("""\sin(2) + \ln(3)""", "", true),
            Triple("""\arctan(2)""", "", true),
            Triple("""\sin(2) + 2 + 3 \cdot 4""", "", true),
            Triple("""127 \bmod 11""", "6", false),
            Triple("""\binom{10}{3}""", "120", false),
            Triple("""\sum_{k=1}^{10} k^2""", "385", false),
        )
        for ((latex, expectedAnswer, requireApprox) in cases) {
            val protocol = pasteProtocol(latex)
            for (locale in allLocales) {
                val preview = NativeSolverClient.solve(
                    SolveRequest(protocolInput = protocol, locale = locale, previewOnly = true),
                )
                assertTrue(preview.ok, "Live preview failed for $latex ($locale): ${preview.error}")
                val full = NativeSolverClient.solve(
                    SolveRequest(protocolInput = protocol, locale = locale, previewOnly = false),
                )
                assertTrue(full.ok && full.verified, "Full solve failed for $latex ($locale): ${full.error}")
                if (expectedAnswer.isNotEmpty()) {
                    assertEquals(expectedAnswer, full.answer, "Answer mismatch for $latex ($locale)")
                }
                if (requireApprox) {
                    assertTrue(
                        full.alternativeForms.any { it.startsWith("≈") },
                        "Expected decimal approximation ≈ for $latex ($locale), got ${full.alternativeForms}",
                    )
                    assertTrue(
                        preview.alternativeFormSpans.isNotEmpty(),
                        "Expected rich preview alternativeFormSpans for $latex ($locale)",
                    )
                }
                val lints = StepsAutoLinter.lint(full, locale)
                assertTrue(lints.isEmpty(), "Step lints for $latex ($locale): $lints")
            }
        }
    }

    @Test
    fun coreCalculatorExpressionsAreReachableFromPhysicalKeyboard() {
        val keyboardCases = listOf(
            "TAP:DIGIT_1 TAP:DIGIT_5 LP:DECIMAL:1 TAP:MUL TAP:DIGIT_2 TAP:DIGIT_4 TAP:DIGIT_0" to """15\% \cdot 240""",
            "TAB:FUNCTIONS TAP:SIN TAP:DIGIT_2 CTRL:RIGHT TAP:ADD TAB:FUNCTIONS TAP:LN TAP:DIGIT_3" to """\sin(2) + \ln(3)""",
            "TAB:FUNCTIONS LP:FACTORIAL:4 TAP:DIGIT_1 TAP:DIGIT_2 TAP:DIGIT_7 LP:DECIMAL:0 TAP:DIGIT_1 TAP:DIGIT_1" to """127 \bmod 11""",
            "TAB:FUNCTIONS LP:FACTORIAL:2 TAP:DIGIT_8 TAP:DIGIT_4 LP:DECIMAL:0 TAP:DIGIT_1 TAP:DIGIT_2 TAP:DIGIT_6" to """\gcd(84, 126)""",
        )
        for ((gestures, latex) in keyboardCases) {
            val kb = StrictKeyboardSession(LocaleDto.RU).executeSequence(gestures)
            assertTrue(kb.ok, "Keyboard failed for $latex: ${kb.error}")
            assertEquals(pasteProtocol(latex), kb.protocol, "Keyboard/paste mismatch for $latex")
        }
    }

    @Test
    fun liveResultCardRendersExactAndApproximateCalculatorAnswersInRuAndArabicRtl() {
        val samples = listOf(
            """\sin(2) + \ln(3)""" to LocaleDto.RU,
            """\sin(2) + \ln(3)""" to LocaleDto.AR,
            """3.2 \cdot 10^{-4} + 5 \cdot 10^{-5}""" to LocaleDto.EN,
        )
        for ((latex, locale) in samples) {
            val resp = NativeSolverClient.solve(
                SolveRequest(protocolInput = pasteProtocol(latex), locale = locale, previewOnly = true),
            )
            assertTrue(resp.ok, "Preview failed for $latex ($locale)")
            val dir = if (locale == LocaleDto.AR) LayoutDirection.Rtl else LayoutDirection.Ltr
            val scene = ImageComposeScene(width = 800, height = 360, density = Density(2f)) {
                CompositionLocalProvider(LocalLayoutDirection provides dir) {
                    RustMathTheme(themeMode = ThemeMode.LIGHT) {
                        Box(
                            modifier = Modifier
                                .background(Color.White)
                                .padding(16.dp)
                                .width(360.dp),
                        ) {
                            LiveResultCard(
                                response = resp,
                                selectedTargetVar = null,
                                isStale = false,
                                strings = uiStringsFor(locale),
                                onSelectTargetVar = {},
                                onApplyActionHint = {},
                            )
                        }
                    }
                }
            }
            val bytes = try {
                scene.render(nanoTime = 0L).encodeToData()?.bytes ?: ByteArray(0)
            } finally {
                scene.close()
            }
            assertTrue(bytes.size > 2_000, "LiveResultCard PNG unexpectedly small for $latex ($locale)")
        }
    }
}
