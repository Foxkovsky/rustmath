package org.rustmath.editor

import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LatexPasteTest {
    @Test
    fun keepsBareArithmeticGroupsSeparateFromCommandArguments() {
        for ((braced, explicit) in listOf(
            "x=-{2x+9}" to "x=-(2x+9)",
            "x-{2x-{x+5}}" to "x-(2x-(x+5))",
            "4{a+b}" to "4(a+b)",
            "{x-1}^2" to "(x-1)^2",
            "\\frac{1-{x+2}}{x-3}" to "\\frac{1-(x+2)}{x-3}",
        )) assertEquals(toProto(explicit), toProto(braced), braced)
        assertEquals("{frac({x+1},{x-1})}", toProto("""\frac{x+1}{x-1}"""))
        assertEquals("{frac({x+1},{x-1})}", toProto("{frac({x+1},{x-1})}"))
    }

    @Test
    fun barsAreConjugationUnlessConsumedAsRepeatingDecimalDigits() {
        assertEquals(toProto("conj(x+y)"), toProto("""\overline{x+y}"""))
        assertEquals(toProto("2-conj(3+i)"), toProto("""2-\bar{3+i}"""))
        assertEquals("{frac({12},{99})}", toProto("""0.\overline{12}"""))
    }

    private fun toProto(latex: String): String = ProtocolSerializer.serialize(TextToAstParser.parse(latex))

    @Test
    fun stripsMathDelimitersAndLayoutMacros() {
        assertEquals("{frac({1},{2})+frac({3},{4})}", toProto("""$$\displaystyle \dfrac{1}{2} + \tfrac{3}{4}$$"""))
        assertEquals("{2x+3=7}", toProto("""\(2x + 3 = 7\)"""))
        assertEquals("{x^2-5x+6=0}", toProto("""\[x^2 - 5x + 6 = 0\]"""))
    }

    @Test
    fun parsesTrigRegionalAndPowerOnHeadForms() {
        assertEquals("{(sin({x}))^2+(cos({x}))^2}", toProto("""\sin^2 x + \cos^2 x"""))
        assertEquals("{tan({x})+cot({x})}", toProto("""\tg(x) + \ctg(x)"""))
        assertEquals("{log10({100})}", toProto("""\lg(100)"""))
        assertEquals("{atan({1})}", toProto("""\arctg(1)"""))
        assertEquals("{atan({3x})}", toProto("""\arctan(3x)"""))
        assertEquals("{derivation_diff({x},{atan({3x})})}", toProto("""\frac{d}{dx}(\arctan(3x))"""))
        assertEquals("{sin({deg({30})})+cos({deg({60})})}", toProto("""\sin(30^{\circ}) + \cos(60^{\circ})"""))
        assertEquals("{asin({frac({1},{2})})}", toProto("""\sin^{-1}\left(\frac{1}{2}\right)"""))
        assertEquals("{log({8},{2})}", toProto("""\log_{2}(8)"""))
    }

    @Test
    fun parsesCalculusOperatorsAndOdes() {
        assertEquals("{lim({x},{0},{frac({sin({x})},{x})})}", toProto("""\lim_{x \to 0} \frac{\sin x}{x}"""))
        assertEquals("{lim_right({x},{0},{frac({1},{x})})}", toProto("""\lim_{x \to 0^+} \frac{1}{x}"""))
        assertEquals("{lim_left({x},{2},{frac({1},{x-2})})}", toProto("""\lim_{x \to 2^{-}} \frac{1}{x-2}"""))
        assertEquals("{sigma_def({k},{1},{10},{k^2})}", toProto("""\sum_{k=1}^{10} k^2"""))
        assertEquals("{integral_def({0},{1},{x^2},{x})}", toProto("""\int_{0}^{1} x^2 \, dx"""))
        assertEquals("{derivation_diff({x},{x^3+2x})}", toProto("""\frac{d}{dx}(x^3 + 2x)"""))
        assertEquals("{nderivation_diff({x},{2},{sin({x})})}", toProto("""\frac{d^2}{dx^2}(\sin(x))"""))
        assertEquals("{derivation_prime({y})=2x}", toProto("""\frac{dy}{dx} = 2x"""))
        assertEquals("{derivation2_prime({y})+y=0}", toProto("""\frac{d^2 y}{dx^2} + y = 0"""))
    }

    @Test
    fun parsesEnvironmentsAbsoluteBinomMixedAndRegionalSeparators() {
        assertEquals("{system({=({x+y},{5})},{=({x-y},{1})})}", toProto("""\begin{cases} x + y = 5 \\ x - y = 1 \end{cases}"""))
        assertEquals("{mat({mat_row({1},{2})},{mat_row({3},{4})})}", toProto("""\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}"""))
        assertEquals("{det({mat({mat_row({1},{2})},{mat_row({3},{4})})})}", toProto("""\begin{vmatrix} 1 & 2 \\ 3 & 4 \end{vmatrix}"""))
        assertEquals("{abs({2x-3})=5}", toProto("""\left|2x - 3\right| = 5"""))
        assertEquals("{choose({6},{2})}", toProto("""\binom{6}{2}"""))
        assertEquals("{mfrac({2},{1},{3})+mfrac({1},{2},{3})}", toProto("""2\frac{1}{3} + 1\frac{2}{3}"""))
        assertEquals("{2.5+1.25}", toProto("2,5 + 1,25"))
        assertEquals("{12/4}", toProto("12 : 4"))
        assertEquals("{gcd({48},{18})}", toProto("""\gcd(48, 18)"""))
        assertEquals("{lcm({12},{18})}", toProto("""\lcm(12, 18)"""))
        assertEquals("{percent({25})*80}", toProto("""25\% \cdot 80"""))
        assertTrue(toProto("""17 \bmod 5""").contains("mod"))
    }
}
