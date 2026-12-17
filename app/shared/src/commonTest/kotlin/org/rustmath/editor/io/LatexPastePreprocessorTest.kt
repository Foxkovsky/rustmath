package org.rustmath.editor.io

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LatexPastePreprocessorTest {
    private fun toProto(latex: String): String = ProtocolSerializer.serialize(TextToAstParser.parse(latex))

    @Test
    fun keepsFunctionNamesSeparatedFromGreekArguments() {
        val proto = toProto(
            """\begin{vmatrix} \cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha \end{vmatrix}""",
        )
        assertEquals(
            "{det({mat({mat_row({cos({α})},{-sin({α})})},{mat_row({sin({α})},{cos({α})})})})}",
            proto,
        )
    }

    @Test
    fun expandsGreekLettersAndPreservesSubscriptBoundaries() {
        val detProto = toProto(
            """\begin{vmatrix} 1 & 1 & \varepsilon \\ 1 & 1 & \varepsilon^2 \\ \varepsilon^2 & \varepsilon & 1 \end{vmatrix}""",
        )
        assertTrue(detProto.contains("ε"), detProto)
        assertFalse(detProto.contains("varepsilon"), detProto)

        val derivProto = toProto("""\frac{d}{dx}\left(\sqrt{\varphi^2(x) + \psi^2(x)}\right)""")
        assertTrue(derivProto.contains("φ"), derivProto)
        assertTrue(derivProto.contains("ψ"), derivProto)
        assertFalse(derivProto.contains("psi"), derivProto)

        val subProto = toProto("""x_1\alpha + a_2\beta""")
        assertFalse(subProto.contains("x_1α"), subProto)
        assertFalse(subProto.contains("a_2β"), subProto)
        assertTrue(subProto.contains("x_1") && subProto.contains("α"), subProto)
    }

    @Test
    fun parsesDefiniteAndIndefiniteIntegralsWithGreekVariables() {
        assertEquals(
            "{integral_def({0},{frac({\\pi},{4})},{(sin({φ}))^2},{φ})}",
            toProto("""\int_{0}^{\pi/4} \sin^{2}\varphi \, d\varphi"""),
        )
        assertEquals(
            "{integral_def({0},{frac({\\pi},{2})},{(cos({α}))^3},{α})}",
            toProto("""\int_{0}^{\pi/2} \cos^{3}\alpha \, d\alpha"""),
        )
        assertEquals(
            "{integral({sin({θ})},{θ})}",
            toProto("""\int \sin\theta \, d\theta"""),
        )
        assertEquals(
            "{integral({frac({1},{φ})},{φ})}",
            toProto("""\int \frac{d\varphi}{\varphi}"""),
        )
        assertEquals(
            "{integral_def({1},{2},{frac({1},{φ})},{φ})}",
            toProto("""\int_{1}^{2} \frac{d\varphi}{\varphi}"""),
        )
        val leading = toProto("""\int d\varphi/\varphi""")
        assertTrue(leading.startsWith("{integral(") && leading.endsWith(",{φ})}"), leading)

        val pref = toProto("""x\int x dx""")
        assertFalse(pref.contains("xintegral"), pref)
        assertTrue(pref.contains("integral({x},{x})"), pref)
    }

    @Test
    fun separatesProductsFromMatrixEnvironmentsAndAbsBars() {
        val dot = toProto("""\begin{pmatrix}4\\-2\\-4\end{pmatrix}\cdot\begin{pmatrix}6\\-3\\2\end{pmatrix}""")
        val cross = toProto("""\begin{pmatrix}3\\-1\\2\end{pmatrix}\times\begin{pmatrix}1\\2\\-1\end{pmatrix}""")
        assertEquals(2, MAT_CALL.findAll(dot).count(), dot)
        assertEquals(2, MAT_CALL.findAll(cross).count(), cross)
        assertFalse(dot.contains("cdot"), dot)
        assertFalse(cross.contains("times"), cross)

        val lnAbs = toProto("""x\ln|x|""")
        assertFalse(lnAbs.contains("lnabs"), lnAbs)
        assertTrue(lnAbs.contains("ln({abs({x})})"), lnAbs)

        val cdotAbs = toProto("""2\cdot\left|x-1\right|""")
        assertFalse(cdotAbs.contains("cdotabs"), cdotAbs)
        assertTrue(cdotAbs.contains("abs({x-1})"), cdotAbs)
    }

    @Test
    fun handlesRichLogarithmArgumentsWithoutGluingOrCorruption() {
        val prod = toProto("""\ln x\cdot\log_{10}x-\ln a\cdot\log_a x""")
        assertFalse(prod.contains("cdot"), prod)
        assertTrue(prod.contains("log({x},{10})"), prod)
        assertTrue(prod.contains("log({x},{a})"), prod)

        val absArg = toProto("""\log_2 |x-1|""")
        assertTrue(absArg.contains("log({abs({x-1})},{2})"), absArg)

        val sinArg = toProto("""\log_2 \sin(x)""")
        assertTrue(sinArg.contains("log({sin({x})},{2})"), sinArg)

        val rootArg = toProto("""\log_2 \sqrt[3]{x}""")
        assertTrue(rootArg.contains("log({root({3},{x})},{2})"), rootArg)

        val piSq = toProto("""\log_2 \pi^2""")
        assertTrue(piSq.contains("log({\\pi^2},{2})"), piSq)

        val greekExp = toProto("""\log_2 x^\alpha""")
        assertTrue(greekExp.contains("log({x^α},{2})"), greekExp)

        val dec = toProto("""\log_{10} 2.5""")
        assertTrue(dec.contains("log({2.5},{10})"), dec)

        val subPlain = toProto("""\log_2 x_1""")
        assertTrue(subPlain.contains("log({x_1},{2})"), subPlain)

        val subBraced = toProto("""\log_2 x_{1}""")
        assertTrue(subBraced.startsWith("{log({") && subBraced.endsWith("},{2})}"), subBraced)
        assertFalse(subBraced.contains("){1}"), subBraced)

        val logPow = toProto("""\log_2^2 x""")
        assertFalse(logPow.contains("log({^"), logPow)

        val unparenSin = toProto("""\log_2 \sin x""")
        assertEquals("{log({sin({x})},{2})}", unparenSin)

        val nestedLogs = toProto("""\log_2(\log_{10} x)""")
        assertEquals("{log({log({x},{10})},{2})}", nestedLogs)

        val unparenNested = toProto("""\log_2 \log_3 x""")
        assertEquals("{log({log({x},{3})},{2})}", unparenNested)

        val greekSub = toProto("""\log_2 \alpha_1""")
        assertEquals("{log({α_1},{2})}", greekSub)

        val spacedPow = toProto("""\log_2 x ^ 2""")
        assertEquals("{log({x^2},{2})}", spacedPow)
    }

    @Test
    fun doesNotCorruptUnknownTrailingMacroInIntegral() {
        val proto = toProto("""\int x \dx""")
        assertFalse(proto.contains("integral({x \\"), proto)
    }

    @Test
    fun splitsTrailingDifferentialFractionsInIndefiniteAndDefiniteIntegrals() {
        val indef = toProto("""\int \sqrt[3]{\frac{x+1}{x-1}} \frac{dx}{(x-1)^3}""")
        assertEquals(
            "{integral({root({3},{frac({x+1},{x-1})})*frac({1},{(x-1)^3})},{x})}",
            indef,
        )

        val def = toProto("""\int_{0}^{\sqrt{2\pi}} \cos\frac{1}{x^{2}}\cdot\frac{dx}{x^{3}}""")
        assertEquals(
            "{integral_def({0},{root2({2\\pi})},{cos({frac({1},{x^2})})*frac({1},{x^3})},{x})}",
            def,
        )

        val trigFactor = toProto("""\int \sin x \frac{dx}{x}""")
        assertEquals(
            "{integral({sin({x})*frac({1},{x})},{x})}",
            trigFactor,
        )

        val logFactor = toProto("""\int \ln x \cdot \frac{dx}{x}""")
        assertEquals(
            "{integral({ln({x})*frac({1},{x})},{x})}",
            logFactor,
        )

        val sumOfDefs = toProto("""\int_{0}^{1} \frac{1}{x} dx + \int_{1}^{2} \frac{dx}{x}""")
        assertEquals(
            "{integral_def({0},{1},{frac({1},{x})},{x})+integral_def({1},{2},{frac({1},{x})},{x})}",
            sumOfDefs,
        )
    }

    @Test
    fun normalizesImplicitDerivativePasteWithoutBreakingOdeDerivative() {
        val implicit = toProto("""\frac{dy}{dx},\ x^4+y^4=x^2y^2""")
        assertEquals("{derivation_diff({x},{x^4+y^4=x^2 y^2})}", implicit)

        val ode = toProto("""\frac{dy}{dx} + y = x""")
        assertTrue(ode.contains("derivation_prime"), "Expected ODE prime derivative, got $ode")
    }

    @Test
    fun disambiguatesVectorDotAndCrossProductsWhilePreservingScalarOps() {
        val dotProto = toProto(
            """(2\begin{pmatrix}4 & -2 & -4\end{pmatrix} - 3\begin{pmatrix}6 & -3 & 2\end{pmatrix}) \cdot (\begin{pmatrix}4 & -2 & -4\end{pmatrix} + 2\begin{pmatrix}6 & -3 & 2\end{pmatrix})""",
        )
        assertTrue(dotProto.startsWith("{dot("), "Expected dot(...) call, got $dotProto")

        val crossProto = toProto(
            """(2\begin{pmatrix}3 & -1 & 2\end{pmatrix} + \begin{pmatrix}1 & 2 & -1\end{pmatrix}) \times \begin{pmatrix}1 & 2 & -1\end{pmatrix}""",
        )
        assertTrue(crossProto.startsWith("{cross("), "Expected cross(...) call, got $crossProto")

        val scalarMul = toProto("""2 \cdot 3 + 4 \times 5""")
        assertFalse(scalarMul.contains("dot("), scalarMul)
        assertFalse(scalarMul.contains("cross("), scalarMul)

        val scalarVec = toProto("""2 \cdot \begin{pmatrix}1 & 2 & 3\end{pmatrix}""")
        assertFalse(scalarVec.contains("dot("), scalarVec)

        val scalarTimesVec = toProto("""2 \times \begin{pmatrix}1 & 2 & 3\end{pmatrix}""")
        assertFalse(scalarTimesVec.contains("cross("), scalarTimesVec)

        val detProd = toProto("""\begin{vmatrix}1 & 2 \\ 3 & 4\end{vmatrix} \cdot \begin{vmatrix}5 & 6 \\ 7 & 8\end{vmatrix}""")
        assertFalse(detProd.contains("dot("), detProd)

        val matProd = toProto("""\begin{pmatrix}1 & 2 \\ 3 & 4\end{pmatrix} \cdot \begin{pmatrix}5 & 6 \\ 7 & 8\end{pmatrix}""")
        assertFalse(matProd.contains("dot("), matProd)

        val outerProd = toProto("""\begin{pmatrix}1 \\ 2\end{pmatrix} \cdot \begin{pmatrix}3 & 4\end{pmatrix}""")
        assertFalse(outerProd.contains("dot("), outerProd)

        val ivp = toProto("""\frac{dy}{dx}, y(0) = 1""")
        assertFalse(ivp.contains("derivation_diff"), ivp)
    }

    private companion object {
        val MAT_CALL = Regex("""mat\(""")
    }
}
