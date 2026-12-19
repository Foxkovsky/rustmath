package org.rustmath.audit

import org.rustmath.bridge.NativeSolverClient
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveRequest
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.io.TextToAstParser
import org.rustmath.editor.model.InputValidation
import kotlin.test.Test
import kotlin.test.assertTrue

/** Exercise the same localized step rows and formulas as the desktop walkthrough. */
class TextbookStepsLintTest {
    private fun pasted(text: String): SolveRequest {
        val input = ProtocolSerializer.validate(TextToAstParser.parse(text)) as InputValidation.Ready
        return SolveRequest(input.protocol, editorAst = requireNotNull(input.ast))
    }

    @Test
    fun pastedOdeAndDeclaredComplexSystem() {
        val ode = pasted("""2 \e^x \tan y + (1+\e^x)\sec^2 y \, y'=0""")
        val system = pasted("""\begin{cases} iz_1 + z_2 = \i \\ (i+1)z_1 + (1-i)z_2 = 1+i \end{cases}""")
        for (request in listOf(
            ode,
            system.copy(systemVars = listOf("z_1", "z_2"), allowComplex = true),
        )) {
            val response = NativeSolverClient.solve(request)
            assertTrue(response.verify.passed, "${request.protocolInput}: ${response.error}")
            assertTrue(response.problem.isNotEmpty() && response.answer.isNotEmpty())
            checkSteps(request)
        }
    }

    @Test
    fun pastedPointValuesAndAbsoluteArea() {
        for ((text, expected) in listOf(
            """\left.\frac{d}{dx}(\sqrt{x^2+3}+\frac{2x}{x+1})\right|_{x=1}""" to "1",
            """\frac{d}{dx}(\frac{x^2-2}{x^2+2})\Big|_{x=2}""" to "4/9",
            """\int_{-1}^{2} \lvert x - 1 \rvert \, dx""" to "5/2",
        )) {
            val request = pasted(text)
            val response = NativeSolverClient.solve(request)
            assertTrue(response.answer == expected && response.problem.isNotEmpty(), "$text $response")
            checkSteps(request)
        }
    }
    private val forbidden = setOf(
        "LINT_SHALLOW_BLACKBOX",
        "LINT_SIGN_ARTIFACT",
        "LINT_DUPLICATE_STEP_DESC",
        "LINT_BARE_CALC_LINE",
        "LINT_OPAQUE_CONCLUSION",
        "LINT_LOCALE_LEAK",
        "LINT_PLAINTEXT_LEAK",
    )

    private fun checkSteps(vararg requests: SolveRequest) {
        val failures = mutableListOf<String>()
        for (request in requests) {
            for (locale in listOf(LocaleDto.EN, LocaleDto.RU)) {
                val response = NativeSolverClient.solve(request.copy(locale = locale))
                val label = "$locale ${request.protocolInput}"
                if (!response.ok || !response.verify.passed || response.steps.isEmpty()) {
                    failures.add("$label failed: ${response.error}")
                    continue
                }
                for (finding in StepsAutoLinter.lint(response, locale)) {
                    if (finding.code in forbidden) failures.add("$label $finding")
                }
            }
        }
        assertTrue(failures.isEmpty(), failures.joinToString("\n"))
    }

    @Test
    fun soundness() = checkSteps(
        SolveRequest("{x^8-9*x^4+18=0}"),
        SolveRequest("{x^6-3*x^3-10=0}"),
        SolveRequest("{frac({1},{root2({2})-root({3},{2})})}"),
        SolveRequest("{frac({4-3*root2({2})},{(root({4},{2})-root({4},{8}))^2})}"),
        SolveRequest("{frac({(root({3},{9})+root2({3}))^2},{root({3},{3})+2*root({6},{3})+1})}"),
        SolveRequest("{root2({frac({1-cos({deg({246})})},{1+cos({deg({246})})})})}"),
        SolveRequest("{log({tan({deg({22})})},{10})+log({tan({deg({68})})},{10})}"),
        SolveRequest("{7^(x^3-4*x-2)>frac({1},{49})}"),
        SolveRequest("{log({x^2-8*x},{frac({1},{3})})+2>=0}"),
        SolveRequest("{system({>({abs({3*x+1})},{0})},{<({abs({3*x+1})},{frac({1},{3})})})}"),
        SolveRequest("{derivation_diff({x},{ln({abs({5*x-2})})})}"),
        SolveRequest("{lim({h},{0},{frac({root2({x+h})-root2({x})},{h})})}"),
        SolveRequest("{lim({x},{+\\infty},{(cos({frac({1},{x})}))^x})}"),
        SolveRequest("{lim({n},{\\infty},{frac({2^n},{3^n-5})})}"),
        SolveRequest("{integral({frac({1},{root({3},{x})-x})},{x})}"),
        SolveRequest("{integral_def({1},{5},{frac({1},{root({3},{x-2})})},{x})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({n},{factorial({n+1})})})}"),
        SolveRequest("{frac({x},{(x^2+1)^(frac({3},{2}))})}", method = "function_analyze"),
        SolveRequest("{frac({1},{x})+frac({2},{x^2})-frac({4},{x^3})}", method = "function_analyze"),
        SolveRequest("{det({mat({mat_row({frac({1+t^2},{1-t^2})},{frac({2*t},{1-t^2})})},{mat_row({frac({2*t},{1-t^2})},{frac({1+t^2},{1-t^2})})})})}"),
        SolveRequest("{det({mat({mat_row({1},{log({a},{b})})},{mat_row({log({b},{a})},{1})})})}"),
        SolveRequest("{(mat({mat_row({a},{b})},{mat_row({c},{d})}))^(-1)}"),
        SolveRequest("{(mat({mat_row({4},{3},{-3})},{mat_row({2},{3},{-2})},{mat_row({4},{4},{-3})}))^6}"),
        SolveRequest("{taylor({(1+z)^a},{z},{0},{5})}"),
        SolveRequest("{taylor({frac({1},{root2({9+z^2})})},{z},{0},{5})}"),
        SolveRequest("{taylor({ln({z+root2({1+z^2})})},{z},{0},{5})}"),
        SolveRequest("{derivation_diff({x},{y})=frac({3*y},{x})+x}"),
        SolveRequest("{system({=({derivation_diff({t},{x})},{y-x})},{=({derivation_diff({t},{y})},{y-2*x})},{=({function({x},{0})},{1})},{=({function({y},{0})},{1})})}"),
        SolveRequest("{system({=({derivation_diff({t},{x})},{2*x-5*y})},{=({derivation_diff({t},{y})},{5*x-6*y})})}"),
    )

    @Test
    fun trigonometryAndInequalities() = checkSteps(
        SolveRequest("{sin({2*x})+cos({2*x})=root2({2})*sin({3*x})}"),
        SolveRequest("{cos({3*x})-sin({x})=root2({3})*(cos({x})-sin({3*x}))}"),
        SolveRequest("{2*(cos({4*x})-sin({x})*cos({3*x}))=sin({4*x})+sin({2*x})}"),
        SolveRequest("{sin({2*x})*sin({6*x})-cos({2*x})*cos({6*x})=-root2({2})*sin({3*x})*cos({8*x})}"),
        SolveRequest("{tan({2*x})*cos({3*x})+sin({3*x})+root2({2})*sin({5*x})=0}"),
        SolveRequest("{cos({x})^58+sin({x})^40=1}"),
        SolveRequest("{system({<({1},{2^(x*(x+2))})},{<({2^(x*(x+2))},{8})})}"),
        SolveRequest("{system({<({(frac({729},{1000000}))^3},{(frac({3},{10}))^(x^2-5*x+4)})},{<({(frac({3},{10}))^(x^2-5*x+4)},{frac({100},{9})})})}"),
        SolveRequest("{root2({frac({3*x-1},{2-x})})<1}"),
        SolveRequest("{frac({x^2+2},{root2({x^2+1})})>=2}"),
        SolveRequest("{frac({root2({1-2*x+x^2})+x},{x})>0}"),
        SolveRequest("{2*log({x},{10})<(log({x},{10}))^2}"),
        SolveRequest("{log({frac({6},{x})},{10})>log({x+5},{10})}"),
        SolveRequest("{log({1+log({x},{frac({1},{3})})},{2})<1}"),
        SolveRequest("{frac({1-log({x},{4})},{1+log({x},{2})})<=frac({1},{2})}"),
        SolveRequest("{log({log({x},{3})},{frac({1},{2})})>1}"),
    )

    @Test
    fun equationsAndSystems() = checkSteps(
        SolveRequest("{3*root({5},{3*x-1})+2=0}"),
        SolveRequest("{root2({x+1})-root2({9-x})=root2({2*x-12})}"),
        SolveRequest("{root2({3*x+4})+root2({x-4})=2*root2({x})}"),
        SolveRequest("{root2({x^2-1})-frac({6},{root2({x^2-1})})=1}"),
        SolveRequest("{root2({frac({1+x},{x})})+frac({1},{x})=5}"),
        SolveRequest("{frac({4},{root({5},{(11*x-1)^2})})=frac({root({5},{(11*x-1)^2})},{4})}"),
        SolveRequest("{log({log({log({x},{4})},{3})},{2})=0}"),
        SolveRequest("{log({(log({x-4},{2}))^2},{3})=0}"),
        SolveRequest("{(log({4*x},{2}))^2-4*log({x},{4})=12}"),
        SolveRequest("{log({2*x-root2({x+6})},{x+6})=frac({1},{2})}"),
        SolveRequest("{6^((log({x},{6}))^2)+x^(log({x},{6}))=12}"),
        SolveRequest("{z^(log({z},{5}))=25*root({3},{z^4})}"),
        SolveRequest("{system({=({x^4+y^4},{82})},{=({x*y},{3})})}"),
        SolveRequest("{system({=({(x-y)*x*y},{30})},{=({(x+y)*x*y},{120})})}"),
        SolveRequest("{system({=({frac({x^2+y^2},{x+y})},{frac({10},{3})})},{=({frac({1},{x})+frac({1},{y})},{frac({3},{4})})})}"),
        SolveRequest("{system({=({frac({x},{y})+frac({y},{x})},{frac({5},{2})})},{=({x^2-y^2},{3})})}"),
        SolveRequest("{system({=({2*x-3*abs({y})},{1})},{=({abs({x})+2*y},{4})})}"),
        SolveRequest("{system({=({y},{x^2+1})},{=({y},{abs({3*x^2-5})})})}"),
        SolveRequest("{system({=({2^x+2^y},{5})},{=({2^(x+y)},{4})})}"),
        SolveRequest("{system({=({8^x},{10*y})},{=({2^x},{5*y})})}"),
    )

    @Test
    fun differentialEquations() = checkSteps(
        SolveRequest("{derivation_diff({x},{y})=\\e^(x+y)}"),
        SolveRequest("{x*y+root2({1-x^2})*derivation_diff({x},{y})=0}"),
        SolveRequest("{y*\\e^(2*x)-(1+\\e^(2*x))*derivation_diff({x},{y})=0}"),
        SolveRequest("{2*\\e^x*tan({y})+(1+\\e^x)*(sec({y}))^2*derivation_diff({x},{y})=0}"),
        SolveRequest("{system({=({1+y^2-x*y*derivation_diff({x},{y})},{0})},{=({function({y},{1})},{0})})}"),
        SolveRequest("{system({=({(x^2*y-y)+(x*y^2+x)*derivation_diff({x},{y})},{0})},{=({function({y},{1})},{1})})}"),
        SolveRequest("{derivation_diff({x},{y})=cos({x+y})}"),
        SolveRequest("{derivation_diff({x},{y})=(4*x+y+1)^2}"),
        SolveRequest("{derivation_diff({x},{y})=frac({1},{2*x+y})}"),
        SolveRequest("{derivation_diff({x},{y})=frac({x-y},{x+y})}"),
        SolveRequest("{y^2+(x^2-x*y)*derivation_diff({x},{y})=0}"),
        SolveRequest("{x*(derivation_diff({x},{y})+\\e^(frac({y},{x})))=y}"),
        SolveRequest("{system({=({derivation_diff({t},{x})},{3*x-2*y})},{=({derivation_diff({t},{y})},{4*x+7*y})},{=({function({x},{0})},{1})},{=({function({y},{0})},{0})})}"),
        SolveRequest("{system({=({derivation_diff({t},{x})},{-x+2*y})},{=({derivation_diff({t},{y})},{-2*x-5*y})},{=({function({x},{0})},{0})},{=({function({y},{0})},{1})})}"),
    )

    @Test
    fun series() = checkSteps(
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({1},{root2({n*(n+1)})})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({1},{root2({n*(n+1)*(n+2)})})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{sin({frac({\\pi},{n})})})}"),
        SolveRequest("{sigma_def({n},{3},{\\infty},{n^2*(tan({frac({\\pi},{n})}))^6})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{root({3},{n^2})*atan({frac({1},{n^2})})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({n^n},{factorial({n})})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({factorial({3*n+1})},{8^n*n^2})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({\\e^(2*n+1)},{factorial({n})})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({2^n},{(n+1)*3^n})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{\\e^(-n^2)})}"),
        SolveRequest("{sigma_def({n},{2},{\\infty},{frac({ln({n})},{root({3},{n^2})})})}"),
        SolveRequest("{sigma_def({n},{2},{\\infty},{frac({1},{n*(ln({n}))^2})})}"),
        SolveRequest("{sigma_def({n},{1},{\\infty},{frac({(x-2)^n},{n*3^n})})}", targetVar = "x"),
    )

    @Test
    fun matrices() = checkSteps(
        SolveRequest("{mat({mat_row({1},{2})},{mat_row({3},{4})})*X=mat({mat_row({3},{5})},{mat_row({5},{9})})}"),
        SolveRequest("{X*mat({mat_row({3},{-2})},{mat_row({5},{-4})})=mat({mat_row({-1},{2})},{mat_row({-5},{6})})}"),
        SolveRequest("{mat({mat_row({3},{-1})},{mat_row({5},{-2})})*X*mat({mat_row({5},{6})},{mat_row({7},{8})})=mat({mat_row({14},{16})},{mat_row({9},{10})})}"),
        SolveRequest("{mat({mat_row({1},{2},{-3})},{mat_row({3},{2},{-4})},{mat_row({2},{-1},{0})})*X=mat({mat_row({1},{-3},{0})},{mat_row({10},{2},{7})},{mat_row({10},{7},{8})})}"),
        SolveRequest("{system({=({x*cos({α})-y*sin({α})},{cos({β})})},{=({x*sin({α})+y*cos({α})},{sin({β})})})}", systemVars = listOf("x", "y")),
        SolveRequest("{system({=({x*tan({α})+y},{sin({α+β})})},{=({x-y*tan({α})},{cos({α+β})})})}", systemVars = listOf("x", "y")),
        SolveRequest("{system({=({a*x+b*y},{a*d})},{=({b*x+c*y},{b*d})})}", systemVars = listOf("x", "y")),
        SolveRequest("{system({=({2*a*x-3*b*y+c*z},{0})},{=({3*a*x-6*b*y+5*c*z},{2*a*b*c})},{=({5*a*x-4*b*y+2*c*z},{3*a*b*c})})}", systemVars = listOf("x", "y", "z")),
        SolveRequest("{mat({mat_row({4},{6})},{mat_row({6},{9})})*X=mat({mat_row({1},{1})},{mat_row({1},{1})})}"),
        SolveRequest("{X*mat({mat_row({1},{2})},{mat_row({3},{4})})=mat({mat_row({1},{2})},{mat_row({3},{4})})*X}"),
    )

    @Test
    fun calculus() = checkSteps(
        SolveRequest("{integral_def({0},{2},{integral_def({x},{x*root2({3})},{frac({x},{x^2+y^2})},{y})},{x})}"),
        SolveRequest("{integral_def({0},{1},{integral_def({0},{x},{integral_def({0},{root2({x^2+y^2})},{z},{z})},{y})},{x})}"),
        SolveRequest("{integral_def({0},{3},{integral_def({0},{2*x},{integral_def({0},{root2({x*y})},{z},{z})},{y})},{x})}"),
        SolveRequest("{integral_def({0},{a},{integral_def({0},{root2({a*x})},{integral_def({a-x},{2*(a-x)},{1},{z})},{y})},{x})}"),
        SolveRequest("{integral_def({0},{a},{integral_def({0},{root2({a^2-x^2})},{\\e^(x^2+y^2)},{y})},{x})}"),
        SolveRequest("{integral({x*root2({a*x+b})},{x})}"),
        SolveRequest("{integral({(sec({x}))^2*root2({(tan({x}))^3})},{x})}"),
        SolveRequest("{integral({(frac({sec({x})},{1+tan({x})}))^2},{x})}"),
        SolveRequest("{integral({(tan({x})+cot({x}))^2},{x})}"),
        SolveRequest("{integral({root({3},{x^2-2*x+1})},{x})}"),
        SolveRequest("{integral({frac({1},{sec({x})})},{x})}"),
        SolveRequest("{lim({x},{+\\infty},{frac({7*x-4},{root2({x^3+5})})})}"),
        SolveRequest("{lim({x},{+\\infty},{frac({3*x-4},{root({3},{x^2-1})})})}"),
        SolveRequest("{lim({x},{+\\infty},{frac({2*x+1},{root({3},{x^3-2})})})}"),
    )

    @Test
    fun signsAndRepeatedReductions() = checkSteps(
        SolveRequest("{5-(-7)+(-3)-(-2)}"),
        SolveRequest("{sin({pi})+cos({0})}"),
        SolveRequest("{x-1>0}"),
        SolveRequest("{2^3*3^2*5}"),
        SolveRequest("{lcm({4},{6},{8})}"),
        SolveRequest("{prime_factor({97})}"),
        SolveRequest("{mfrac({2},{1},{3})}"),
        SolveRequest("{frac({x},{x-2})=3}"),
        SolveRequest("{root2({x+1})=x-1}"),
        SolveRequest("{sin({x})+x*cos({x})}"),
        SolveRequest("{derivation_diff({x},{5x})}"),
        SolveRequest("{sigma_def({k},{1},{4},{k^2})}"),
        SolveRequest("{sigma_def({i},{1},{n},{i})}"),
        SolveRequest("{frac({x^2+1},{x})}"),
        SolveRequest("{2*integral_def({0},{1},{x},{x})+3*integral_def({0},{2},{x^2},{x})}"),
        SolveRequest("{3*(2-7)+4*(3-8)}"),
        SolveRequest("{frac({1},{6})+frac({2},{3})-frac({3},{8})+frac({1},{12})}"),
        SolveRequest("{frac({x^2-4},{x-2})}"),
        SolveRequest("{frac({x^2-9},{x^2-6*x+9})}"),
        SolveRequest("{(x-2)*(x-3)*(x-4)}"),
        SolveRequest("{(x-2)^3-(x-3)^2}"),
        SolveRequest("{(x-1)^4}"),
        SolveRequest("{root2({50})-root2({8})+root2({18})}"),
        SolveRequest("{root2({48})-root2({27})-root2({12})}"),
        SolveRequest("{frac({1},{root2({3})-root2({2})})}"),
        SolveRequest("{root2({5-2*root2({6})})}"),
        SolveRequest("{derivation_diff({x},{(2-x^2)*(3-x)})}"),
        SolveRequest("{derivation_diff({x},{frac({x-1},{2-x^2})})}"),
        SolveRequest("{derivation_diff({x},{frac({-x^2},{-x+1})})}"),
        SolveRequest("{3*(x-2)-2*(x+3)=4*(2-x)}"),
        SolveRequest("{(x-3)*(x+2)<=0}"),
        SolveRequest("{system({>=({x^2+5*x+6},{6})},{<=({x^2+5*x+6},{12})})}"),
    )

    @Test
    fun additionalWorkedExamples() = checkSteps(
        SolveRequest("{(root2({factorial({4})*factorial({3})}))^2}"),
        SolveRequest("{frac({(factorial({6})+factorial({7}))},{factorial({5})})}"),
        SolveRequest("{frac({(factorial({7})+factorial({8}))},{(factorial({6})+factorial({7}))})}"),
        SolveRequest("{(1+imag({}))*root2({2})}"),
        SolveRequest("{-frac({3},{2})-2\\i}"),
        SolveRequest("{-frac({root2({2})},{2})+frac({root2({2})},{2})*\\i}"),
        SolveRequest("{-frac({root2({2})},{2})-frac({root2({2})},{2})*\\i}"),
        SolveRequest("{512-512*imag({})*root2({3})}"),
        SolveRequest("{8*root2({2})-8*imag({})*root2({2})}"),
        SolveRequest("{frac({1+root2({3})},{2})+\\i*frac({root2({3})-1},{2})}"),
        SolveRequest("{frac({3},{2})-2\\i}"),
        SolveRequest("{frac({3},{4})+\\i}"),
        SolveRequest("{frac({root2({2})},{2})+frac({root2({2})},{2})*\\i}"),
        SolveRequest("{frac({root2({2})},{2})-frac({root2({2})},{2})*\\i}"),
        SolveRequest("{(frac({1},{2}))^(x-5)<=2^x}"),
        SolveRequest("{(frac({\\pi},{2}))^((x-1)^2)<=(frac({2},{\\pi}))^(-5*x+x^2-5)}"),
        SolveRequest("{-2^(x+2)+4^x+3>=0}"),
        SolveRequest("{2^(2*x-4)<=4^(x+5)}"),
        SolveRequest("{2^(2*x-5)>=4^(x+1)}"),
        SolveRequest("{2^(3*x+4)>4^(x-5)}"),
        SolveRequest("{2^x<=0}"),
        SolveRequest("{2^x>-1}"),
        SolveRequest("{2^x>=0}"),
        SolveRequest("{6*10^(-7*x+1)+10^(7*x-1)-5<=0}"),
        SolveRequest("{exp({x})<=0}"),
        SolveRequest("{exp({x})>-1}"),
        SolveRequest("{integralrightdash({5},{0},{1})}"),
        SolveRequest("{integralrightdash({\\e^(x^2)},{0},{1})}"),
        SolveRequest("{integralrightdash({frac({-1},{x})},{x},{-1},{1})}"),
        SolveRequest("{integralrightdash({frac({1},{x})},{-1},{1})}"),
        SolveRequest("{integralrightdash({frac({1},{x})},{1},{2})}"),
        SolveRequest("{integralrightdash({sin({x})},{0},{pi})}"),
        SolveRequest("{integralrightdash({x^2+2*x},{x},{1},{3})}"),
        SolveRequest("{integralrightdash({x^2},{-1},{1})}"),
        SolveRequest("{integralrightdash({x^2},{0},{1})}"),
        SolveRequest("{integralrightdash({x^2},{0},{2})}"),
        SolveRequest("{integralrightdash({x^2},{x},{0},{2})}"),
        SolveRequest("{integralrightdash({x},{0},{2})}"),
        SolveRequest("{integral({frac({(3*x+4)},{(x+x^2+7)^2})},{x})}"),
        SolveRequest("{integral({frac({1},{x^2+4x+13})})}"),
        SolveRequest("{integral({frac({1},{x^2-2})})}"),
        SolveRequest("{integral({frac({(x^2+1)^(frac({1},{2}))},{x^6})},{x})}"),
        SolveRequest("{integral({frac({1},{(x^2+1)^2})})}"),
        SolveRequest("{integral({frac({1},{(x^2+9)^2})},{x})}"),
        SolveRequest("{integral({frac({root2({x^2+25})},{5*x})},{x})}"),
        SolveRequest("{integral({root2({9-x^2})},{x})}"),
        SolveRequest("{integral({root2({x^2+9})},{x})}"),
        SolveRequest("{nderivation_diff({x},{2},{y})+y=sec({x})}"),
        SolveRequest("{nderivation_diff({x},{2},{y})+y=tan({x})}"),
        SolveRequest("{nderivation_diff({x},{2},{y})-2*derivation_diff({x},{y})+y=\\e^x/x}"),
        SolveRequest("{nderivation_diff({x},{2},{y})=1/x}"),
        SolveRequest("{nderivation_diff({x},{3},{y})-6*nderivation_diff({x},{2},{y})+11*derivation_diff({x},{y})-6*y=0}"),
        SolveRequest("{nderivation_diff({x},{4},{y})-5*nderivation_diff({x},{2},{y})+4*y=0}"),
        SolveRequest("{x^2*nderivation_diff({x},{2},{y})+x*derivation_diff({x},{y})+y=0}"),
        SolveRequest("{x^2*nderivation_diff({x},{2},{y})-2*x*derivation_diff({x},{y})+2*y=0}"),
        SolveRequest("{x^2*nderivation_diff({x},{2},{y})-3*x*derivation_diff({x},{y})+4*y=0}"),
        SolveRequest("{frac({1},{cot({x})})=0}"),
        SolveRequest("{frac({1},{tan({x})})=0}"),
        SolveRequest("{frac({1},{tan({x})})=cot({3*x})}"),
        SolveRequest("{root2({3})*sin({x})+cos({x})=3}"),
    )
}
