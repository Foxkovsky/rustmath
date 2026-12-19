package org.rustmath.audit

import org.rustmath.export.LatexDisplayFormatter
import org.rustmath.model.CalcLineDto
import org.rustmath.model.CaseItemDto
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.EndpointDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.TheoryCardDto
import org.rustmath.ui.screens.hasSubstantiveWhy
import org.rustmath.ui.screens.resolveTheory
import org.rustmath.ui.screens.steps.InlineStepFigure
import org.rustmath.ui.screens.steps.StepDrilldownTarget
import org.rustmath.ui.screens.steps.StepSlide
import org.rustmath.ui.screens.steps.StepSpineMapper
import org.rustmath.ui.screens.steps.buildMethodOptions

/**
 * Generates a deterministic, faithful Markdown transcript of the exact data projected onto
 * [org.rustmath.ui.screens.StepsScreen] via [StepSpineMapper], [resolveTheory], and [buildMethodOptions].
 */
object StepsScreenDumper {
    fun dumpMarkdown(
        response: SolveResponse,
        locale: LocaleDto,
        actionLabel: String,
        inputProtocol: String,
        lints: List<LintFinding> = StepsAutoLinter.lint(response, locale),
    ): String = buildString {
        appendLine("# StepsScreen Transcript")
        val localeLabel = if (locale == LocaleDto.EN || locale == LocaleDto.RU) locale.name else locale.tag
        appendLine("- **Locale**: `$localeLabel`")
        appendLine("- **Action**: `$actionLabel`")
        appendLine("- **Input Protocol**: `$inputProtocol`")
        appendLine("- **OK**: `${response.ok}`")
        if (!response.ok) {
            appendLine("## Error State")
            appendLine("- **Code**: `${response.error?.code}`")
            appendLine("- **Message**: ${response.error?.message.orEmpty()}")
            appendLine("- **Detail**: `${response.error?.detail.orEmpty()}`")
            if (response.availableActions.isNotEmpty()) {
                appendLine("- **Available Actions**: ${response.availableActions.joinToString(", ") { "${it.id}('${it.label}', active=${it.active})" }}")
            }
            appendLintSection(lints)
            return@buildString
        }

        val methods = buildMethodOptions(response)
        val active = methods.first()
        val rows = StepSpineMapper.buildRows(active.steps, response.theoryCards)

        appendLine("- **Active Method**: `${active.methodId}` (${active.label})")
        appendLine("- **Available Methods (${methods.size})**: ${methods.joinToString(", ") { "`${it.methodId}` (${it.label}, ${it.steps.size} steps)" }}")
        if (response.availableActions.isNotEmpty()) {
            appendLine("- **Available Actions**: ${response.availableActions.joinToString(", ") { "${it.id}('${it.label}', active=${it.active})" }}")
        }
        appendLine()

        appendLine("## Vertical Spine (Collapsed Overview)")
        rows.forEachIndexed { idx, row ->
            val formula = row.collapsedDisplay?.let { formatWithDiffs(it, locale) } ?: row.collapsedText
            if (formula.isBlank() && row.collapsedSummarySpans.isNotEmpty()) {
                appendLine("${idx + 1}. ${formatSpansTagged(row.collapsedSummarySpans, locale)}")
            } else {
                val summary = if (row.collapsedSummarySpans.isNotEmpty()) " | Summary: ${formatSpansTagged(row.collapsedSummarySpans, locale)}" else ""
                appendLine("${idx + 1}. `$formula`$summary")
            }
        }
        appendLine()

        appendLine("## Expanded Walkthrough")
        rows.forEachIndexed { rIdx, row ->
            appendLine("### Step ${rIdx + 1} (`${row.step.ruleId}`, kind=`${row.step.kind}`)")
            row.slides.forEachIndexed { sIdx, slide ->
                if (row.slides.size > 1) appendLine("#### Slide ${sIdx + 1}/${row.slides.size}")
                appendSlide(slide, response.theoryCards, locale)
            }
            appendLine()
        }

        if (active.structuredSections.isNotEmpty()) {
            appendLine("## Structured Property Sections")
            active.structuredSections.forEach { sec ->
                appendLine("### ${sec.title} (`${sec.id}`)")
                sec.rows.forEach { r ->
                    appendLine("- **${r.label}**: ${formatSpansTagged(r.valueSpans, locale)}")
                }
            }
            appendLine()
        }

        if (active.branches.isNotEmpty()) {
            appendLine("## Conditional Branches (${active.branches.size})")
            active.branches.forEachIndexed { idx, br ->
                appendLine("- **Branch ${idx + 1}** when ${formatSpansTagged(br.conditionSpans, locale)} -> ${formatSpansTagged(br.answerSpans, locale)} (domain: ${formatSpansTagged(br.domainSpans, locale).ifBlank { br.domain }}, steps=${br.steps.size})")
            }
            appendLine()
        }

        appendLine("## Solution Footer")
        appendLine("- **Answer**: ${formatSpansTagged(active.answerSpans, locale).ifBlank { "`${active.answer}`" }}")
        if (active.alternativeFormSpans.isNotEmpty()) {
            appendLine("- **Alternative Forms**: ${active.alternativeFormSpans.joinToString(" ; ") { formatSpansTagged(it, locale) }}")
        } else if (active.alternativeForms.isNotEmpty()) {
            appendLine("- **Alternative Forms**: ${active.alternativeForms.joinToString(" ; ")}")
        }
        val domRendered = formatSpansTagged(active.domainSpans, locale).ifBlank { active.domain.ifBlank { response.domain } }
        if (domRendered.isNotBlank()) appendLine("- **Domain**: $domRendered")
        appendLine("- **Verification**: passed=`${response.verify.passed}`, confidence=`${active.confidence.ifBlank { response.verify.overallConfidence }}` (${active.confidenceLabel.ifBlank { response.verify.confidenceLabel }}), steps=`${response.verify.stepCount}`")

        response.plot?.let { plot ->
            appendLine()
            appendLine("## Plot Summary")
            appendLine("- **Kind**: `${plot.kind}`, title=`${plot.title}`, equalAspect=`${plot.equalAspect}`")
            appendLine("- **Viewport**: x=[${plot.xMin}, ${plot.xMax}], y=[${plot.yMin}, ${plot.yMax}]")
            appendLine("- **Segments**: ${plot.segments.size}, **Markers**: ${plot.markers.size}, **Shaded**: ${plot.shaded.size}, **Vectors**: ${plot.vectors.size}, **Circles**: ${plot.circles.size}")
        }

        appendLintSection(lints)
    }

    private fun StringBuilder.appendSlide(slide: StepSlide, theoryCards: Map<String, TheoryCardDto>, locale: LocaleDto) {
        val beforeStr = slide.beforeDisplay?.let { formatWithDiffs(it, locale) } ?: "[FALLBACK_TEXT: ${slide.beforeText}]"
        val afterStr = slide.afterDisplay?.let { formatWithDiffs(it, locale) } ?: "[FALLBACK_TEXT: ${slide.afterText}]"
        appendLine("- **Before**: `$beforeStr`")
        val desc = if (slide.descriptionSpans.isNotEmpty()) formatSpansTagged(slide.descriptionSpans, locale) else "[RAW_TEXT: ${slide.descriptionText}]"
        appendLine("- **Description**: $desc")
        if (slide.summarySpans.isNotEmpty()) {
            appendLine("- **Summary**: ${formatSpansTagged(slide.summarySpans, locale)}")
        }
        slide.inlineFigure?.let { appendInlineFigure(it, locale) }
        appendLine("- **After**: `$afterStr`")

        val whyStep = slide.whyStep
        if (whyStep != null && hasSubstantiveWhy(whyStep, theoryCards)) {
            val theory = resolveTheory(whyStep, theoryCards)
            appendLine("- **Why?**: [WHY: visible] rule=`${theory?.ruleId ?: whyStep.ruleId}`")
            if (theory != null) {
                val exp = if (theory.explanationSpans.isNotEmpty()) formatSpansTagged(theory.explanationSpans, locale) else "[TEXT: ${theory.explanation}]"
                val form = if (theory.formulaSpans.isNotEmpty()) formatSpansTagged(theory.formulaSpans, locale) else "[RAW_FORMULA: ${theory.formula}]"
                appendLine("  - Explanation: $exp")
                if (theory.formulaSpans.isNotEmpty() || theory.formula.isNotBlank()) appendLine("  - Formula: $form")
                val exBefore = theory.exampleBeforeDisplay?.let { LatexDisplayFormatter.node(it, locale) } ?: theory.exampleBefore
                val exAfter = if (theory.exampleAfterSpans.isNotEmpty()) formatSpansTagged(theory.exampleAfterSpans, locale)
                else theory.exampleAfterDisplay?.let { LatexDisplayFormatter.node(it, locale) } ?: theory.exampleAfter
                if (exBefore.isNotBlank() || exAfter.isNotBlank()) {
                    appendLine("  - Example: `$exBefore` -> $exAfter")
                }
            }
        } else {
            appendLine("- **Why?**: [WHY: hidden]")
        }

        when (val dd = slide.drilldown) {
            null -> appendLine("- **Explain how**: [DRILLDOWN: none]")
            is StepDrilldownTarget.SubProofTarget -> {
                appendLine("- **Explain how**: [DRILLDOWN: SubProof] (${dd.proof.methodLabel}, ${dd.proof.steps.size} steps)")
                appendSubProof(dd.proof, indent = "  ", locale = locale)
            }
            is StepDrilldownTarget.CaseSplitTarget -> {
                appendLine("- **Explain how**: [DRILLDOWN: CaseSplit] (connector=${dd.detail.connector}, items=${dd.detail.items.size})")
                dd.detail.items.forEachIndexed { i, item -> appendCaseItem(item, i + 1, "  ", locale) }
            }
            is StepDrilldownTarget.CalculationsTarget -> {
                appendLine("- **Explain how**: [DRILLDOWN: Calculations] (${dd.lines.size} lines)")
                dd.lines.forEach { appendLine("  - `${formatCalcLine(it, locale)}`") }
            }
            is StepDrilldownTarget.NestedStepsTarget -> {
                appendLine("- **Explain how**: [DRILLDOWN: NestedSteps] (${dd.steps.size} steps)")
                dd.steps.forEachIndexed { i, st ->
                    appendLine("  - ${i + 1}. ${formatSpansTagged(st.titleSpans, locale).ifBlank { st.text }}: `${st.beforeDisplay?.let { LatexDisplayFormatter.node(it, locale) } ?: st.before}` -> `${st.afterDisplay?.let { LatexDisplayFormatter.node(it, locale) } ?: st.after}`")
                }
            }
        }
    }

    private fun StringBuilder.appendInlineFigure(fig: InlineStepFigure, locale: LocaleDto) {
        when (fig) {
            is InlineStepFigure.Calculations -> {
                appendLine("- **InlineFigure (Calculations)**:")
                fig.lines.forEach { appendLine("  - `${formatCalcLine(it, locale)}`") }
            }
            is InlineStepFigure.DomainGuards -> {
                appendLine("- **InlineFigure (DomainGuards)**:")
                fig.items.forEach { g ->
                    val simp = when (g.simplified.size) {
                        0 -> ""
                        1 -> " => " + LatexDisplayFormatter.node(g.simplified.single(), locale)
                        else -> g.simplified.joinToString(" \\land ", " \\iff (", ")") {
                            LatexDisplayFormatter.node(it, locale)
                        }
                    }
                    appendLine("  - `${LatexDisplayFormatter.node(g.constraint, locale)}$simp`")
                }
            }
            is InlineStepFigure.RootChecks -> {
                appendLine("- **InlineFigure (RootChecks)**:")
                fig.checks.forEach { rc ->
                    val lhs = rc.lhsEval?.let { LatexDisplayFormatter.node(it, locale) }.orEmpty()
                    val rhs = rc.rhsEval?.let { LatexDisplayFormatter.node(it, locale) }.orEmpty()
                    appendLine("  - candidate=`${LatexDisplayFormatter.node(rc.candidate, locale)}`, verdict=`${rc.verdict}`, lhs=`$lhs`, rhs=`$rhs`")
                }
            }
            is InlineStepFigure.SignChart -> {
                appendLine("- **InlineFigure (SignChart var=`${fig.chart.variable}`)**:")
                val pts = fig.chart.points.joinToString(", ") { "${LatexDisplayFormatter.node(it.value, locale)}(pole=${it.isPole},inc=${it.included})" }
                appendLine("  - points: [$pts]")
                fig.chart.intervals.forEach { iv ->
                    appendLine("  - (${formatEndpoint(iv.lower, locale)}, ${formatEndpoint(iv.upper, locale)}): sign=${iv.sign}, selected=${iv.selected}")
                }
            }
        }
    }

    private fun StringBuilder.appendSubProof(proof: SubProofDto, indent: String, locale: LocaleDto) {
        appendLine("${indent}- problem: `${LatexDisplayFormatter.node(proof.problemDisplay, locale)}`")
        proof.steps.forEachIndexed { idx, st ->
            val desc = formatSpansTagged(st.titleSpans, locale).ifBlank { st.text }
            appendLine("${indent}- ${idx + 1}. $desc (`${st.beforeDisplay?.let { LatexDisplayFormatter.node(it, locale) } ?: st.before}` -> `${st.afterDisplay?.let { LatexDisplayFormatter.node(it, locale) } ?: st.after}`)")
        }
        appendLine("${indent}- answer: ${formatSpansTagged(proof.answerSpans, locale)}")
    }

    private fun StringBuilder.appendCaseItem(item: CaseItemDto, num: Int, indent: String, locale: LocaleDto) {
        when (item) {
            is CaseItemDto.Branch -> {
                val guardLabel = item.guard?.let { " (`${LatexDisplayFormatter.node(it, locale)}`)" }.orEmpty()
                appendLine("${indent}- Case $num$guardLabel:")
                appendSubProof(item.subproof, "$indent  ", locale)
            }
            is CaseItemDto.Group -> {
                appendLine("${indent}- Group $num (${formatSpansTagged(item.guard, locale)}):")
                item.children.forEachIndexed { idx, child -> appendCaseItem(child, idx + 1, "$indent  ", locale) }
            }
            is CaseItemDto.ConditionalLeaf -> appendLine("${indent}- Leaf $num -> branch #${item.branchIndex + 1}")
        }
    }

    private fun StringBuilder.appendLintSection(lints: List<LintFinding>) {
        appendLine()
        appendLine("## Auto-Lint Report (${lints.size} findings)")
        if (lints.isEmpty()) {
            appendLine("- CLEAN (0 warnings)")
        } else {
            lints.forEach { f ->
                appendLine("- `[${f.severity}] ${f.code}` @ `${f.location}`: ${f.message}")
            }
        }
    }

    private fun formatCalcLine(line: CalcLineDto, locale: LocaleDto): String {
        val parts = mutableListOf<String>()
        line.lhs?.let { parts.add(LatexDisplayFormatter.node(it, locale)) }
        line.formula?.let { parts.add(LatexDisplayFormatter.node(it, locale)) }
        line.chain.forEach { parts.add(LatexDisplayFormatter.node(it, locale)) }
        val base = parts.joinToString(" = ")
        val indetLabel = if (locale == LocaleDto.RU) "неопределённость" else "indeterminate"
        return if (line.indeterminate != null) "$base [$indetLabel: ${line.indeterminate}]" else base
    }

    private fun formatEndpoint(ep: EndpointDto, locale: LocaleDto): String = when (ep) {
        is EndpointDto.Finite -> "${LatexDisplayFormatter.node(ep.value, locale)}${if (ep.inclusive) "]" else ")"}"
        EndpointDto.NegInf -> "-inf"
        EndpointDto.PosInf -> "+inf"
    }

    private fun formatSpansTagged(spans: List<TextSpanDto>, locale: LocaleDto): String = spans.joinToString("") { span ->
        when (span) {
            is TextSpanDto.Text -> "[TEXT:${span.text}]"
            is TextSpanDto.Math -> "[MATH:${formatWithDiffs(span.display, locale)}]"
        }
    }

    private fun formatWithDiffs(node: DisplayNodeDto, locale: LocaleDto): String {
        val base = LatexDisplayFormatter.node(node, locale)
        val roles = collectDiffRoles(node)
        return if (roles.isEmpty()) base else "$base {DIFF:${roles.joinToString(",")}}"
    }

    private fun collectDiffRoles(node: DisplayNodeDto): Set<String> {
        val roles = linkedSetOf<String>()
        fun walk(n: DisplayNodeDto) {
            n.diff?.let { roles.add(it.name.lowercase()) }
            when (val k = n.node) {
                is DisplayNodeKindDto.Atom -> Unit
                is DisplayNodeKindDto.Sub -> { walk(k.base); walk(k.index) }
                is DisplayNodeKindDto.Unary -> walk(k.arg)
                is DisplayNodeKindDto.PlusMinus -> { walk(k.left); walk(k.right) }
                is DisplayNodeKindDto.Add -> k.terms.forEach(::walk)
                is DisplayNodeKindDto.Mul -> k.factors.forEach(::walk)
                is DisplayNodeKindDto.Frac -> { walk(k.num); walk(k.den) }
                is DisplayNodeKindDto.Mixed -> { walk(k.whole); walk(k.num); walk(k.den) }
                is DisplayNodeKindDto.Pow -> { walk(k.base); walk(k.exp) }
                is DisplayNodeKindDto.Root -> { k.degree?.let(::walk); walk(k.radicand) }
                is DisplayNodeKindDto.Delimited -> walk(k.inner)
                is DisplayNodeKindDto.Func -> { k.base?.let(::walk); k.exp?.let(::walk); k.args.forEach(::walk) }
                is DisplayNodeKindDto.Deriv -> walk(k.body)
                is DisplayNodeKindDto.Prime -> walk(k.base)
                is DisplayNodeKindDto.Limit -> { walk(k.point); walk(k.body) }
                is DisplayNodeKindDto.Integral -> { k.lower?.let(::walk); k.upper?.let(::walk); walk(k.body) }
                is DisplayNodeKindDto.EvalBar -> { walk(k.body); walk(k.lower); walk(k.upper) }
                is DisplayNodeKindDto.Sigma -> { walk(k.lower); walk(k.upper); walk(k.body) }
                is DisplayNodeKindDto.Matrix -> k.rows.flatten().forEach(::walk)
                is DisplayNodeKindDto.Stack -> k.rows.forEach(::walk)
                is DisplayNodeKindDto.IntervalSet -> Unit
                is DisplayNodeKindDto.Binom -> { walk(k.n); walk(k.r) }
                is DisplayNodeKindDto.Rel -> { walk(k.left); walk(k.right) }
            }
        }
        walk(node)
        return roles
    }
}
