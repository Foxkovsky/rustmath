package org.rustmath.ui.screens.steps

import org.rustmath.model.AlternativeDto
import org.rustmath.model.AtomKindDto
import org.rustmath.model.DiffRoleDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.RelOpDto
import org.rustmath.model.SolveResponse
import org.rustmath.model.StepCardDto
import org.rustmath.model.StepDetailDto
import org.rustmath.model.SubProofDto
import org.rustmath.model.TextSpanDto
import org.rustmath.model.VerifySummaryDto

internal fun sym(name: String, diff: DiffRoleDto? = null) =
    DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, name), diff)

internal fun num(text: String, diff: DiffRoleDto? = null) =
    DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, text), diff)

internal fun eq(left: DisplayNodeDto, right: DisplayNodeDto) =
    DisplayNodeDto(DisplayNodeKindDto.Rel(RelOpDto.EQ, left, right))

internal fun syntheticMultiMethodResponse(): SolveResponse {
    val xSq = DisplayNodeDto(DisplayNodeKindDto.Pow(sym("x"), num("2")))
    fun negMul(k: String, diff: DiffRoleDto?) = DisplayNodeDto(
        DisplayNodeKindDto.Unary(
            org.rustmath.model.UnaryOpDto.NEG,
            DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(num(k), sym("x")))),
        ),
        diff,
    )
    fun parenFactor(k: String, diff: DiffRoleDto?) = DisplayNodeDto(
        DisplayNodeKindDto.Delimited(
            org.rustmath.model.DelimKindDto.PAREN,
            DisplayNodeDto(
                DisplayNodeKindDto.Add(
                    listOf(sym("x"), DisplayNodeDto(DisplayNodeKindDto.Unary(org.rustmath.model.UnaryOpDto.NEG, num(k)))),
                ),
            ),
        ),
        diff,
    )
    val step0Before = eq(DisplayNodeDto(DisplayNodeKindDto.Add(listOf(xSq, negMul("5", DiffRoleDto.CANCELLED), num("6")))), num("0"))
    val step0Mid = eq(
        DisplayNodeDto(DisplayNodeKindDto.Add(listOf(xSq, negMul("3", DiffRoleDto.ADDED), negMul("2", DiffRoleDto.ADDED), num("6")))),
        num("0"),
    )
    val step0After = eq(
        DisplayNodeDto(DisplayNodeKindDto.Mul(listOf(parenFactor("3", DiffRoleDto.ADDED), parenFactor("2", DiffRoleDto.ADDED)))),
        num("0"),
    )
    return SolveResponse(
        ok = true,
        problem = "x^2 - 5x + 6 = 0",
        methodId = "factoring",
        methodLabel = "Factoring",
        answer = "x = 2, x = 3",
        answerSpans = listOf(
            TextSpanDto.Math(eq(sym("x"), num("2"))),
            TextSpanDto.Text(", "),
            TextSpanDto.Math(eq(sym("x"), num("3"))),
        ),
        alternativeForms = listOf("{2, 3}"),
        domain = "x ∈ ℝ",
        verified = true,
        confidence = "proved",
        confidenceLabel = "Proved",
        verify = VerifySummaryDto(passed = true, stepCount = 2, overallConfidence = "proved"),
        steps = listOf(
            StepCardDto(
                index = 0,
                text = "Factor the quadratic expression",
                before = "x^2 - 5x + 6 = 0",
                after = "(x - 3)(x - 2) = 0",
                beforeDisplay = step0Before,
                afterDisplay = step0After,
                whyId = "quad_factor",
                detail = StepDetailDto.SubProof(
                    SubProofDto(
                        problemDisplay = step0Before,
                        methodLabel = "Factor by grouping",
                        steps = listOf(StepCardDto(0, text = "Find two numbers with product 6 and sum -5", afterDisplay = step0Mid)),
                    ),
                ),
                substeps = listOf(
                    StepCardDto(0, text = "Write −5x as a difference", beforeDisplay = step0Before, afterDisplay = step0Mid),
                    StepCardDto(1, text = "Factor out the common binomial", beforeDisplay = step0Mid, afterDisplay = step0After),
                ),
            ),
            StepCardDto(
                index = 1,
                text = "Set each factor equal to zero",
                before = "(x - 3)(x - 2) = 0",
                after = "x = 2, x = 3",
                beforeDisplay = step0After,
                afterDisplay = eq(sym("x"), num("2")),
            ),
        ),
        alternatives = listOf(
            AlternativeDto(methodId = "quadratic_formula", methodLabel = "Quadratic formula", answer = "x = 2, x = 3", verified = true),
        ),
    )
}
