package org.rustmath.editor.headless

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.model.LocaleDto
import org.rustmath.ui.i18n.EditorText
import org.rustmath.ui.i18n.uiStringsFor

/**
 * Three-sheet (`123`, `ƒ`, `abc`) constant-height mathematical keyboard layouts with
 * locale-aware labels and canonical solver commands.
 */
object MathKeyboardLayouts {
    fun commandFor(keyId: KeyId): EditorCommand = KeyCommands.commandFor(keyId)

    fun rowsFor(tab: KeyboardTab, locale: LocaleDto = LocaleDto.EN, uppercase: Boolean = false): List<KeyRowSpec> =
        when (tab) {
            KeyboardTab.MAIN -> mainRows(locale)
            KeyboardTab.FUNCTIONS -> functionsRows(locale)
            KeyboardTab.ABC -> abcRows(uppercase, locale)
        }

    val mainGrid: List<List<KeySpec>> get() = mainRows(LocaleDto.EN).map { it.keys }
    val functionsGrid: List<List<KeySpec>> get() = functionsRows(LocaleDto.EN).map { it.keys }
    val abcGrid: List<List<KeySpec>> get() = abcRows(false, LocaleDto.EN).map { it.keys }

    fun allSpecs(locale: LocaleDto = LocaleDto.EN): List<KeySpec> =
        (mainRows(locale) + functionsRows(locale) + abcRows(false, locale)).flatMap { it.keys }

    private fun divVariant(locale: LocaleDto): KeyVariant =
        KeyVariant(if (locale == LocaleDto.RU) ":" else "÷", KeyId.DIV_OP, contentDescription = EditorText.DIVISION[locale])

    private fun relationVariants(): List<KeyVariant> = listOf(
        KeyVariant("<", KeyId.LT),
        KeyVariant("≤", KeyId.LE),
        KeyVariant(">", KeyId.GT),
        KeyVariant("≥", KeyId.GE),
        KeyVariant("≠", KeyId.NEQ),
    )

    private fun mainRows(locale: LocaleDto): List<KeyRowSpec> = listOf(
        KeyRowSpec(
            listOf(
                KeySpec(
                    keyId = KeyId.VAR_X,
                    label = "x",
                    flickUp = KeyVariant("y", KeyId.VAR_Y),
                    variants = listOf(
                        KeyVariant("y", KeyId.VAR_Y), KeyVariant("z", KeyId.VAR_Z),
                        KeyVariant("a", KeyId.VAR_A), KeyVariant("b", KeyId.VAR_B),
                        KeyVariant("c", KeyId.VAR_C), KeyVariant("t", KeyId.VAR_T), KeyVariant("n", KeyId.VAR_N),
                    ),
                ),
                KeySpec(KeyId.SQUARE, "□²", flickUp = KeyVariant("□³", KeyId.CUBE), contentDescription = EditorText.SQUARE[locale]),
                KeySpec(KeyId.DIGIT_7, "7", style = KeyStyle.DIGIT),
                KeySpec(KeyId.DIGIT_8, "8", style = KeyStyle.DIGIT),
                KeySpec(KeyId.DIGIT_9, "9", style = KeyStyle.DIGIT),
                KeySpec(
                    keyId = KeyId.FRACTION,
                    label = "▭/▭",
                    flickUp = divVariant(locale),
                    variants = listOf(
                        KeyVariant("□▭/▭", KeyId.MIXED_FRACTION, contentDescription = EditorText.MIXED_FRACTION[locale]),
                        divVariant(locale),
                    ),
                    style = KeyStyle.OPERATOR,
                    contentDescription = EditorText.FRACTION[locale],
                ),
            ),
        ),
        KeyRowSpec(
            listOf(
                KeySpec(KeyId.LPAREN, "(", contentDescription = EditorText.OPEN[locale]),
                KeySpec(KeyId.POWER, "□ⁿ", flickUp = KeyVariant("□⁻¹", KeyId.RECIPROCAL), contentDescription = EditorText.POWER[locale]),
                KeySpec(KeyId.DIGIT_4, "4", style = KeyStyle.DIGIT),
                KeySpec(KeyId.DIGIT_5, "5", style = KeyStyle.DIGIT),
                KeySpec(KeyId.DIGIT_6, "6", style = KeyStyle.DIGIT),
                KeySpec(KeyId.MUL, "×", style = KeyStyle.OPERATOR, contentDescription = EditorText.MULTIPLY[locale]),
            ),
        ),
        KeyRowSpec(
            listOf(
                KeySpec(KeyId.RPAREN, ")", contentDescription = EditorText.CLOSE[locale]),
                KeySpec(
                    keyId = KeyId.SQRT,
                    label = "√",
                    flickUp = KeyVariant("∛", KeyId.CUBE_ROOT),
                    variants = listOf(KeyVariant("∛", KeyId.CUBE_ROOT), KeyVariant("ⁿ√", KeyId.NTH_ROOT)),
                    contentDescription = EditorText.SQRT[locale],
                ),
                KeySpec(KeyId.DIGIT_1, "1", style = KeyStyle.DIGIT),
                KeySpec(KeyId.DIGIT_2, "2", style = KeyStyle.DIGIT),
                KeySpec(KeyId.DIGIT_3, "3", style = KeyStyle.DIGIT),
                KeySpec(KeyId.SUB, "−", style = KeyStyle.OPERATOR, contentDescription = EditorText.MINUS[locale]),
            ),
        ),
        KeyRowSpec(
            listOf(
                KeySpec(
                    keyId = KeyId.CONST_PI,
                    label = "π",
                    flickUp = KeyVariant("e", KeyId.CONST_E),
                    variants = listOf(
                        KeyVariant("e", KeyId.CONST_E),
                        KeyVariant("i", KeyId.CONST_I),
                        KeyVariant("∞", KeyId.CONST_INF),
                    ),
                    contentDescription = EditorText.PI[locale],
                ),
                KeySpec(KeyId.ABS, "|□|", contentDescription = EditorText.ABS[locale]),
                KeySpec(KeyId.DIGIT_0, "0", style = KeyStyle.DIGIT),
                KeySpec(
                    KeyId.DECIMAL,
                    ".",
                    flickUp = KeyVariant(",", KeyId.COMMA),
                    variants = listOf(KeyVariant(",", KeyId.COMMA), KeyVariant("%", KeyId.PERCENT, contentDescription = EditorText.PERCENT[locale])),
                    style = KeyStyle.DIGIT,
                    contentDescription = EditorText.DECIMAL[locale],
                ),
                KeySpec(KeyId.EQ, "=", flickUp = KeyVariant("≤", KeyId.LE), variants = relationVariants(), style = KeyStyle.OPERATOR, contentDescription = EditorText.EQUALS[locale]),
                KeySpec(KeyId.ADD, "+", style = KeyStyle.OPERATOR, contentDescription = EditorText.PLUS[locale]),
            ),
        ),
    )

    private fun functionsRows(locale: LocaleDto): List<KeyRowSpec> {
        val ru = locale == LocaleDto.RU
        val asinLbl = if (ru) "arcsin" else "sin⁻¹"
        val acosLbl = if (ru) "arccos" else "cos⁻¹"
        val tanLbl = if (ru) "tg" else "tan"
        val atanLbl = if (ru) "arctg" else "tan⁻¹"
        val cotLbl = if (ru) "ctg" else "cot"
        val acotLbl = if (ru) "arcctg" else "cot⁻¹"
        val log10Lbl = if (ru) "lg" else "log₁₀"
        val combLbl = if (ru) "Cₙᵏ" else "nCk"
        val permLbl = if (ru) "Aₙᵏ" else "nPk"
        val sysLbl = EditorText.SYSTEM[locale]

        return listOf(
            KeyRowSpec(
                listOf(
                    KeySpec(KeyId.SIN, "sin", KeyVariant(asinLbl, KeyId.ASIN), listOf(KeyVariant(asinLbl, KeyId.ASIN), KeyVariant("sinh", KeyId.SINH))),
                    KeySpec(KeyId.COS, "cos", KeyVariant(acosLbl, KeyId.ACOS), listOf(KeyVariant(acosLbl, KeyId.ACOS), KeyVariant("cosh", KeyId.COSH))),
                    KeySpec(KeyId.TAN, tanLbl, KeyVariant(atanLbl, KeyId.ATAN), listOf(KeyVariant(atanLbl, KeyId.ATAN), KeyVariant("tanh", KeyId.TANH))),
                    KeySpec(
                        KeyId.COT, cotLbl, KeyVariant(acotLbl, KeyId.ACOT),
                        listOf(KeyVariant(acotLbl, KeyId.ACOT), KeyVariant("sec", KeyId.SEC), KeyVariant("csc", KeyId.CSC)),
                    ),
                    KeySpec(KeyId.LN, "ln", KeyVariant("eˣ", KeyId.EXP_E)),
                    KeySpec(
                        keyId = KeyId.MIXED_FRACTION,
                        label = "□▭/▭",
                        flickUp = KeyVariant("▭/▭", KeyId.FRACTION, contentDescription = EditorText.FRACTION[locale]),
                        variants = listOf(
                            KeyVariant("▭/▭", KeyId.FRACTION, contentDescription = EditorText.FRACTION[locale]),
                            divVariant(locale),
                        ),
                        style = KeyStyle.OPERATOR,
                        contentDescription = EditorText.MIXED_FRACTION[locale],
                    ),
                ),
            ),
            KeyRowSpec(
                listOf(
                    KeySpec(KeyId.LOG10, log10Lbl, KeyVariant("log₂", KeyId.LOG2)),
                    KeySpec(KeyId.LOG_BASE, "logₐ"),
                    KeySpec(KeyId.NTH_ROOT, "ⁿ√", KeyVariant("∛", KeyId.CUBE_ROOT)),
                    KeySpec(
                        KeyId.FACTORIAL,
                        "!",
                        KeyVariant(combLbl, KeyId.CHOOSE),
                        listOf(
                            KeyVariant(combLbl, KeyId.CHOOSE),
                            KeyVariant(permLbl, KeyId.PERMUTATION),
                            KeyVariant(EditorText.GCD[locale], KeyId.GCD),
                            KeyVariant(EditorText.LCM[locale], KeyId.LCM),
                            KeyVariant("mod", KeyId.MOD),
                            KeyVariant(EditorText.FACTOR[locale], KeyId.PRIME_FACTOR),
                        ),
                    ),
                    KeySpec(
                        KeyId.DEGREE,
                        "°",
                        flickUp = KeyVariant("%", KeyId.PERCENT, contentDescription = EditorText.PERCENT[locale]),
                        contentDescription = EditorText.DEGREES[locale],
                    ),
                    KeySpec(KeyId.MUL, "×", style = KeyStyle.OPERATOR, contentDescription = EditorText.MULTIPLY[locale]),
                ),
            ),
            KeyRowSpec(
                listOf(
                    KeySpec(KeyId.LT, "<", KeyVariant("≤", KeyId.LE)),
                    KeySpec(KeyId.GT, ">", KeyVariant("≥", KeyId.GE)),
                    KeySpec(KeyId.NEQ, "≠"),
                    KeySpec(
                        KeyId.CONST_I, "i", KeyVariant("Re", KeyId.REAL_PART),
                        listOf(KeyVariant("Re", KeyId.REAL_PART), KeyVariant("Im", KeyId.IMAG_PART), KeyVariant("conj", KeyId.CONJUGATE)),
                    ),
                    KeySpec(
                        KeyId.SYSTEM_2, sysLbl, KeyVariant("{3×3", KeyId.SYSTEM_3),
                        listOf(KeyVariant("{2×2", KeyId.SYSTEM_2), KeyVariant("{3×3", KeyId.SYSTEM_3)),
                    ),
                    KeySpec(KeyId.SUB, "−", style = KeyStyle.OPERATOR, contentDescription = EditorText.MINUS[locale]),
                ),
            ),
            KeyRowSpec(
                listOf(
                    KeySpec(KeyId.LIMIT, "lim", KeyVariant("lim⁺", KeyId.LIMIT_RIGHT), listOf(KeyVariant("lim⁺", KeyId.LIMIT_RIGHT), KeyVariant("lim⁻", KeyId.LIMIT_LEFT))),
                    KeySpec(
                        KeyId.DERIV, "d/dx", KeyVariant("′", KeyId.PRIME),
                        listOf(KeyVariant("′", KeyId.PRIME), KeyVariant("″", KeyId.DOUBLE_PRIME), KeyVariant("dⁿ", KeyId.NTH_DERIV)),
                    ),
                    KeySpec(KeyId.INTEGRAL, "∫", KeyVariant("∫ₐᵇ", KeyId.INTEGRAL_DEF)),
                    KeySpec(
                        KeyId.SIGMA,
                        "Σ",
                        flickUp = KeyVariant(EditorText.TAYLOR[locale], KeyId.TAYLOR),
                        variants = listOf(KeyVariant(EditorText.TAYLOR[locale], KeyId.TAYLOR)),
                        contentDescription = EditorText.SUM[locale],
                    ),
                    KeySpec(
                        KeyId.MATRIX_2X2,
                        "[□]",
                        KeyVariant("det", KeyId.DET),
                        listOf(
                            KeyVariant("det", KeyId.DET), KeyVariant("LU", KeyId.LU),
                            KeyVariant("a·b", KeyId.DOT_PRODUCT, contentDescription = EditorText.DOT[locale]),
                            KeyVariant("a×b", KeyId.CROSS_PRODUCT, contentDescription = EditorText.CROSS[locale]),
                        ),
                        contentDescription = EditorText.MATRIX[locale],
                    ),
                    KeySpec(KeyId.ADD, "+", style = KeyStyle.OPERATOR, contentDescription = EditorText.PLUS[locale]),
                ),
            ),
        )
    }

    private fun abcRows(uppercase: Boolean, locale: LocaleDto): List<KeyRowSpec> {
        fun letter(ch: String, greek: String? = null): KeySpec {
            val shown = if (uppercase) ch.uppercase() else ch
            val flick = greek?.let { g ->
                if (g == "π") {
                    KeyVariant(g, KeyId.CONST_PI, contentDescription = EditorText.PI[locale])
                } else {
                    KeyVariant(g, KeyId.VAR_CUSTOM, customCommand = EditorCommand.InsertVariable(g), contentDescription = g)
                }
            }
            return KeySpec(
                keyId = KeyId.VAR_CUSTOM,
                label = shown,
                flickUp = flick,
                style = KeyStyle.DIGIT,
                customCommand = EditorCommand.InsertVariable(shown),
                contentDescription = shown,
            )
        }

        return listOf(
            KeyRowSpec(
                listOf(
                    letter("q"), letter("w", "ω"), letter("e"), letter("r"), letter("t", "θ"),
                    letter("y"), letter("u"), letter("i"), letter("o"), letter("p", "π"),
                ),
            ),
            KeyRowSpec(
                keys = listOf(
                    letter("a", "α"), letter("s", "σ"), letter("d", "δ"), letter("f", "φ"),
                    letter("g", "γ"), letter("h"), letter("j"), letter("k"), letter("l", "λ"),
                ),
                horizontalPadWeight = 0.5f,
            ),
            KeyRowSpec(
                keys = listOf(
                    letter("z"), letter("x"), letter("c"), letter("v"),
                    letter("b", "β"), letter("n"), letter("m", "μ"),
                ),
                horizontalPadWeight = 1.5f,
            ),
            KeyRowSpec(
                listOf(
                    KeySpec(KeyId.SHIFT, "⇧", style = KeyStyle.ACTION, autoReturnSheet = false, contentDescription = uiStringsFor(locale).shiftLabel),
                    KeySpec(KeyId.PRIME, "′", flickUp = KeyVariant("″", KeyId.DOUBLE_PRIME), contentDescription = EditorText.PRIME[locale]),
                    KeySpec(KeyId.SUBSCRIPT, "_", contentDescription = EditorText.SUBSCRIPT[locale]),
                    KeySpec(KeyId.LPAREN, "(", contentDescription = EditorText.OPEN[locale]),
                    KeySpec(KeyId.RPAREN, ")", contentDescription = EditorText.CLOSE[locale]),
                    KeySpec(KeyId.EQ, "=", KeyVariant("≤", KeyId.LE), relationVariants(), style = KeyStyle.OPERATOR, contentDescription = EditorText.EQUALS[locale]),
                ),
            ),
        )
    }
}
