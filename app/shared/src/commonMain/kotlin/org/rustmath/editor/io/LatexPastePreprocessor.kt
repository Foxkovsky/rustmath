package org.rustmath.editor.io

/**
 * Normalizes textbook and web LaTeX snippets (delimiters, environments, absolute bars,
 * mixed fractions, commands, and regional separators) before [TextToAstParser] parses them.
 */
internal object LatexPastePreprocessor {
    fun preprocess(raw: String): String {
        var s = stripMathDelimiters(raw.trim())
        if (s.isEmpty()) return s
        s = normalizeEnvironments(s)
        s = stripLayoutMacros(s)
        s = normalizeAbsoluteBars(s)
        s = LatexOperatorNormalizer.normalize(s)
        s = normalizeMixedFractions(s)
        s = normalizeLatexCommands(s)
        s = normalizeRegionalSeparators(s)
        return s.trim()
    }

    private fun stripMathDelimiters(input: String): String {
        var s = input
        while (true) {
            val next = when {
                s.startsWith("$$") && s.endsWith("$$") && s.length >= 4 -> s.substring(2, s.length - 2).trim()
                s.startsWith("$") && s.endsWith("$") && s.length >= 2 && s.indexOf('$', 1) == s.lastIndex ->
                    s.substring(1, s.length - 1).trim()
                s.startsWith("\\[") && s.endsWith("\\]") && s.length >= 4 -> s.substring(2, s.length - 2).trim()
                s.startsWith("\\(") && s.endsWith("\\)") && s.length >= 4 -> s.substring(2, s.length - 2).trim()
                else -> break
            }
            s = next
        }
        return s
    }

    private fun stripLayoutMacros(input: String): String {
        var s = input
            .replace("\\dfrac", "\\frac")
            .replace("\\tfrac", "\\frac")
            .replace("\\cfrac", "\\frac")
            .replace("\\mathrm{d}", "d")
            .replace("\\text{d}", "d")
            .replace("\\operatorname{", "\\opwrap{")
        s = OPWRAP_REGEX.replace(s) { m -> m.groupValues[1].trim() }
        s = DEGREE_CMD_REGEX.replace(s, "°")
        s = LAYOUT_MACRO_REGEX.replace(s, " ")
        s = SPACING_CMD_REGEX.replace(s, " ")
        return s
    }

    private fun normalizeEnvironments(input: String): String {
        if (!input.contains("\\begin{")) return input
        var s = input
        while (true) {
            val start = s.indexOf("\\begin{")
            if (start < 0) break
            val nameEnd = s.indexOf('}', start + 7)
            if (nameEnd < 0) break
            val env = s.substring(start + 7, nameEnd).trim()
            val endTag = "\\end{$env}"
            val end = s.indexOf(endTag, nameEnd + 1)
            if (end < 0) break
            val body = s.substring(nameEnd + 1, end).trim()
            val replacement = when (env) {
                "cases", "dcases", "rcases", "aligned", "align", "align*", "gathered", "gather" ->
                    convertCasesEnv(body)
                "pmatrix", "bmatrix", "Bmatrix", "matrix", "smallmatrix" ->
                    convertMatrixEnv(body, asDet = false)
                "vmatrix", "Vmatrix" -> convertMatrixEnv(body, asDet = true)
                else -> body
            }
            s = s.substring(0, start) + " $replacement " + s.substring(end + endTag.length)
        }
        return s
    }

    private fun convertCasesEnv(body: String): String {
        val rows = body.split("\\\\")
            .map { it.replace("&", " ").trim().trimEnd(',', ';').trim() }
            .filter { it.isNotEmpty() }
        if (rows.isEmpty()) return ""
        return "system(${rows.joinToString(", ") { "{$it}" }})"
    }

    private fun convertMatrixEnv(body: String, asDet: Boolean): String {
        val rows = body.split("\\\\")
            .map { it.trim() }
            .filter { it.isNotEmpty() }
            .map { row -> "mat_row(${row.split("&").joinToString(", ") { it.trim() }})" }
        val mat = "mat(${rows.joinToString(", ")})"
        return if (asDet) "det($mat)" else mat
    }

    private fun normalizeAbsoluteBars(input: String): String {
        var s = input
        while (true) {
            val rightIdx = s.indexOf("\\right|")
            if (rightIdx < 0) break
            val leftIdx = s.lastIndexOf("\\left|", rightIdx)
            if (leftIdx < 0) break
            val inner = s.substring(leftIdx + 6, rightIdx).trim()
            val sep = if (leftIdx > 0 && s[leftIdx - 1].isLetterOrDigit()) " " else ""
            s = s.substring(0, leftIdx) + sep + "abs($inner)" + s.substring(rightIdx + 7)
        }
        s = s.replace("\\left", "").replace("\\right", "")
        val out = StringBuilder(s.length + 8)
        var openAbs = false
        for (ch in s) {
            if (ch == '|') {
                if (!openAbs) {
                    if (out.isNotEmpty() && out.last().isLetterOrDigit()) out.append(' ')
                    out.append("abs(")
                } else {
                    out.append(')')
                }
                openAbs = !openAbs
            } else {
                out.append(ch)
            }
        }
        return if (openAbs) s else out.toString()
    }

    private fun normalizeMixedFractions(input: String): String =
        MIXED_FRAC_REGEX.replace(input) { m ->
            "mfrac(${m.groupValues[1]}, ${m.groupValues[2]}, ${m.groupValues[3]})"
        }

    private fun normalizeLatexCommands(input: String): String {
        val sb = StringBuilder(input.length)
        var i = 0
        while (i < input.length) {
            if (input[i] != '\\') {
                sb.append(input[i++])
                continue
            }
            if (i + 1 < input.length && input[i + 1] == '%') {
                sb.append('%')
                i += 2
                continue
            }
            var j = i + 1
            while (j < input.length && input[j].isLetter()) j++
            val cmd = input.substring(i + 1, j)
            val mapped = COMMAND_REPLACEMENTS[cmd]
            when {
                mapped != null -> {
                    if (mapped.first().isLetter() && sb.isNotEmpty() && sb.last().isLetterOrDigit()) sb.append(' ')
                    sb.append(mapped)
                }
                cmd in PRESERVED_BACKSLASH_CMDS -> sb.append('\\').append(cmd)
                cmd in FUNC_COMMANDS -> {
                    if (sb.isNotEmpty() && sb.last().isLetterOrDigit()) sb.append(' ')
                    sb.append(FUNC_RENAME[cmd] ?: cmd)
                    if (j < input.length && (input[j].isLetterOrDigit() || input[j] == '\\')) sb.append(' ')
                }
                else -> sb.append('\\').append(cmd)
            }
            i = j
        }
        return sb.toString()
    }

    private fun normalizeRegionalSeparators(input: String): String {
        val withDiv = COLON_DIV_REGEX.replace(input) { m -> "${m.groupValues[1]} ÷ ${m.groupValues[2]}" }
        val sb = StringBuilder(withDiv.length)
        val parenCallStack = ArrayDeque<Boolean>()
        for (i in withDiv.indices) {
            val ch = withDiv[i]
            when {
                ch == '(' -> {
                    parenCallStack.addLast(precedingIdent(withDiv, i) in MULTI_ARG_CALLS)
                    sb.append(ch)
                }
                ch == ')' -> {
                    if (parenCallStack.isNotEmpty()) parenCallStack.removeLast()
                    sb.append(ch)
                }
                ch == ',' && parenCallStack.lastOrNull() != true &&
                    i > 0 && withDiv[i - 1].isDigit() &&
                    i + 1 < withDiv.length && withDiv[i + 1].isDigit() -> sb.append('.')
                else -> sb.append(ch)
            }
        }
        return sb.toString()
    }

    private fun precedingIdent(text: String, openParenIdx: Int): String {
        var end = openParenIdx
        while (end > 0 && text[end - 1].isWhitespace()) end--
        var start = end
        while (start > 0 && (text[start - 1].isLetterOrDigit() || text[start - 1] == '_')) start--
        return text.substring(start, end)
    }

    private val OPWRAP_REGEX = Regex("""\\opwrap\{([^}]*)\}""")
    private val DEGREE_CMD_REGEX = Regex("""\^\s*\{\s*\\circ\s*\}|\^\s*\\circ\b|\\degree\b""")
    private val LAYOUT_MACRO_REGEX = Regex("""\\(?:displaystyle|textstyle|scriptstyle|scriptscriptstyle|qquad|quad|Bigl|Bigr|Big|bigl|bigr|big|biggl|biggr|bigg|Bigg)\b""")
    private val SPACING_CMD_REGEX = Regex("""(?<!\\)\\[,;:! ]""")
    private val MIXED_FRAC_REGEX = Regex("""(?<![a-zA-Z0-9_])(\d+)\s*\\frac\{\s*(\d+)\s*\}\{\s*(\d+)\s*\}""")
    private val COLON_DIV_REGEX = Regex("""([0-9a-zA-Z)\]}])\s*:\s*([0-9a-zA-Z(\[\\{])""")

    private val PRESERVED_BACKSLASH_CMDS = setOf("frac", "sqrt", "pi", "e", "i", "infty", "inf", "int")

    private val FUNC_COMMANDS = setOf(
        "sin", "cos", "tan", "cot", "sec", "csc",
        "arcsin", "arccos", "arctan", "arccot",
        "sinh", "cosh", "tanh", "coth", "sech", "csch",
        "ln", "log", "exp", "det", "gcd", "lcm",
        "tg", "ctg", "arctg", "arcctg", "lg", "Re", "Im",
    )

    private val FUNC_RENAME = mapOf(
        "arcsin" to "asin",
        "arccos" to "acos",
        "arctan" to "atan",
        "arccot" to "acot",
        "arcsec" to "asec",
        "arccsc" to "acsc",
        "arctg" to "atan",
        "arcctg" to "acot",
        "tg" to "tan",
        "ctg" to "cot",
        "lg" to "log10",
        "Re" to "real",
        "Im" to "imag",
    )

    private val GREEK_COMMANDS = mapOf(
        "alpha" to "α", "beta" to "β", "gamma" to "γ", "delta" to "δ",
        "epsilon" to "ε", "varepsilon" to "ε", "zeta" to "ζ", "eta" to "η",
        "theta" to "θ", "vartheta" to "θ", "iota" to "ι", "kappa" to "κ",
        "lambda" to "λ", "mu" to "μ", "nu" to "ν", "xi" to "ξ",
        "rho" to "ρ", "varrho" to "ρ", "sigma" to "σ", "varsigma" to "ς", "tau" to "τ",
        "upsilon" to "υ", "phi" to "φ", "varphi" to "φ", "chi" to "χ",
        "psi" to "ψ", "omega" to "ω",
        "Gamma" to "Γ", "Delta" to "Δ", "Theta" to "Θ", "Lambda" to "Λ",
        "Xi" to "Ξ", "Pi" to "Π", "Sigma" to "Σ", "Upsilon" to "Υ", "Phi" to "Φ",
        "Psi" to "Ψ", "Omega" to "Ω",
    )

    private val COMMAND_REPLACEMENTS = GREEK_COMMANDS + mapOf(
        "cdot" to "·", "times" to "·", "ast" to "·", "div" to "÷",
        "le" to "≤", "leq" to "≤", "leqslant" to "≤",
        "ge" to "≥", "geq" to "≥", "geqslant" to "≥",
        "ne" to "≠", "neq" to "≠", "pm" to "±", "mp" to "∓",
        "bmod" to " mod ", "mod" to " mod ",
    )

    internal fun greekSymbol(cmd: String): String? = GREEK_COMMANDS[cmd]

    private val MULTI_ARG_CALLS = setOf(
        "gcd", "lcm", "mod", "log", "choose", "permutation", "polydiv",
        "taylor", "maclaurin", "grad", "laplace", "ilaplace",
        "system", "mat", "mat_row", "frac", "mfrac", "root",
        "lim", "lim_left", "lim_right", "integral", "integral_def",
        "sigma_def", "derivation_diff", "nderivation_diff",
    )
}
