package org.rustmath.editor.io

/**
 * Normalizes unambiguous repeating decimals (`0.(3)`, `0.\overline{12}`, `1.2\overline{3}`)
 * into exact unreduced rational fractions and rewrites infix `a \bmod b` / `a mod b` into `mod(a, b)`.
 */
internal object LatexNumericNormalizer {
    private val OVERLINE_REPEAT_REGEX = Regex("""(?<![\p{L}\d.])(\d+)[.,](\d*)\\overline\{(\d+)\}""")
    private val PAREN_REPEAT_REGEX = Regex("""(?<![\p{L}\d.])(\d+)[.,]\((\d+)\)""")
    private val INFIX_MOD_REGEX = Regex("""([0-9a-zA-Z)\]}]+)\s+(?:\\bmod|\\mod|mod)\s+([0-9a-zA-Z(\[{\\]+)""")
    private val BRACED_SUB_REGEX = Regex("""([A-Za-z])_\{([0-9]+)\}""")

    /** Unwraps simple numeric LaTeX subscripts (`x_{1}` -> `x_1`), skipping `\log_{10}` / `\lim_{...}`. */
    fun normalizeBracedSubscripts(input: String): String {
        if (!input.contains("_{")) return input
        return BRACED_SUB_REGEX.replace(input) { m ->
            val start = m.range.first
            var cmdStart = start
            while (cmdStart > 0 && input[cmdStart - 1].isLetter()) cmdStart--
            if (cmdStart > 0 && input[cmdStart - 1] == '\\') m.value
            else "${m.groupValues[1]}_${m.groupValues[2]}"
        }
    }

    /** Converts non-`\sqrt[n]` grouping brackets `[...]` into `(...)`. */
    fun normalizeGroupingBrackets(input: String): String {
        if (!input.contains('[')) return input
        val out = StringBuilder(input.length)
        val isSqrtBracket = ArrayDeque<Boolean>()
        var i = 0
        while (i < input.length) {
            val ch = input[i]
            when (ch) {
                '[' -> {
                    val prev = input.substring(0, i).trimEnd()
                    val sqrtOpt = prev.endsWith("\\sqrt")
                    isSqrtBracket.addLast(sqrtOpt)
                    out.append(if (sqrtOpt) '[' else '(')
                }
                ']' -> {
                    val sqrtOpt = if (isSqrtBracket.isNotEmpty()) isSqrtBracket.removeLast() else false
                    out.append(if (sqrtOpt) ']' else ')')
                }
                else -> out.append(ch)
            }
            i++
        }
        return if (isSqrtBracket.isEmpty()) out.toString() else input
    }

    /** Wraps comma-separated IVP ODEs (`y'' = ..., y(0) = 1, y'(0) = 2`) into `system(...)`. */
    fun normalizeCommaIvpOde(input: String): String {
        if (!input.contains(',') || (!input.contains('\'') && !input.contains('′'))) return input
        if (input.contains("system(") || input.contains("\\begin{")) return input
        val parts = splitTopLevelCommas(input)
        if (parts.size < 2 || parts.any { !it.contains('=') }) return input
        val hasPrimeEq = parts.first().contains('\'') || parts.first().contains('′')
        if (!hasPrimeEq) return input
        val icRegex = Regex("""^[A-Za-z]['′]{0,2}\s*\([^()]+\)\s*=""")
        if (parts.drop(1).any { !icRegex.containsMatchIn(it) }) return input
        val body = parts.joinToString(", ") { "{$it}" }
        return LatexOperatorNormalizer.odeDerivatives("system($body)", explicitVariable = true)
    }

    private fun splitTopLevelCommas(input: String): List<String> {
        val out = mutableListOf<String>()
        var parens = 0
        var braces = 0
        var brackets = 0
        var start = 0
        for (i in input.indices) {
            when (input[i]) {
                '(' -> parens++
                ')' -> if (parens > 0) parens--
                '{' -> braces++
                '}' -> if (braces > 0) braces--
                '[' -> brackets++
                ']' -> if (brackets > 0) brackets--
                ',' -> if (parens == 0 && braces == 0 && brackets == 0) {
                    out.add(input.substring(start, i).trim())
                    start = i + 1
                }
            }
        }
        out.add(input.substring(start).trim())
        return out.filter { it.isNotEmpty() }
    }

    fun normalizeRepeatingDecimals(input: String): String {
        var s = input
        if (s.contains("\\overline{")) {
            s = OVERLINE_REPEAT_REGEX.replace(s) { m ->
                repeatingToFrac(m.groupValues[1], m.groupValues[2], m.groupValues[3]) ?: m.value
            }
        }
        if (s.contains(".(") || s.contains(",(")) {
            s = PAREN_REPEAT_REGEX.replace(s) { m ->
                repeatingToFrac(m.groupValues[1], "", m.groupValues[2]) ?: m.value
            }
        }
        return s
    }

    fun normalizeInfixMod(input: String): String {
        if (!input.contains("mod")) return input
        var s = input
        repeat(8) {
            val m = INFIX_MOD_REGEX.find(s) ?: return s
            s = s.replaceRange(m.range, "mod(${m.groupValues[1]}, ${m.groupValues[2]})")
        }
        return s
    }

    private fun repeatingToFrac(wholeStr: String, nonRepStr: String, repStr: String): String? {
        if (repStr.isEmpty() || nonRepStr.length + repStr.length > 12 || wholeStr.length > 9) return null
        val powNon = pow10(nonRepStr.length) ?: return null
        val powRep = pow10(repStr.length) ?: return null
        val den = (powRep - 1L) * powNon
        val whole = wholeStr.toLongOrNull() ?: return null
        val nonRep = if (nonRepStr.isEmpty()) 0L else (nonRepStr.toLongOrNull() ?: return null)
        val rep = repStr.toLongOrNull() ?: return null
        // exact value = whole + (nonRep * (10^r - 1) + rep) / ((10^r - 1) * 10^k)
        val fracNum = nonRep * (powRep - 1L) + rep
        val totalNum = whole * den + fracNum
        return "\\frac{$totalNum}{$den}"
    }

    private fun pow10(exp: Int): Long? {
        if (exp < 0 || exp > 15) return null
        var acc = 1L
        repeat(exp) { acc *= 10L }
        return acc
    }
}
