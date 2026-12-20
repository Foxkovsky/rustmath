package org.rustmath.editor.io

/**
 * Normalizes unambiguous repeating decimals (`0.(3)`, `0.\overline{12}`, `1.2\overline{3}`)
 * into exact unreduced rational fractions and rewrites infix `a \bmod b` / `a mod b` into `mod(a, b)`.
 */
internal object LatexNumericNormalizer {
    private val OVERLINE_REPEAT_REGEX = Regex("""(?<![\p{L}\d.])(\d+)[.,](\d*)\\overline\{(\d+)\}""")
    private val PAREN_REPEAT_REGEX = Regex("""(?<![\p{L}\d.])(\d+)[.,]\((\d+)\)""")
    private val INFIX_MOD_REGEX = Regex("""([0-9a-zA-Z)\]}]+)\s+(?:\\bmod|\\mod|mod)\s+([0-9a-zA-Z(\[{\\]+)""")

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
