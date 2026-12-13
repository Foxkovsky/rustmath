package org.rustmath.editor.io

/**
 * Rewrites LaTeX calculus, summation, binomial, and explicit-base logarithm operators
 * into canonical structured calls accepted by [TextToAstParser].
 */
internal object LatexOperatorNormalizer {
    fun normalize(input: String): String {
        var s = normalizeDerivatives(input)
        s = normalizeLimits(s)
        s = normalizeSums(s)
        s = normalizeDefiniteIntegrals(s)
        s = normalizeBinomAndLogBase(s)
        return s
    }

    private fun normalizeDerivatives(input: String): String {
        if (!input.contains("\\frac")) return input
        var s = ODE_DERIV2_REGEX.replace(input) { m -> "${m.groupValues[1]}''" }
        s = ODE_DERIV1_REGEX.replace(s) { m -> "${m.groupValues[1]}'" }
        s = rewritePrefixOperator(s, OP_DERIV_N_REGEX) { m, body ->
            "nderivation_diff(${m.groupValues[2].trim()}, ${m.groupValues[1].trim()}, $body)"
        }
        s = rewritePrefixOperator(s, OP_DERIV_1_REGEX) { m, body ->
            "derivation_diff(${m.groupValues[1].trim()}, $body)"
        }
        return s
    }

    private fun normalizeLimits(input: String): String {
        if (!input.contains("\\lim")) return input
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            if (!input.startsWith("\\lim", i) || (i + 4 < input.length && input[i + 4].isLetter())) {
                sb.append(input[i++])
                continue
            }
            val j = skipWs(input, i + 4)
            if (j >= input.length || input[j] != '_') {
                sb.append("\\lim")
                i += 4
                continue
            }
            val (sub, afterSub) = readArg(input, skipWs(input, j + 1)) ?: run {
                sb.append("\\lim")
                i += 4
                continue
            }
            val arrow = LIM_ARROW_REGEX.find(sub)
            if (arrow == null) {
                sb.append(input, i, afterSub)
                i = afterSub
                continue
            }
            val variable = sub.substring(0, arrow.range.first).trim()
            val (fnName, target) = parseLimitDirection(sub.substring(arrow.range.last + 1).trim())
            val bodyStart = skipWs(input, afterSub)
            val bodyEnd = scanOperatorBodyEnd(input, bodyStart)
            val body = unwrapSingleParens(input.substring(bodyStart, bodyEnd).trim())
            sb.append("$fnName($variable, $target, $body)")
            i = bodyEnd
        }
        return sb.toString()
    }

    private fun parseLimitDirection(raw: String): Pair<String, String> = when {
        raw.endsWith("^{+}") -> "lim_right" to raw.removeSuffix("^{+}").trim()
        raw.endsWith("^{-}") -> "lim_left" to raw.removeSuffix("^{-}").trim()
        raw.endsWith("^+") -> "lim_right" to raw.removeSuffix("^+").trim()
        raw.endsWith("^-") -> "lim_left" to raw.removeSuffix("^-").trim()
        raw.endsWith("+0") && raw.length > 2 -> "lim_right" to raw.removeSuffix("+0").trim()
        raw.endsWith("-0") && raw.length > 2 -> "lim_left" to raw.removeSuffix("-0").trim()
        else -> "lim" to raw
    }

    private fun normalizeSums(input: String): String {
        if (!input.contains("\\sum")) return input
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            if (!input.startsWith("\\sum", i) || (i + 4 < input.length && input[i + 4].isLetter())) {
                sb.append(input[i++])
                continue
            }
            val (sub, sup, afterBounds) = readSubSupPair(input, i + 4)
            if (sub == null || sup == null || !sub.contains('=')) {
                sb.append(input, i, afterBounds)
                i = afterBounds
                continue
            }
            val eqIdx = sub.indexOf('=')
            val variable = sub.substring(0, eqIdx).trim()
            val lower = sub.substring(eqIdx + 1).trim()
            val bodyStart = skipWs(input, afterBounds)
            val bodyEnd = scanOperatorBodyEnd(input, bodyStart)
            val body = unwrapSingleParens(input.substring(bodyStart, bodyEnd).trim())
            sb.append("sigma_def($variable, $lower, $sup, $body)")
            i = bodyEnd
        }
        return sb.toString()
    }

    private fun normalizeDefiniteIntegrals(input: String): String {
        if (!input.contains("\\int")) return input
        val sb = StringBuilder(input.length + 16)
        var i = 0
        while (i < input.length) {
            if (!input.startsWith("\\int", i) || (i + 4 < input.length && input[i + 4].isLetter())) {
                sb.append(input[i++])
                continue
            }
            val (sub, sup, afterBounds) = readSubSupPair(input, i + 4)
            if (sub == null || sup == null) {
                sb.append("\\int")
                i += 4
                continue
            }
            val bodyStart = skipWs(input, afterBounds)
            val bodyEnd = scanOperatorBodyEnd(input, bodyStart)
            val span = input.substring(bodyStart, bodyEnd).trim()
            val parsed = SmartPasteNormalizer.splitIntegralSpanExternal(span)
            if (parsed != null) {
                sb.append("integral_def($sub, $sup, ${parsed.first}, ${parsed.second})")
                i = bodyEnd
            } else {
                sb.append(input, i, afterBounds)
                i = afterBounds
            }
        }
        return sb.toString()
    }

    private fun normalizeBinomAndLogBase(input: String): String {
        var s = input
        while (true) {
            val idx = s.indexOf("\\binom")
            if (idx < 0) break
            val (n, afterN) = readArg(s, skipWs(s, idx + 6)) ?: break
            val (k, afterK) = readArg(s, skipWs(s, afterN)) ?: break
            s = s.substring(0, idx) + "choose($n, $k)" + s.substring(afterK)
        }
        val sb = StringBuilder(s.length + 8)
        var i = 0
        while (i < s.length) {
            val isBackslashLog = s.startsWith("\\log", i) && (i + 4 >= s.length || !s[i + 4].isLetter())
            val isPlainLog = !isBackslashLog && s.startsWith("log", i) &&
                (i == 0 || !s[i - 1].isLetter()) && (i + 3 < s.length && s[i + 3] == '_')
            if (!isBackslashLog && !isPlainLog) {
                sb.append(s[i++])
                continue
            }
            val afterName = i + if (isBackslashLog) 4 else 3
            val ws = skipWs(s, afterName)
            if (ws < s.length && s[ws] == '_') {
                val (base, afterBase) = readArg(s, skipWs(s, ws + 1)) ?: run {
                    sb.append(s[i++])
                    continue
                }
                val (arg, afterArg) = readCallOrAtom(s, skipWs(s, afterBase))
                if (arg.isNotEmpty()) {
                    sb.append("log($arg, $base)")
                    i = afterArg
                    continue
                }
            }
            sb.append(s, i, afterName)
            i = afterName
        }
        return sb.toString()
    }

    private fun rewritePrefixOperator(
        input: String,
        regex: Regex,
        build: (MatchResult, String) -> String,
    ): String {
        var s = input
        while (true) {
            val m = regex.find(s) ?: break
            val (body, bodyEnd) = readCallOrAtom(s, skipWs(s, m.range.last + 1))
            if (body.isEmpty()) break
            s = s.substring(0, m.range.first) + build(m, body) + s.substring(bodyEnd)
        }
        return s
    }

    private fun readSubSupPair(text: String, start: Int): Triple<String?, String?, Int> {
        var sub: String? = null
        var sup: String? = null
        var idx = skipWs(text, start)
        repeat(2) {
            if (idx < text.length && text[idx] == '_' && sub == null) {
                val parsed = readArg(text, skipWs(text, idx + 1)) ?: return@repeat
                sub = parsed.first
                idx = skipWs(text, parsed.second)
            } else if (idx < text.length && text[idx] == '^' && sup == null) {
                val parsed = readArg(text, skipWs(text, idx + 1)) ?: return@repeat
                sup = parsed.first
                idx = skipWs(text, parsed.second)
            }
        }
        return Triple(sub, sup, idx)
    }

    private fun readArg(text: String, start: Int): Pair<String, Int>? {
        if (start >= text.length) return null
        if (text[start] == '{') return readBalanced(text, start, '{', '}')
        if (text[start] == '\\') {
            var j = start + 1
            while (j < text.length && text[j].isLetter()) j++
            return text.substring(start, j) to j
        }
        return text[start].toString() to (start + 1)
    }

    private fun readCallOrAtom(text: String, start: Int): Pair<String, Int> {
        if (start >= text.length) return "" to start
        return when (text[start]) {
            '(' -> readBalanced(text, start, '(', ')')
            '[' -> readBalanced(text, start, '[', ']')
            '{' -> readBalanced(text, start, '{', '}')
            else -> {
                val end = scanOperatorBodyEnd(text, start)
                text.substring(start, end).trim() to end
            }
        }
    }

    private fun readBalanced(text: String, openIdx: Int, open: Char, close: Char): Pair<String, Int> {
        var depth = 0
        for (i in openIdx until text.length) {
            when (text[i]) {
                open -> depth++
                close -> {
                    depth--
                    if (depth == 0) return text.substring(openIdx + 1, i).trim() to (i + 1)
                }
            }
        }
        return text.substring(openIdx + 1).trim() to text.length
    }

    private fun scanOperatorBodyEnd(text: String, start: Int): Int {
        var j = start
        var parens = 0
        var braces = 0
        while (j < text.length) {
            when (text[j]) {
                '(' -> parens++
                ')' -> if (parens > 0) parens-- else break
                '{' -> braces++
                '}' -> if (braces > 0) braces-- else break
                '=', '<', '>', '≤', '≥', '≠', ',', ';' -> if (parens == 0 && braces == 0) break
            }
            j++
        }
        return j
    }

    private fun unwrapSingleParens(text: String): String {
        if (text.length < 2 || text.first() != '(' || text.last() != ')') return text
        var depth = 0
        for (i in text.indices) {
            when (text[i]) {
                '(' -> depth++
                ')' -> {
                    depth--
                    if (depth == 0) return if (i == text.lastIndex) text.substring(1, text.lastIndex).trim() else text
                }
            }
        }
        return text
    }

    private fun skipWs(text: String, start: Int): Int {
        var i = start
        while (i < text.length && text[i].isWhitespace()) i++
        return i
    }

    private val LIM_ARROW_REGEX = Regex("""\\rightarrow|\\to|→|->""")
    private val ODE_DERIV2_REGEX = Regex("""\\frac\{\s*d\s*\^\s*\{?\s*2\s*\}?\s*([a-zA-Z])\s*\}\{\s*d\s*([a-zA-Z])\s*\^\s*\{?\s*2\s*\}?\s*\}""")
    private val ODE_DERIV1_REGEX = Regex("""\\frac\{\s*d\s*([a-zA-Z])\s*\}\{\s*d\s*([a-zA-Z])\s*\}""")
    private val OP_DERIV_N_REGEX = Regex("""\\frac\{\s*d\s*\^\s*\{?\s*(\d+)\s*\}?\s*\}\{\s*d\s*([a-zA-Z])\s*\^\s*\{?\s*\d+\s*\}?\s*\}""")
    private val OP_DERIV_1_REGEX = Regex("""\\frac\{\s*d\s*\}\{\s*d\s*([a-zA-Z])\s*\}""")
}
