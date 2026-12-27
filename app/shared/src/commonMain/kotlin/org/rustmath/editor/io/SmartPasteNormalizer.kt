package org.rustmath.editor.io

import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TokenKind
import org.rustmath.editor.model.isLParen

internal class PasteLimitExceeded : RuntimeException()

/**
 * Smart paste preprocessor for non-protocol clipboard text:
 * - Normalizes Unicode superscript runs (`x²`, `x⁻¹`, `2ⁿ`) into `^(...)`.
 * - Normalizes Unicode subscript runs (`a₁`, `log₂(8)`, `log₁₀(x)`) into `_...` / `log10`.
 * - Splits mixed alphanumeric identifiers (`x2y` -> `[x, 2, y]`) while preserving known calls.
 */
internal object SmartPasteNormalizer {
    private val SUPERSCRIPT_MAP = mapOf(
        '⁰' to '0', '¹' to '1', '²' to '2', '³' to '3', '⁴' to '4',
        '⁵' to '5', '⁶' to '6', '⁷' to '7', '⁸' to '8', '⁹' to '9',
        '⁺' to '+', '⁻' to '-', 'ⁿ' to 'n', 'ⁱ' to 'i', 'ˣ' to 'x',
    )

    private val SUBSCRIPT_MAP = mapOf(
        '₀' to '0', '₁' to '1', '₂' to '2', '₃' to '3', '₄' to '4',
        '₅' to '5', '₆' to '6', '₇' to '7', '₈' to '8', '₉' to '9',
    )

    fun normalizePlaintext(input: String): String {
        val pre = LatexPastePreprocessor.preprocess(input)
        val sb = StringBuilder(pre.length + 8)
        var i = 0
        while (i < pre.length) {
            val ch = pre[i]
            if (ch == '\\' && i + 1 < pre.length && pre[i + 1] in THIN_SPACE_CMDS) {
                sb.append(' ')
                i += 2
                continue
            }
            if (ch in SUPERSCRIPT_MAP) {
                val run = StringBuilder()
                while (i < pre.length && pre[i] in SUPERSCRIPT_MAP) {
                    run.append(SUPERSCRIPT_MAP.getValue(pre[i]))
                    i++
                }
                sb.append("^(").append(run).append(')')
                continue
            }
            if (ch in SUBSCRIPT_MAP) {
                val run = StringBuilder()
                while (i < pre.length && pre[i] in SUBSCRIPT_MAP) {
                    run.append(SUBSCRIPT_MAP.getValue(pre[i]))
                    i++
                }
                // `log₂(x)` -> `log2(x)`, `log₁₀(x)` -> `log10(x)`, general `a₁` -> `a_1`.
                val trailingLog = sb.length >= 3 && sb.substring(sb.length - 3) == "log" &&
                    (sb.length == 3 || !sb[sb.length - 4].isLetter())
                if (trailingLog && (run.toString() == "2" || run.toString() == "10")) {
                    sb.append(run)
                } else {
                    sb.append('_').append(run)
                }
                continue
            }
            sb.append(ch)
            i++
        }
        return normalizeIntegrals(sb.toString())
    }

    // A flat sequence of slash operators can build a deeply nested fraction tree.
    fun withinBudget(row: RowNode): Boolean {
        var remaining = 4096
        fun visit(current: RowNode, depth: Int): Boolean {
            remaining -= current.size
            if (remaining < 0 || depth > 64) return false
            var postfix = 0
            return current.children.all { node ->
                postfix = if (node is MathNode.Token && node.kind == TokenKind.POSTFIX) postfix + 1 else 0
                depth + postfix <= 64 && node.activeSlotIndices().all { visit(node.slotAt(it), depth + 1) }
            }
        }
        return visit(row, 0)
    }

    /** A pasted definition binds a function name throughout its problem, including calls before the definition. */
    fun recognizeFunctionDefinitions(problem: RowNode): RowNode {
        val defined = mutableSetOf<String>()
        fun collect(row: RowNode) {
            val nodes = row.children
            fun token(index: Int) = nodes.getOrNull(index) as? MathNode.Token
            for ((i, node) in nodes.withIndex()) {
                if (node is MathNode.Token && node.kind == TokenKind.VARIABLE && node.text in AstCallBuilders.FUNCTION_SYMBOLS &&
                    (i == 0 || token(i - 1)?.kind == TokenKind.COMMA || token(i - 1)?.kind == TokenKind.LPAREN) &&
                    token(i + 1)?.kind == TokenKind.LPAREN && token(i + 2)?.kind == TokenKind.VARIABLE &&
                    token(i + 3)?.kind == TokenKind.RPAREN && token(i + 4)?.text == "=" && i + 5 < nodes.size
                ) defined.add(node.text)
                for (slot in node.activeSlotIndices()) collect(node.slotAt(slot))
            }
        }
        collect(problem)
        return if (defined.isEmpty()) problem else markCalls(problem, defined)
    }

    private fun markCalls(row: RowNode, names: Set<String>): RowNode = RowNode(row.children.mapIndexed { i, node ->
        if (node is MathNode.Token && node.kind == TokenKind.VARIABLE &&
            node.text in names && row.children.getOrNull(i + 1)?.isLParen() == true
        ) {
            MathNode.FuncHead(node.text)
        } else {
            var current = node
            for (slot in node.activeSlotIndices()) {
                val nested = node.slotAt(slot)
                val updated = markCalls(nested, names)
                if (updated != nested) current = current.withSlot(slot, updated)
            }
            current
        }
    })

    // Split only a complete top-level chain. Reuse its parsed middle operand verbatim.
    fun expandInequalityChain(row: RowNode): RowNode {
        var depth = 0
        var first = -1
        var second = -1
        for ((i, token) in row.children.withIndex()) {
            if (token !is MathNode.Token) continue
            when (token.kind) {
                TokenKind.LPAREN -> depth++
                TokenKind.RPAREN -> if (--depth < 0) return row
                TokenKind.COMMA -> if (depth == 0) return row
                TokenKind.RELATION -> {
                    if (depth != 0 || token.text !in INEQUALITIES || second >= 0) return row
                    if (first < 0) first = i else second = i
                }
                else -> Unit
            }
        }
        if (depth != 0 || first <= 0 || second <= first + 1 || second >= row.size - 1) return row
        val nodes = markCalls(row, AstCallBuilders.FUNCTION_SYMBOLS).children
        val left = RowNode(nodes.take(second))
        val right = RowNode(nodes.drop(first + 1))
        return RowNode(listOf(MathNode.SystemNode(listOf(left, right))))
    }

    internal fun splitIntegralSpanExternal(span: String): Pair<String, String>? = splitIntegralSpan(span)

    /** Rewrites pasted indefinite LaTeX/Unicode integrals (`\int dy/y`, `∫ (x^2+e^x) dx`) to `integral(body, var)`. */
    private fun normalizeIntegrals(text: String): String {
        if (!text.contains("\\int") && !text.contains('∫')) return text
        val sb = StringBuilder(text.length + 16)
        var i = 0
        while (i < text.length) {
            val tokenLen = integralTokenLength(text, i)
            if (tokenLen == 0) {
                sb.append(text[i])
                i++
                continue
            }
            var bodyStart = i + tokenLen
            while (bodyStart < text.length && text[bodyStart].isWhitespace()) bodyStart++
            if (bodyStart >= text.length || text[bodyStart] == '_' || text[bodyStart] == '^') {
                sb.append(text, i, i + tokenLen)
                i += tokenLen
                continue
            }
            val spanEnd = findIntegralSpanEnd(text, bodyStart)
            val parsed = splitIntegralSpan(text.substring(bodyStart, spanEnd).trim())
            if (parsed != null) {
                if (sb.isNotEmpty() && sb.last().isLetterOrDigit()) sb.append(' ')
                sb.append("integral(").append(parsed.first).append(", ").append(parsed.second).append(')')
                i = spanEnd
            } else {
                sb.append(text, i, i + tokenLen)
                i += tokenLen
            }
        }
        return sb.toString()
    }

    private fun integralTokenLength(text: String, idx: Int): Int = when {
        text[idx] == '∫' -> 1
        text.startsWith("\\int", idx) && (idx + 4 >= text.length || !text[idx + 4].isLetter()) -> 4
        else -> 0
    }

    internal fun findIntegralSpanEnd(text: String, start: Int): Int {
        var j = start
        var parens = 0
        var braces = 0
        var stoppedByIntegral = false
        while (j < text.length) {
            val c = text[j]
            when {
                c == '(' -> parens++
                c == ')' -> if (parens > 0) parens-- else break
                c == '{' -> braces++
                c == '}' -> if (braces > 0) braces-- else break
                parens == 0 && braces == 0 && c in INTEGRAL_DELIMS -> break
                parens == 0 && braces == 0 && integralTokenLength(text, j) > 0 -> {
                    stoppedByIntegral = true
                    break
                }
            }
            j++
        }
        if (stoppedByIntegral) {
            // Keep a binary `+`/`-` between sibling integrals outside the first integrand.
            var k = j
            while (k > start && text[k - 1].isWhitespace()) k--
            if (k > start && text[k - 1] in "+-−") return k - 1
        }
        return j
    }

    private fun splitIntegralSpan(span: String): Pair<String, String>? {
        if (span.isEmpty()) return null
        extractTrailingFracParts(span)?.let { (prefix, num, den) ->
            splitTrailingDifferential(num)?.let { (bodyNum, variable) ->
                val frac = "\\frac{$bodyNum}{$den}"
                val combined = if (prefix.isEmpty()) frac else "$prefix · $frac"
                return combined to variable
            }
        }
        // Leading differential fraction `dy/y`, `dy/(y+1)`, or `d\varphi/y`.
        leadingDifferential(span)?.let { (symbol, afterVar) ->
            var slash = afterVar
            while (slash < span.length && span[slash].isWhitespace()) slash++
            if (slash < span.length && span[slash] == '/') {
                val den = span.substring(slash + 1).trim()
                if (den.isNotEmpty()) return "1/$den" to symbol
            }
        }
        return splitTrailingDifferential(span)
    }

    private fun splitTrailingDifferential(text: String): Pair<String, String>? {
        val trimmed = text.trim()
        if (trimmed.length < 2) return null
        val (variable, dIdx) = trailingDifferential(trimmed) ?: return null
        if (dIdx == 0) return "1" to variable
        val prev = trimmed[dIdx - 1]
        if (prev.isLetterOrDigit() || prev == '_' || prev == '\\') return null
        val rawBody = stripTrailingMul(trimmed.substring(0, dIdx).trim())
        if (rawBody.isEmpty()) return "1" to variable
        return unwrapBalancedParens(rawBody) to variable
    }

    /** Recognizes a leading `dy` / `d y` / `dφ` / `d\varphi` differential and returns its variable. */
    private fun leadingDifferential(span: String): Pair<String, Int>? {
        if (span.isEmpty() || span[0] != 'd') return null
        var idx = 1
        while (idx < span.length && span[idx].isWhitespace()) idx++
        if (idx < span.length && span[idx].isLetter()) return span[idx].toString() to idx + 1
        return greekCommandAt(span, idx)
    }

    /** Recognizes a trailing `dφ` / `d φ` / `d\varphi` differential and returns its variable and `d` index. */
    private fun trailingDifferential(text: String): Pair<String, Int>? {
        val last = text.last()
        if (!last.isLetter()) return null
        val cmdStart = text.lastIndexOf('\\')
        if (cmdStart >= 0) {
            val symbol = greekCommandAt(text, cmdStart)
            if (symbol != null && symbol.second == text.length) {
                var dIdx = cmdStart - 1
                while (dIdx >= 0 && text[dIdx].isWhitespace()) dIdx--
                return if (dIdx >= 0 && text[dIdx] == 'd') symbol.first to dIdx else null
            }
        }
        var dIdx = text.length - 2
        while (dIdx >= 0 && text[dIdx].isWhitespace()) dIdx--
        if (dIdx < 0 || text[dIdx] != 'd') return null
        return last.toString() to dIdx
    }

    /** Parses a Greek LaTeX command at [idx], returning the symbol and the index after it. */
    private fun greekCommandAt(text: String, idx: Int): Pair<String, Int>? {
        if (idx >= text.length || text[idx] != '\\') return null
        var end = idx + 1
        while (end < text.length && text[end].isLetter()) end++
        val symbol = LatexPastePreprocessor.greekSymbol(text.substring(idx + 1, end)) ?: return null
        return symbol to end
    }

    private fun stripTrailingMul(text: String): String = when {
        text.endsWith("\\cdot") -> text.removeSuffix("\\cdot").trimEnd()
        text.endsWith("\\times") -> text.removeSuffix("\\times").trimEnd()
        text.isNotEmpty() && text.last() in "*·×" -> text.dropLast(1).trimEnd()
        else -> text
    }

    private fun extractTrailingFracParts(span: String): Triple<String, String, String>? {
        var parens = 0
        var braces = 0
        var brackets = 0
        var lastFrac = -1
        for (i in span.indices) {
            when (span[i]) {
                '(' -> parens++
                ')' -> if (parens > 0) parens--
                '{' -> braces++
                '}' -> if (braces > 0) braces--
                '[' -> brackets++
                ']' -> if (brackets > 0) brackets--
                '\\' -> if (parens == 0 && braces == 0 && brackets == 0 &&
                    span.startsWith("\\frac", i) &&
                    (i + 5 >= span.length || !span[i + 5].isLetter())
                ) {
                    lastFrac = i
                }
            }
        }
        if (lastFrac < 0) return null
        var idx = lastFrac + 5
        while (idx < span.length && span[idx].isWhitespace()) idx++
        val (num, afterNum) = readBraceGroup(span, idx) ?: return null
        var denStart = afterNum
        while (denStart < span.length && span[denStart].isWhitespace()) denStart++
        val (den, afterDen) = readBraceGroup(span, denStart) ?: return null
        if (afterDen != span.length) return null
        val rawPrefix = span.substring(0, lastFrac).trimEnd()
        if (rawPrefix.isNotEmpty() &&
            (rawPrefix.last() in "+-−({[" || hasTopLevelIntegralOrSumOp(rawPrefix))
        ) {
            return null
        }
        val prefix = stripTrailingMul(rawPrefix)
        return Triple(prefix, num, den)
    }

    /** Rejects prefixes containing another top-level integral or a binary `+`/`-` sum term. */
    private fun hasTopLevelIntegralOrSumOp(prefix: String): Boolean {
        val trimmed = prefix.trimStart()
        var parens = 0
        var braces = 0
        var brackets = 0
        for (i in trimmed.indices) {
            when (trimmed[i]) {
                '(' -> parens++
                ')' -> if (parens > 0) parens--
                '{' -> braces++
                '}' -> if (braces > 0) braces--
                '[' -> brackets++
                ']' -> if (brackets > 0) brackets--
                else -> if (parens == 0 && braces == 0 && brackets == 0) {
                    if (integralTokenLength(trimmed, i) > 0) return true
                    if (i > 0 && trimmed[i] in "+-−") return true
                }
            }
        }
        return false
    }

    private fun readBraceGroup(text: String, openIdx: Int): Pair<String, Int>? {
        if (openIdx >= text.length || text[openIdx] != '{') return null
        var depth = 0
        for (i in openIdx until text.length) {
            when (text[i]) {
                '{' -> depth++
                '}' -> {
                    depth--
                    if (depth == 0) return text.substring(openIdx + 1, i) to (i + 1)
                }
            }
        }
        return null
    }

    private fun unwrapBalancedParens(text: String): String {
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

    /**
     * Splits mixed alphanumeric identifiers (e.g. `x2y` -> `[x, 2, y]`, `x2` -> `[x, 2]`, `xy` -> `[x, y]`)
     * while preserving `a_1` subscripts cleanly.
     */
    fun splitAlnumIdentifier(
        ident: String,
        parseSubRow: (String) -> RowNode,
    ): List<MathNode> {
        val underscoreIdx = ident.indexOf('_')
        if (underscoreIdx > 0) {
            val base = ident.substring(0, underscoreIdx)
            val subRaw = ident.substring(underscoreIdx + 1)
            val out = mutableListOf<MathNode>()
            if (base.length in 2..3 && base.all { it.isLetter() } && base !in SHORT_FUNC_WORDS) {
                for (k in 0 until base.length - 1) {
                    out.add(MathNode.Token(TokenKind.VARIABLE, base[k].toString()))
                }
                out.add(MathNode.Token(TokenKind.VARIABLE, base.last().toString()))
            } else {
                out.add(MathNode.Token(TokenKind.VARIABLE, base))
            }
            var digitEnd = 0
            while (digitEnd < subRaw.length && subRaw[digitEnd].isDigit()) digitEnd++
            if (digitEnd > 0 && digitEnd < subRaw.length) {
                out.add(MathNode.Sub(parseSubRow(subRaw.substring(0, digitEnd))))
                out.addAll(splitAlnumIdentifier(subRaw.substring(digitEnd), parseSubRow))
            } else {
                val subRow = if (subRaw.isEmpty()) RowNode() else parseSubRow(subRaw)
                out.add(MathNode.Sub(subRow))
            }
            return out
        }

        // Mixed letters and digits (`x2`, `x2y`, `ab3c`): split into alternating letter/digit tokens.
        if (ident.any { it.isDigit() } && ident.any { it.isLetter() }) {
            val out = mutableListOf<MathNode>()
            var i = 0
            while (i < ident.length) {
                if (ident[i].isDigit()) {
                    out.add(MathNode.Token(TokenKind.DIGIT, ident[i].toString()))
                    i++
                } else {
                    val start = i
                    while (i < ident.length && ident[i].isLetter()) i++
                    val letters = ident.substring(start, i)
                    if (letters.length in 2..3 && letters !in SHORT_FUNC_WORDS) {
                        letters.forEach { out.add(MathNode.Token(TokenKind.VARIABLE, it.toString())) }
                    } else {
                        out.add(MathNode.Token(TokenKind.VARIABLE, letters))
                    }
                }
            }
            return out
        }

        if (ident.length in 2..3 && ident.all { it.isLetter() } && ident !in SHORT_FUNC_WORDS) {
            return ident.map { MathNode.Token(TokenKind.VARIABLE, it.toString()) }
        }
        return listOf(MathNode.Token(TokenKind.VARIABLE, ident))
    }

    private val INEQUALITIES = setOf("<", ">", "≤", "≥")
    private val THIN_SPACE_CMDS = setOf(',', ';', ':')
    private val INTEGRAL_DELIMS = setOf('=', '<', '>', '≤', '≥', '≠', ',', ';')
    private val SHORT_FUNC_WORDS = setOf("sin", "cos", "tan", "cot", "sec", "csc", "log", "det")
}
