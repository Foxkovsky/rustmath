package org.rustmath.editor.io

/** Resolve paired delimiters before the ordinary absolute-value and operator scans. */
internal object LatexBoundaries {
    private val point = Regex(
        """(?:\\left\.\s*)?\\frac\s*\{d}\s*\{d([a-zA-Z])}\s*\(([\s\S]+)\)\s*(?:\\right)?\|\s*_\s*\{\s*([a-zA-Z])\s*=\s*([+-]?\d+)\s*}""",
    )
    private val namedBar = Regex("""(?:\\(?:left|right)\s*)?\\([lr])vert\b""")
    private val prime = Regex("""\\(sin|cos|tan|cot|sec|csc)\s*\^\s*(\d+|\{\d+})\s+([a-zA-Z])\s+([a-zA-Z]['′])""")
    private val declared = Regex("""\\i\b""")
    private val joined = Regex("""(?<![\\\w])iz(?=_\d+\b)""")
    private val spaced = Regex("""\\i\s+(?=z_\d+\b)""")

    fun ambiguous(input: String) = input.contains("\\begin{cases}") &&
        joined.containsMatchIn(input) && !declared.containsMatchIn(input)

    private val denominator = Regex(
        """(?:[/÷]|\\div\b)\s*[+−-]?\s*(\d+(?:\.\d+)?|\([^()]*\)|\p{L}+(?:_\d+)?)(?:\^\d+)?\s*""",
    )

    private val implicitFactor = Regex("""[\p{L}\d(]|\\(?:pi|sqrt|i|e)\b""")
    private fun ambiguousDivision(input: String) = denominator.findAll(input).any {
        val atom = it.groupValues[1]
        if (atom in AstCallBuilders.KNOWN_FUNCS) return@any false
        val joined = atom.length > 1 && atom.all(Char::isLetter) && atom != "pi" &&
            !(atom.length == 2 && atom.startsWith('d'))
        joined || implicitFactor.matchesAt(input, it.range.last + 1)
    }

    private fun unbalanced(input: String): Boolean {
        var depth = 0
        for (c in input) {
            if (c == '(') depth++
            if (c == ')' && --depth < 0) return true
        }
        return depth != 0
    }

    fun unwrapProtocol(text: String): String {
        var s = text
        var wrappers = 0
        while (s.startsWith('{') && s.endsWith('}')) {
            if (++wrappers > 64) throw PasteLimitExceeded()
            var depth = 0
            for ((i, c) in s.withIndex()) {
                if (c == '{') depth++
                if (c == '}' && --depth == 0 && i < s.lastIndex) return s
            }
            if (depth != 0) break
            s = s.substring(1, s.lastIndex).trim()
        }
        return s
    }

    fun pasteHint(input: String, ru: Boolean): String? = when {
        input.length > 65_536 -> if (ru) "Слишком длинная формула." else "Formula is too long."
        unbalanced(input) -> if (ru) "Проверьте парные скобки ( и )." else "Match the opening and closing parentheses."
        ambiguous(input) -> if (ru) "iz₁ — одно имя или произведение? Для мнимой единицы напишите \\i z_1."
            else "Is iz₁ one name or a product? Use \\i z_1 for the imaginary unit."
        ambiguousDivision(input) -> if (ru) "Уточните знаменатель: 1/(2x) или (1/2)*x."
            else "Group the denominator: 1/(2x) or (1/2)*x."
        input.count { it == '|' } % 2 != 0 && !input.contains(Regex("""\|\s*_\s*\{""")) ->
            if (ru) "Закройте модуль: |x|." else "Close the absolute value: |x|."
        else -> null
    }

    fun normalize(input: String): String {
        var depth = 0
        var unmatched = false
        var s = namedBar.replace(input) {
            if (it.groupValues[1] == "l") {
                depth++
                "\\left|"
            } else {
                if (--depth < 0) unmatched = true
                "\\right|"
            }
        }
        if (depth != 0 || unmatched) return ""
        if (s.contains("\\left.") || Regex("""\|\s*_\s*\{""").containsMatchIn(s)) {
            val (x, body, v, value) = point.matchEntire(s.trim())?.destructured ?: return ""
            if (x != v || Regex("""\b[fgh]\s*\(""").containsMatchIn(body)) return ""
            if (unbalanced(body)) return ""
            s = "eval_at(derivation_diff($x, {$body}), $v, $value)"
        }
        if (s.count { it == '|' } % 2 != 0) return ""
        if (s.contains("\\begin{cases}") && declared.containsMatchIn(s)) {
            s = joined.replace(s) { "\\i*z" }
            s = Regex("""(?<![\\\w])i(?!\w)""").replace(s) { "\\i" }
        }
        s = spaced.replace(s) { "\\i*" }
        return prime.replace(s) { m ->
            val (f, power, arg, derivative) = m.destructured
            "$f($arg)^$power*$derivative"
        }
    }
}
