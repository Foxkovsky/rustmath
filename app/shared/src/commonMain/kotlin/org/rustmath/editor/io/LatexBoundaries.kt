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
            var level = 0
            for (c in body) {
                if (c == '(') level++
                if (c == ')' && --level < 0) return ""
            }
            if (level != 0) return ""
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
