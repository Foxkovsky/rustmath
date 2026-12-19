package org.rustmath.ui.math

import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.unit.dp
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.MathLayout
import org.rustmath.ui.fitMath

/**
 * Wraps localized prose and inline 2D math into one flow layout so mixed sentences with
 * fractions, powers, radicals, and intervals wrap smoothly word-by-word without truncating.
 */
@OptIn(ExperimentalLayoutApi::class)
@Composable
fun TextSpansView(
    spans: List<TextSpanDto>,
    textStyle: TextStyle,
    mathFontSize: TextUnit,
    textColor: Color,
    modifier: Modifier = Modifier,
    mathFontWeight: FontWeight = FontWeight.Normal,
    showDiffHighlights: Boolean = true,
    scrollMath: Boolean = true,
) {
    val hasInlineMath = spans.size > 1 && spans.any { it is TextSpanDto.Math }
    FlowRow(
        modifier = modifier,
        horizontalArrangement = Arrangement.Start,
        verticalArrangement = Arrangement.spacedBy(2.dp),
        itemVerticalAlignment = Alignment.CenterVertically,
    ) {
        var index = 0
        while (index < spans.size) {
            val start = index
            val end = spans.mathRunEnd(start)
            if (end > start) {
                MathLayout {
                    Row(
                        modifier = if (scrollMath) Modifier.fitMath().horizontalScroll(rememberScrollState()) else Modifier,
                        verticalAlignment = Alignment.CenterVertically,
                    ) {
                        for (i in start until end) {
                            when (val part = spans[i]) {
                                is TextSpanDto.Text -> Text(part.text, style = textStyle, color = textColor)
                                is TextSpanDto.Math -> DisplayFormulaView(
                                    node = part.display,
                                    fontSize = mathFontSize,
                                    textColor = textColor,
                                    fontWeight = mathFontWeight,
                                    showDiffHighlights = showDiffHighlights,
                                    modifier = Modifier.padding(horizontal = 2.dp),
                                )
                            }
                        }
                    }
                }
                index = end
            } else {
                val text = (spans[start] as TextSpanDto.Text).text
                val chunks = if (hasInlineMath && text.length > 16 && text.contains(' ')) {
                    splitProseWords(text)
                } else {
                    listOf(text)
                }
                chunks.forEach { chunk -> Text(chunk, style = textStyle, color = textColor) }
                index++
            }
        }
    }
}

// A coordinate's delimiters arrive as prose, while membership arrives as adjacent math spans.
private fun List<TextSpanDto>.mathRunEnd(start: Int): Int {
    if (this[start] == TextSpanDto.Text("(") && getOrNull(start + 1) is TextSpanDto.Math &&
        (getOrNull(start + 2) as? TextSpanDto.Text)?.text?.trim() == "," &&
        getOrNull(start + 3) is TextSpanDto.Math && getOrNull(start + 4) == TextSpanDto.Text(")")
    ) return start + 5
    var end = start
    while (getOrNull(end) is TextSpanDto.Math) end++
    return end
}

private fun splitProseWords(text: String): List<String> {
    val result = mutableListOf<String>()
    var start = 0
    val len = text.length
    while (start < len) {
        var end = start
        while (end < len && text[end] == ' ') end++
        while (end < len && text[end] != ' ') end++
        while (end < len && text[end] == ' ') end++
        if (end > start) {
            result.add(text.substring(start, end))
        }
        start = end
    }
    return result
}
