package org.rustmath.ui

import androidx.compose.foundation.ScrollState
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.IntrinsicSize
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.size
import androidx.compose.ui.Alignment
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.unit.Density
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CalcLineDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.model.LocaleDto
import org.rustmath.model.TextSpanDto
import org.rustmath.ui.math.TextSpansView
import org.rustmath.ui.screens.steps.CalculationLinesBlock
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class CalculationWrapTest {
    @Test
    fun membershipAndCoordinatesKeepTheirOrderInArabic() {
        fun math(value: String) = TextSpanDto.Math(DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.SYMBOL, value)))
        fun render(spans: List<TextSpanDto>, locale: LocaleDto): ByteArray {
            val scene = ImageComposeScene(160, 80, Density(1f)) {
                ProvideAppLocale(locale) {
                    Box(contentAlignment = Alignment.Center) {
                        TextSpansView(spans, TextStyle.Default, 18.sp, Color.Black)
                    }
                }
            }
            return try {
                scene.render(0L).encodeToData()!!.bytes
            } finally {
                scene.close()
            }
        }
        for (spans in listOf(
            listOf(math("x"), math("∈"), math("(3,+∞)")),
            listOf(TextSpanDto.Text("("), math("-1"), TextSpanDto.Text(", "), math("4"), TextSpanDto.Text(")")),
        )) {
            assertContentEquals(render(spans, LocaleDto.EN), render(spans, LocaleDto.AR))
        }
    }

    @Test
    fun moderateOverflowFitsButVeryLongMathStillScrolls() {
        fun overflow(width: Int): Int {
            val state = ScrollState(0)
            val scene = ImageComposeScene(200, 80, Density(1f)) {
                MathScroll(state = state) { Box(Modifier.size(width.dp, 24.dp)) }
            }
            return try {
                scene.render(0L).close()
                state.maxValue
            } finally {
                scene.close()
            }
        }
        assertEquals(0, overflow(240))
        assertTrue(overflow(500) > 0)
    }

    @Test
    fun longEqualitiesUseMoreRowsOnlyWhenSpaceIsLimited() {
        val term = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "12345"))
        val line = CalcLineDto(chain = List(5) { term })
        fun height(width: Int, modifier: Modifier = Modifier): Int {
            var measured = 0
            val scene = ImageComposeScene(width, 400, Density(1f)) {
                Box {
                    Box(modifier.onSizeChanged { measured = it.height }) {
                        CalculationLinesBlock(listOf(line))
                    }
                }
            }
            try {
                scene.render(nanoTime = 0L).close()
                return measured
            } finally {
                scene.close()
            }
        }
        val wide = height(600)
        val narrow = height(144)
        assertTrue(wide > 0 && narrow >= 2 * wide, "wide=$wide narrow=$narrow")
        assertTrue(height(144, Modifier.height(IntrinsicSize.Min)) >= narrow)
    }
}
