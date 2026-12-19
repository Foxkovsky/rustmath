package org.rustmath.ui

import androidx.compose.foundation.layout.Box
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.unit.Density
import org.rustmath.model.AtomKindDto
import org.rustmath.model.CalcLineDto
import org.rustmath.model.DisplayNodeDto
import org.rustmath.model.DisplayNodeKindDto
import org.rustmath.ui.screens.steps.CalculationLinesBlock
import kotlin.test.Test
import kotlin.test.assertTrue

class CalculationWrapTest {
    @Test
    fun longEqualitiesUseMoreRowsOnlyWhenSpaceIsLimited() {
        val term = DisplayNodeDto(DisplayNodeKindDto.Atom(AtomKindDto.NUMBER, "12345"))
        val line = CalcLineDto(chain = List(5) { term })
        fun height(width: Int): Int {
            var measured = 0
            val scene = ImageComposeScene(width, 400, Density(1f)) {
                Box {
                    Box(Modifier.onSizeChanged { measured = it.height }) {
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
    }
}
