package org.rustmath.ui

import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.height
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import androidx.compose.runtime.snapshots.Snapshot
import androidx.compose.ui.ImageComposeScene
import androidx.compose.ui.Modifier
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.input.pointer.PointerEventType
import androidx.compose.ui.input.pointer.PointerType
import androidx.compose.ui.unit.Density
import androidx.compose.ui.unit.dp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.headless.HeadlessEditorSession
import org.rustmath.model.LocaleDto
import org.rustmath.ui.math.FormulaViewport
import org.rustmath.ui.motion.ProvideFluidMotion
import org.rustmath.ui.theme.EditorMetrics
import org.rustmath.ui.theme.RustMathTheme
import org.rustmath.ui.theme.ThemeMode

class EditorInteractionTest {
    @Test
    fun lastToolIsReachableWithoutTouchingTheFormula() {
        val session = HeadlessEditorSession().apply { runScript("sqrt x + 1") }
        var state by mutableStateOf(session.state)
        val bounds = mutableMapOf<String, Rect>()
        val actions = mutableListOf<EditorCommand>()
        val density = Density(2f, 1.4f)
        val scene = ImageComposeScene(640, 860, density = density) {
            RustMathTheme(ThemeMode.DARK) {
                ProvideAppLocale(LocaleDto.RU) {
                    ProvideFluidMotion(userMotionScale = 0f) {
                        FormulaViewport(
                            state.root, state.cursor, state.selection, false,
                            { _, _ -> error("Tool press leaked to editor") }, { _, _ -> }, { _, _ -> },
                            capabilities = session.capabilities(),
                            onStructureAction = actions::add,
                            onInspectBounds = { name, rect -> bounds[name] = rect },
                            statusHeader = { Box(Modifier.height(48.dp)) },
                        )
                    }
                }
            }
        }
        try {
            var time = 0L
            fun render() {
                Snapshot.sendApplyNotifications()
                time += 24L
                scene.render(time * 1_000_000L).close()
            }
            fun touch(type: PointerEventType, point: Offset) {
                scene.sendPointerEvent(type, point, type = PointerType.Touch, timeMillis = time)
                render()
            }
            repeat(3) { render() }
            val canvas = bounds.getValue("editor_canvas")
            session.runScript("select_slot select_slot")
            state = session.state
            repeat(3) { render() }
            val last = "sel_bar:root_degree"
            assertTrue(bounds.getValue(last).right > 640)
            val y = bounds.getValue("sel_bar").center.y
            touch(PointerEventType.Press, Offset(590f, y))
            for (x in 520 downTo 30 step 35) touch(PointerEventType.Move, Offset(x.toFloat(), y))
            touch(PointerEventType.Release, Offset(30f, y))
            repeat(10) { render() }
            val tool = bounds.getValue(last)
            assertTrue(tool.left >= 0f && tool.right <= 640f, "$tool")
            assertEquals(canvas, bounds.getValue("editor_canvas"))
            assertTrue(actions.isEmpty())
            touch(PointerEventType.Press, tool.center)
            touch(PointerEventType.Release, tool.center)
            assertEquals(listOf<EditorCommand>(EditorCommand.ToggleRootDegree), actions)
            val radius = with(density) { EditorMetrics.HandleRadius.toPx() }
            assertTrue(canvas.left >= radius, "Start handle clips at the field edge: $canvas")
        } finally {
            scene.close()
        }
    }
}
