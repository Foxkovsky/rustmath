package org.rustmath.state

import kotlinx.serialization.encodeToString
import org.rustmath.editor.EditorFuzzInvariantsTest
import org.rustmath.editor.analysis.RowAnalyzer
import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.EditorSnapshot
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.RowNode
import org.rustmath.editor.model.TreeOps
import org.rustmath.model.AlternativeDto
import org.rustmath.model.ParseResponse
import org.rustmath.model.SolveRequest
import org.rustmath.model.SolveResponse
import org.rustmath.model.SolverJson
import org.rustmath.model.StepCardDto
import java.util.concurrent.ForkJoinPool
import java.util.stream.IntStream
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class InteractionReplayTest {
    @Test
    fun replayRecordedSessions() = repeat(1000, ::session)

    @Test
    fun shrinkKeepsOnlyTheFailingSubsequence() {
        val events = listOf(Interaction.OpenSteps, Interaction.CloseSteps, Interaction.SelectMethod(1), Interaction.OpenSteps)
        assertEquals(listOf(Interaction.CloseSteps, Interaction.OpenSteps), shrink(events) {
            it.indexOf(Interaction.CloseSteps) in 0 until it.lastIndexOf(Interaction.OpenSteps)
        })
    }
}

private val commands = EditorFuzzInvariantsTest().commandPool + listOf(
    EditorCommand.PasteText("1/2x"), EditorCommand.PasteText("""\frac{1}{x+1}"""),
    EditorCommand.PasteText("x² + 1"), EditorCommand.PasteText("sin(x,y)"),
    EditorCommand.Undo, EditorCommand.Redo, EditorCommand.MoveLeft, EditorCommand.MoveRight,
    EditorCommand.SelectAll, EditorCommand.Backspace,
)

private fun checkTree(row: RowNode) {
    for (node in row.children) {
        when (node) {
            is MathNode.Token -> check(node.text.isNotEmpty())
            is MathNode.MatrixNode -> check(node.rows.all { it.size == node.colCount && it.isNotEmpty() })
            is MathNode.SystemNode -> check(node.rows.size >= 2)
            else -> Unit
        }
        for (i in node.activeSlotIndices()) {
            check(i in 0 until node.slotCount && node.hasSlot(i))
            checkTree(node.slotAt(i))
        }
    }
}

private fun checkEditor(state: EditorState) {
    val (anchor, focus) = state.selection
    val row = checkNotNull(TreeOps.rowAt(state.root, focus.path))
    check(focus.index in 0..row.size)
    check(anchor.index in 0..checkNotNull(TreeOps.rowAt(state.root, anchor.path)).size)
    if (anchor == focus) check(focus.index !in RowAnalyzer.analyze(row).forbiddenCaretIndices)
    val range = TreeOps.normalizeSelection(state.root, state.selection)
    check(range.start >= 0 && range.end in range.start..checkNotNull(TreeOps.rowAt(state.root, range.path)).size)
    checkTree(state.root)
}

private fun advance(state: InteractionState, event: Interaction): InteractionState {
    val next = state.reduce(event)
    if (event is Interaction.Edit) {
        checkEditor(next.editor)
        val old = state.editor
        when (event.command) {
            EditorCommand.Undo -> check(next.editor.root == (old.undoStack.lastOrNull()?.root ?: old.root))
            EditorCommand.Redo -> check(next.editor.root == (old.redoStack.lastOrNull()?.root ?: old.root))
            else -> Unit
        }
    }
    if (event is Interaction.Result && event.key != state.expected) check(next == state)
    if (next.screen == ActiveScreen.STEPS) {
        check(next.solved?.ok == true && !next.solved.isPreview)
        check(next.method in 0..next.solved.alternatives.size)
        check(next.panel == null || next.panel is Panel.Why || next.panel == Panel.Methods)
    } else {
        check(next.method == 0 && next.panel !is Panel.Why && next.panel != Panel.Methods)
    }
    return next
}

private fun replay(events: List<Interaction>): InteractionState {
    val state = events.fold(InteractionState(), ::advance)
    val json = SolverJson.codec
    val snapshot = state.editor.snapshot()
    val restored = json.decodeFromString<EditorSnapshot>(json.encodeToString(snapshot))
    check(restored == snapshot)
    check(ProtocolSerializer.validate(restored.root) == ProtocolSerializer.validate(snapshot.root))
    return state
}

private fun session(seed: Int) {
    val random = Random(seed)
    var state = InteractionState()
    val events = mutableListOf<Interaction>()
    fun send(event: Interaction) {
        events.add(event)
        state = advance(state, event)
    }
    try {
        val initial = when (random.nextInt(5)) {
            0 -> EditorCommand.PasteText("""\frac{1}{x+1}""")
            1 -> EditorCommand.PasteText("x² + 1")
            2 -> EditorCommand.PasteText("sin(x)")
            else -> EditorCommand.InsertDigit('0' + random.nextInt(10))
        }
        send(Interaction.Edit(initial))
        val input = ProtocolSerializer.validate(state.editor.root) as InputValidation.Ready
        val key = SolveRequest(input.protocol, editorAst = input.ast)
        val step = StepCardDto(text = "step $seed")
        val full = SolveResponse(ok = true, answer = "$seed", steps = listOf(step),
            alternatives = listOf(AlternativeDto(methodId = "second")))
        val result = Interaction.Result(key, ParseResponse(ok = true), full)
        send(Interaction.Schedule(key))
        if (random.nextBoolean()) send(result.copy(solved = full.copy(isPreview = true)))
        send(Interaction.OpenSteps)
        send(result)
        send(Interaction.Show(Panel.Methods))
        send(Interaction.SelectMethod(random.nextInt(-1, 3)))
        var current = result
        repeat(random.nextInt(12, 33)) {
            val before = state.editor.root
            val event = when (random.nextInt(20)) {
                0 -> Interaction.CloseSteps
                1 -> Interaction.OpenSteps
                2 -> Interaction.Show(Panel.Why(step))
                3 -> Interaction.Show(if (random.nextBoolean()) Panel.Settings else Panel.History)
                4 -> Interaction.Dismiss(state.panel ?: Panel.Examples)
                5 -> if (random.nextBoolean()) result else current
                6 -> current.copy(solved = if (random.nextBoolean()) full.copy(isPreview = true) else SolveResponse(false))
                7 -> Interaction.SelectMethod(random.nextInt(-1, 3))
                else -> Interaction.Edit(commands.random(random))
            }
            send(event)
            if (before != state.editor.root) {
                val ready = ProtocolSerializer.validate(state.editor.root) as? InputValidation.Ready
                val nextKey = ready?.let { SolveRequest(it.protocol, editorAst = it.ast) }
                send(Interaction.Schedule(nextKey))
                if (nextKey != null) {
                    current = result.copy(key = nextKey, solved = full.copy(answer = "$seed:$it"))
                    if (random.nextBoolean()) send(current)
                }
            }
        }
        check(replay(events) == state)
    } catch (failure: Throwable) {
        val at = failure.stackTrace.firstOrNull()
        val minimal = shrink(events) { candidate ->
            val error = runCatching { replay(candidate) }.exceptionOrNull()
            error != null && error::class == failure::class && error.stackTrace.firstOrNull() == at
        }
        throw AssertionError("seed=$seed events=${events.size} minimized=${minimal.size}: $minimal", failure)
    }
}

private fun shrink(events: List<Interaction>, fails: (List<Interaction>) -> Boolean): List<Interaction> {
    var best = events
    var width = best.size / 2
    while (width > 0) {
        var start = 0
        while (start + width <= best.size) {
            val candidate = best.take(start) + best.drop(start + width)
            if (fails(candidate)) {
                best = candidate
                start = 0
            } else start++
        }
        width /= 2
    }
    return best
}

/** Standalone gate; a single failing seed can be replayed with `1 <seed>`. */
fun main(args: Array<String>) {
    val count = args.getOrNull(0)?.toInt() ?: 2_000_000
    val start = args.getOrNull(1)?.toInt() ?: 0
    require(count > 0 && start in 0..Int.MAX_VALUE - count)
    val workers = ForkJoinPool(Runtime.getRuntime().availableProcessors().coerceAtMost(8))
    try {
        workers.submit { IntStream.range(start, start + count).parallel().forEach(::session) }.get()
        println("Interaction replay: $count sequences passed, seeds $start..${start + count - 1}")
    } finally {
        workers.shutdown()
    }
}
