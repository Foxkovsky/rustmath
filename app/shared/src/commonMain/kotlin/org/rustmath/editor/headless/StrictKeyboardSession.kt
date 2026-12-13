package org.rustmath.editor.headless

import org.rustmath.editor.engine.EditorCommand
import org.rustmath.editor.engine.MathEditorEngine
import org.rustmath.editor.io.ProtocolSerializer
import org.rustmath.editor.model.EditorState
import org.rustmath.editor.model.InputValidation
import org.rustmath.editor.model.MathNode
import org.rustmath.editor.model.SlotPath
import org.rustmath.editor.model.SlotStep
import org.rustmath.model.LocaleDto
import org.rustmath.ui.keyboard.KeyboardGeometry
import org.rustmath.ui.keyboard.KeyboardSheetState

/** Deterministic edit-cost telemetry collected by [StrictKeyboardSession]. */
data class StrictKeyboardMetrics(
    val totalActions: Int,
    val taps: Int,
    val flicks: Int,
    val longPresses: Int,
    val tabSwitches: Int,
    val arrowMoves: Int,
    val backspaces: Int,
    val directSlotTaps: Int,
)

/** Outcome of executing a strict physical-keyboard sequence. */
data class StrictKeyboardResult(
    val ok: Boolean,
    val error: String? = null,
    val protocol: String,
    val debugTree: String,
    val activeTab: KeyboardTab,
    val validation: InputValidation,
    val metrics: StrictKeyboardMetrics,
)

/**
 * Physical-keyboard simulator enforcing active-tab visibility, auto-return, sheet lock, and
 * shift rules from [MathKeyboardLayouts] and [KeyboardGeometry]. Rejects off-tab taps and
 * disallows hardware-typing or paste shortcuts.
 */
class StrictKeyboardSession(
    private val locale: LocaleDto = LocaleDto.EN,
    initialState: EditorState = EditorState.EMPTY,
) {
    private val inner = HeadlessEditorSession(initialState)
    private var sheetState = KeyboardSheetState(activeTab = KeyboardTab.MAIN)
    private var clockMs = 1_000L

    private var totalActions = 0
    private var taps = 0
    private var flicks = 0
    private var longPresses = 0
    private var tabSwitches = 0
    private var arrowMoves = 0
    private var backspaces = 0
    private var directSlotTaps = 0

    val state: EditorState get() = inner.state
    val activeTab: KeyboardTab get() = sheetState.activeTab
    val isUppercase: Boolean get() = sheetState.isUppercase

    fun executeSequence(sequence: String): StrictKeyboardResult {
        val tokens = sequence.trim().split(Regex("\\s+")).filter { it.isNotEmpty() }
        for ((idx, tok) in tokens.withIndex()) {
            val err = executeToken(tok)
            if (err != null) {
                return snapshot(ok = false, error = "step ${idx + 1} ('$tok'): $err")
            }
        }
        return snapshot(ok = true, error = null)
    }

    fun executeToken(rawToken: String): String? {
        totalActions++
        clockMs += 500L
        return when {
            rawToken == "TAB:MAIN" -> switchTo(KeyboardTab.MAIN, lock = false)
            rawToken == "TAB:FUNCTIONS" -> switchTo(KeyboardTab.FUNCTIONS, lock = false)
            rawToken == "TAB:ABC" -> switchTo(KeyboardTab.ABC, lock = false)
            rawToken == "LOCK:FUNCTIONS" -> switchTo(KeyboardTab.FUNCTIONS, lock = true)
            rawToken == "LOCK:ABC" -> switchTo(KeyboardTab.ABC, lock = true)
            rawToken == "SHIFT" -> tapShift()
            rawToken.startsWith("TAP:") -> tapKeyId(rawToken.removePrefix("TAP:"))
            rawToken.startsWith("TAP_CHAR:") -> tapAbcLetter(rawToken.removePrefix("TAP_CHAR:"))
            rawToken.startsWith("FLICK:") -> flickKeyId(rawToken.removePrefix("FLICK:"))
            rawToken.startsWith("FLICK_CHAR:") -> flickAbcLetter(rawToken.removePrefix("FLICK_CHAR:"))
            rawToken.startsWith("LP:") -> longPressKey(rawToken.removePrefix("LP:"))
            rawToken.startsWith("CTRL:") -> executeControl(rawToken.removePrefix("CTRL:"))
            rawToken.startsWith("TAP_SLOT:") -> executeSlotTap(rawToken.removePrefix("TAP_SLOT:"))
            else -> "unknown strict action '$rawToken' (hardware typing and paste are forbidden)"
        }
    }

    fun snapshot(ok: Boolean = true, error: String? = null): StrictKeyboardResult = StrictKeyboardResult(
        ok = ok,
        error = error,
        protocol = ProtocolSerializer.serialize(inner.state.root),
        debugTree = inner.toDebugTree(),
        activeTab = sheetState.activeTab,
        validation = inner.validation(),
        metrics = StrictKeyboardMetrics(
            totalActions = totalActions,
            taps = taps,
            flicks = flicks,
            longPresses = longPresses,
            tabSwitches = tabSwitches,
            arrowMoves = arrowMoves,
            backspaces = backspaces,
            directSlotTaps = directSlotTaps,
        ),
    )

    private fun activeSpecs(): List<KeySpec> =
        MathKeyboardLayouts.rowsFor(sheetState.activeTab, locale, sheetState.isUppercase).flatMap { it.keys }

    private fun switchTo(target: KeyboardTab, lock: Boolean): String? {
        if (sheetState.activeTab == target && !lock) return null
        tabSwitches++
        sheetState = when {
            target == KeyboardTab.MAIN -> sheetState.copy(activeTab = KeyboardTab.MAIN, sheetLocked = false)
            lock -> KeyboardGeometry.onSheetKeyLongPress(sheetState, target)
            else -> KeyboardGeometry.onSheetKeyTap(sheetState, target, clockMs)
        }
        return null
    }

    private fun tapShift(): String? {
        if (sheetState.activeTab != KeyboardTab.ABC) {
            return "SHIFT is only available on TAB:ABC (current: ${sheetState.activeTab})"
        }
        taps++
        sheetState = KeyboardGeometry.onShiftTap(sheetState, clockMs)
        return null
    }

    private fun tapKeyId(name: String): String? {
        val keyId = parseKeyId(name) ?: return "unknown KeyId '$name'"
        val spec = activeSpecs().firstOrNull { it.keyId == keyId }
            ?: return "KeyId.$keyId is not visible on ${sheetState.activeTab}"
        if (spec.keyId == KeyId.SHIFT) return tapShift()
        taps++
        inner.dispatch(spec.primaryCommand())
        sheetState = KeyboardGeometry.onContentKeyCommitted(sheetState, spec.autoReturnSheet)
        return null
    }

    private fun tapAbcLetter(letter: String): String? {
        val spec = activeSpecs().firstOrNull { it.keyId == KeyId.VAR_CUSTOM && it.label == letter }
            ?: return "letter '$letter' is not visible on ${sheetState.activeTab} (uppercase=${sheetState.isUppercase})"
        taps++
        inner.dispatch(spec.primaryCommand())
        sheetState = KeyboardGeometry.onContentKeyCommitted(sheetState, spec.autoReturnSheet)
        return null
    }

    private fun flickKeyId(name: String): String? {
        val keyId = parseKeyId(name) ?: return "unknown KeyId '$name'"
        val spec = activeSpecs().firstOrNull { it.keyId == keyId }
            ?: return "KeyId.$keyId is not visible on ${sheetState.activeTab}"
        val flick = spec.flickUp ?: return "KeyId.$keyId has no flick-up variant on ${sheetState.activeTab}"
        flicks++
        inner.dispatch(flick.command())
        sheetState = KeyboardGeometry.onContentKeyCommitted(sheetState, spec.autoReturnSheet)
        return null
    }

    private fun flickAbcLetter(letter: String): String? {
        val spec = activeSpecs().firstOrNull { it.keyId == KeyId.VAR_CUSTOM && it.label.equals(letter, ignoreCase = true) }
            ?: return "letter '$letter' is not visible on ${sheetState.activeTab}"
        val flick = spec.flickUp ?: return "letter '$letter' has no flick-up Greek variant"
        flicks++
        inner.dispatch(flick.command())
        sheetState = KeyboardGeometry.onContentKeyCommitted(sheetState, spec.autoReturnSheet)
        return null
    }

    private fun longPressKey(arg: String): String? {
        val parts = arg.split(':')
        if (parts.size != 2) return "LP syntax must be LP:<KeyId>:<variantIdx>"
        val keyId = parseKeyId(parts[0]) ?: return "unknown KeyId '${parts[0]}'"
        val idx = parts[1].toIntOrNull() ?: return "invalid variant index '${parts[1]}'"
        val spec = activeSpecs().firstOrNull { it.keyId == keyId }
            ?: return "KeyId.$keyId is not visible on ${sheetState.activeTab}"
        val variants = spec.longPressVariants()
        val chosen = variants.getOrNull(idx)
            ?: return "KeyId.$keyId has ${variants.size} long-press variants (requested $idx)"
        longPresses++
        inner.dispatch(chosen.command())
        sheetState = KeyboardGeometry.onContentKeyCommitted(sheetState, spec.autoReturnSheet)
        return null
    }

    private fun executeControl(ctrl: String): String? {
        val cmd: EditorCommand = when (ctrl.uppercase()) {
            "LEFT" -> { arrowMoves++; EditorCommand.MoveLeft }
            "RIGHT" -> { arrowMoves++; EditorCommand.MoveRight }
            "UP" -> { arrowMoves++; EditorCommand.MoveUp }
            "DOWN" -> { arrowMoves++; EditorCommand.MoveDown }
            "BS", "BACKSPACE" -> { backspaces++; EditorCommand.Backspace }
            "CLEAR" -> { taps++; EditorCommand.ClearAll }
            "UNDO" -> { taps++; EditorCommand.Undo }
            "REDO" -> { taps++; EditorCommand.Redo }
            "ENTER", "NEXT_SLOT" -> {
                taps++
                val v = inner.validation()
                if (v is InputValidation.Incomplete && v.firstEmptySlot != null) {
                    EditorCommand.JumpNextSlot
                } else {
                    return null
                }
            }
            "SOLVE" -> return null
            "ADD_ROW" -> {
                taps++
                val caps = inner.capabilities()
                if (!caps.insideMatrix && !caps.insideSystem) return "ADD_ROW only available inside a matrix or system"
                if (caps.insideMatrix) EditorCommand.AddMatrixRow() else EditorCommand.AddSystemRow()
            }
            "ADD_COL" -> {
                taps++
                if (!inner.capabilities().insideMatrix) return "ADD_COL only available inside a matrix"
                EditorCommand.AddMatrixCol()
            }
            "REM_ROW" -> {
                taps++
                val caps = inner.capabilities()
                if (!caps.insideMatrix && !caps.insideSystem) return "REM_ROW only available inside a matrix or system"
                if (caps.insideMatrix) EditorCommand.RemoveMatrixRow else EditorCommand.RemoveSystemRow
            }
            "REM_COL" -> {
                taps++
                if (!inner.capabilities().insideMatrix) return "REM_COL only available inside a matrix"
                EditorCommand.RemoveMatrixCol
            }
            else -> return "unknown control '$ctrl'"
        }
        inner.dispatch(cmd)
        return null
    }

    private fun executeSlotTap(arg: String): String? {
        // Format: `root:idx` or `0_1.2_0:idx` where segments are `<nodeIdx>_<slotIdx>`.
        val colonIdx = arg.lastIndexOf(':')
        if (colonIdx <= 0) return "TAP_SLOT syntax must be TAP_SLOT:<path>:<index>"
        val pathRaw = arg.substring(0, colonIdx)
        val index = arg.substring(colonIdx + 1).toIntOrNull() ?: return "invalid slot index"
        val steps: List<SlotStep> = if (pathRaw == "root") {
            emptyList()
        } else {
            pathRaw.split('.').map { seg ->
                val pair = seg.split('_')
                if (pair.size != 2) return "invalid path segment '$seg'"
                val n = pair[0].toIntOrNull() ?: return "invalid node index in '$seg'"
                val s = pair[1].toIntOrNull() ?: return "invalid slot index in '$seg'"
                SlotStep(n, s)
            }
        }
        directSlotTaps++
        inner.dispatch(EditorCommand.TapSlot(SlotPath(steps), index))
        return null
    }

    private fun parseKeyId(raw: String): KeyId? = KeyId.entries.firstOrNull { it.name.equals(raw, ignoreCase = true) }

    companion object {
        /** Formats the active 3-tab mobile keyboard reference cleanly for callers. */
        fun describeLayout(locale: LocaleDto): String = buildString {
            for (tab in KeyboardTab.entries) {
                appendLine("## TAB:${tab.name} ($locale)")
                for ((rIdx, row) in MathKeyboardLayouts.rowsFor(tab, locale).withIndex()) {
                    val cells = row.keys.joinToString(" | ") { k ->
                        val id = if (k.keyId == KeyId.VAR_CUSTOM) "CHAR:${k.label}" else k.keyId.name
                        val flick = k.flickUp?.let { " ^${it.label}" }.orEmpty()
                        val lp = if (k.variants.isNotEmpty()) {
                            " LP[${k.variants.mapIndexed { i, v -> "$i:${v.label}" }.joinToString(",")}]"
                        } else {
                            ""
                        }
                        "$id('${k.label}'$flick$lp)"
                    }
                    appendLine("  Row ${rIdx + 1}: $cells")
                }
            }
        }
    }
}
