package org.rustmath.ui.motion

import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.SheetState
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.DisposableEffect
import androidx.compose.runtime.Stable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue

/** Tracks the currently shown modal sheet so the app shell can recede while it moves. */
@OptIn(ExperimentalMaterial3Api::class)
@Stable
class SheetTransitionTracker {
    internal var active: SheetState? by mutableStateOf(null)

    /** `true` only while the active sheet animates between anchors (`0 < progress < 1`). */
    fun inTransition(): Boolean {
        val sheet = active ?: return false
        return sheet.currentValue != sheet.targetValue
    }

    /** `true` while any sheet is mounted above the app shell. */
    val hasActiveSheet: Boolean get() = active != null
}

/** Creates a sheet state registered with [tracker] for as long as the sheet is composed. */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun rememberTrackedSheetState(
    tracker: SheetTransitionTracker,
    skipPartiallyExpanded: Boolean = false,
): SheetState {
    val state = rememberModalBottomSheetState(skipPartiallyExpanded = skipPartiallyExpanded)
    DisposableEffect(state, tracker) {
        tracker.active = state
        onDispose { if (tracker.active === state) tracker.active = null }
    }
    return state
}
