package org.rustmath.ui.glass

import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.SheetState
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.RectangleShape
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.launch
import org.rustmath.ui.components.CloseIconButton
import org.rustmath.ui.i18n.UiStrings
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidGlass
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.LocalIsDarkTheme
import org.rustmath.ui.theme.SyncSystemBars

/** A double tap, back and a choice can race. Commit exactly one choice after a successful hide. */
@OptIn(ExperimentalMaterial3Api::class)
internal class SheetExit(
    private val sheet: SheetState,
    private val scope: CoroutineScope,
    private val onDismiss: () -> Unit,
) {
    private var closing = false
    private var dismissed = false

    fun dismiss() {
        if (dismissed) return
        dismissed = true
        onDismiss()
    }

    fun close(afterClose: () -> Unit = {}) {
        if (closing || dismissed) return
        closing = true
        scope.launch {
            try {
                sheet.hide()
                if (!sheet.isVisible && !dismissed) {
                    dismiss()
                    afterClose()
                }
            } finally {
                closing = false
            }
        }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
internal fun FluidModalBottomSheet(
    title: String,
    strings: UiStrings,
    onDismissRequest: () -> Unit,
    sheetState: SheetState,
    content: @Composable (SheetExit) -> Unit,
) {
    val dark = LocalIsDarkTheme.current
    val colors = MaterialTheme.colorScheme
    val opacity = FluidGlass.opacity(dark, LocalGlassTier.current == GlassTier.TINTED_TRANSLUCENT)
    val scope = rememberCoroutineScope()
    val onDismiss = rememberUpdatedState(onDismissRequest)
    val exit = remember(sheetState, scope) { SheetExit(sheetState, scope) { onDismiss.value() } }
    ModalBottomSheet(
        onDismissRequest = exit::dismiss,
        sheetState = sheetState,
        shape = FluidShapes.Sheet,
        containerColor = colors.surfaceContainerLow.copy(alpha = opacity),
        contentColor = colors.onSurface,
    ) {
        // Material sets the icon appearance only once when it creates the dialog window.
        SyncSystemBars(dark)
        // Material owns the curved outline and the accessible drag handle above this content.
        // Keep the grain, without drawing a second rectangular rim around the inner column.
        Column(
            modifier = Modifier.fillMaxWidth().opticalGlassChrome(
                shape = RectangleShape,
                tint = Color.Transparent,
                darkTheme = dark,
                physicalHairlinePx = 0f,
                clip = false,
            ),
        ) {
            SheetHeader(title, strings.close) { exit.close() }
            content(exit)
        }
    }
}

@Composable
private fun SheetHeader(title: String, closeLabel: String, onClose: () -> Unit) {
    Row(
        verticalAlignment = Alignment.CenterVertically,
        modifier = Modifier.fillMaxWidth().padding(start = FluidSpacing.Screen, end = FluidSpacing.Small),
    ) {
        Text(
            text = title,
            style = MaterialTheme.typography.titleLarge,
            modifier = Modifier.weight(1f).semantics { heading() },
        )
        CloseIconButton(closeLabel, onClose)
    }
    HorizontalDivider(
        color = MaterialTheme.colorScheme.outlineVariant.copy(alpha = FluidEmphasis.Divider),
        modifier = Modifier.padding(horizontal = FluidSpacing.Screen),
    )
}
