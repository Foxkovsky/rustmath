package org.rustmath.ui.keyboard

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.text.BasicText
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.TransformOrigin
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.input.pointer.PointerId
import androidx.compose.ui.layout.layout
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.CustomAccessibilityAction
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.clearAndSetSemantics
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.customActions
import androidx.compose.ui.semantics.onClick
import androidx.compose.ui.semantics.role
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.TextUnit
import androidx.compose.ui.window.Popup
import androidx.compose.ui.window.PopupProperties
import kotlin.math.roundToInt
import org.rustmath.editor.headless.KeyId
import org.rustmath.editor.headless.KeySpec
import org.rustmath.editor.headless.KeyStyle
import org.rustmath.editor.headless.KeyVariant
import org.rustmath.ui.theme.FluidElevation
import org.rustmath.ui.theme.FluidEmphasis
import org.rustmath.ui.theme.FluidShapes
import org.rustmath.ui.theme.FluidSize
import org.rustmath.ui.theme.FluidSpacing
import org.rustmath.ui.theme.KeyboardMetrics
import org.rustmath.ui.theme.LocalSemanticColors
import org.rustmath.ui.theme.MathTextSize
import org.rustmath.ui.theme.ensureForeground

private val WRAPPER_KEY_IDS = setOf(
    KeyId.FRACTION, KeyId.SQRT, KeyId.CUBE_ROOT, KeyId.NTH_ROOT,
    KeyId.SQUARE, KeyId.POWER, KeyId.CUBE, KeyId.RECIPROCAL,
    KeyId.LPAREN, KeyId.ABS, KeyId.LN, KeyId.EXP_E, KeyId.LOG10, KeyId.LOG2, KeyId.LOG_BASE,
    KeyId.SIN, KeyId.COS, KeyId.TAN, KeyId.COT, KeyId.SEC, KeyId.CSC,
    KeyId.ASIN, KeyId.ACOS, KeyId.ATAN, KeyId.ACOT,
    KeyId.SINH, KeyId.COSH, KeyId.TANH,
    KeyId.REAL_PART, KeyId.IMAG_PART, KeyId.CONJUGATE, KeyId.DET,
)

internal data class ActiveKeyPress(
    val pointerId: PointerId,
    val slotId: Int,
    val hitBox: KeyHitBox,
    val downPos: Offset,
    val flickActive: Boolean = false,
    val popupOpen: Boolean = false,
    val popupLeftPx: Float = 0f,
    val popupItemWidthPx: Float = 0f,
    val popupSelectedIndex: Int = 0,
)

@Composable
internal fun KeyCapCell(
    spec: KeySpec,
    isPressed: Boolean,
    isFlickActive: Boolean,
    selectionActive: Boolean,
    shiftMode: ShiftMode,
    onAccessibilityClick: (KeyVariant?) -> Unit,
    modifier: Modifier = Modifier,
) {
    val isShiftLocked = spec.keyId == KeyId.SHIFT && shiftMode == ShiftMode.LOCKED
    val isShiftOn = spec.keyId == KeyId.SHIFT && shiftMode != ShiftMode.OFF
    val highlightWrapper = selectionActive && spec.keyId in WRAPPER_KEY_IDS

    val bg = when {
        isPressed -> MaterialTheme.colorScheme.secondaryContainer
        isShiftOn || highlightWrapper -> MaterialTheme.colorScheme.primaryContainer
        spec.style == KeyStyle.DIGIT -> LocalSemanticColors.current.raisedSurface
        spec.style == KeyStyle.OPERATOR -> LocalSemanticColors.current.operatorKey
        else -> LocalSemanticColors.current.functionKey
    }
    val fg = when {
        isPressed -> MaterialTheme.colorScheme.onSecondaryContainer
        isShiftOn || highlightWrapper -> MaterialTheme.colorScheme.onPrimaryContainer
        else -> MaterialTheme.colorScheme.onSurface
    }
    val hint = FluidEmphasis.hintOn(bg, fg)
    val fontSize = when {
        spec.label.length >= 5 -> KeyboardMetrics.Compact
        spec.label.length >= 4 -> KeyboardMetrics.LongFunction
        spec.label.length == 3 -> KeyboardMetrics.Function
        else -> KeyboardMetrics.Glyph
    }

    Box(
        modifier = modifier
            .height(FluidSize.TouchTarget)
            .clip(FluidShapes.Key)
            .background(bg)
            .then(
                if (isShiftLocked) Modifier.border(KeyboardMetrics.LockStroke, MaterialTheme.colorScheme.primary, FluidShapes.Key)
                else Modifier,
            )
            .clearAndSetSemantics {
                contentDescription = spec.contentDescription
                role = Role.Button
                onClick {
                    onAccessibilityClick(null)
                    true
                }
                if (spec.flickUp != null || spec.variants.isNotEmpty()) {
                    customActions = (listOfNotNull(spec.flickUp) + spec.variants)
                        .distinctBy { it.command() }
                        .map { variant ->
                            CustomAccessibilityAction(variant.contentDescription) {
                                onAccessibilityClick(variant)
                                true
                            }
                        }
                }
            },
    ) {
        Column(
            modifier = Modifier.matchParentSize(),
            horizontalAlignment = Alignment.CenterHorizontally,
        ) {
            val letter = spec.keyId == KeyId.VAR_CUSTOM
            val flick = spec.flickUp
            if (flick != null) {
                KeyGlyphContent(
                    keyId = flick.keyId,
                    label = flick.label,
                    color = if (isFlickActive) ensureForeground(bg, MaterialTheme.colorScheme.primary) else hint,
                    fontSize = KeyboardMetrics.MinText,
                    fontWeight = if (isFlickActive) FontWeight.Bold else FontWeight.Medium,
                    iconHeight = KeyboardMetrics.HintIcon,
                    modifier = Modifier.align(Alignment.End)
                        .padding(top = KeyboardMetrics.HintInset, start = FluidSpacing.Tight, end = FluidSpacing.Tight)
                        .height(KeyboardMetrics.HintHeight),
                )
            } else if (letter) {
                // All letters share a baseline, including those without a Greek alternate.
                Spacer(Modifier.height(KeyboardMetrics.HintHeight + KeyboardMetrics.HintInset))
            }
            val bottom = when {
                spec.variants.isNotEmpty() -> KeyboardMetrics.VariantInset
                flick != null || letter -> FluidSpacing.Tight
                else -> FluidSpacing.None
            }
            val side = if (letter) KeyboardMetrics.LabelInset else FluidSpacing.Tight
            Box(
                modifier = Modifier.weight(1f).padding(horizontal = side).padding(bottom = bottom),
                contentAlignment = Alignment.Center,
            ) {
                KeyGlyphContent(
                    keyId = spec.keyId,
                    label = spec.label,
                    color = if (isFlickActive) hint else fg,
                    fontSize = fontSize,
                    fontWeight = if (spec.style == KeyStyle.DIGIT) FontWeight.SemiBold else FontWeight.Medium,
                    iconHeight = FluidSize.Icon,
                )
            }
        }
        if (spec.variants.isNotEmpty()) {
            Canvas(
                Modifier.align(Alignment.BottomEnd)
                    .padding(end = KeyboardMetrics.HintSide, bottom = FluidSpacing.Tight)
                    .size(KeyboardMetrics.VariantDotsWidth, FluidSize.Stroke),
            ) {
                repeat(3) { drawCircle(hint, size.height / 2f, Offset(size.width * (it + 0.5f) / 3, center.y)) }
            }
        }
    }
}

@Composable
internal fun KeyPreviewBubble(
    press: ActiveKeyPress,
    surfaceWidthPx: Float,
) {
    val density = LocalDensity.current
    val bubblePx = with(density) { KeyboardMetrics.Preview.toPx() }
    val gapPx = with(density) { KeyboardMetrics.PopupGap.toPx() }
    val marginPx = with(density) { KeyboardMetrics.PopupMargin.toPx() }
    val leftPx = KeyboardGeometry.computePopupLeftPx(press.hitBox.rect.center.x, bubblePx, surfaceWidthPx, marginPx)
    val topPx = press.hitBox.rect.top - bubblePx - gapPx
    val activeFlick = press.hitBox.spec.flickUp?.takeIf { press.flickActive }
    val activeKeyId = activeFlick?.keyId ?: press.hitBox.spec.keyId
    val text = activeFlick?.label ?: press.hitBox.spec.label

    Popup(
        alignment = Alignment.TopStart,
        offset = IntOffset(leftPx.roundToInt(), topPx.roundToInt()),
        properties = PopupProperties(focusable = false),
    ) {
        Surface(
            shape = FluidShapes.Popup,
            color = MaterialTheme.colorScheme.inverseSurface,
            shadowElevation = FluidElevation.Popup,
            modifier = Modifier.size(KeyboardMetrics.Preview),
        ) {
            Box(contentAlignment = Alignment.Center) {
                KeyGlyphContent(
                    keyId = activeKeyId,
                    label = text,
                    color = MaterialTheme.colorScheme.inverseOnSurface,
                    fontSize = if (text.length >= 4) MathTextSize.Detail else KeyboardMetrics.PreviewText,
                    fontWeight = FontWeight.Bold,
                    iconHeight = FluidSize.Icon,
                )
            }
        }
    }
}

@Composable
internal fun VariantSlidePopup(press: ActiveKeyPress) {
    val density = LocalDensity.current
    val itemWidth = with(density) { press.popupItemWidthPx.toDp() }
    val itemHeightPx = with(density) { FluidSize.TouchTarget.roundToPx().toFloat() }
    val padPx = with(density) { KeyboardMetrics.PopupPadding.roundToPx().toFloat() }
    val gapPx = with(density) { KeyboardMetrics.PopupGap.toPx() }
    val topPx = press.hitBox.rect.top - (itemHeightPx + padPx * 2f) - gapPx

    Popup(
        alignment = Alignment.TopStart,
        offset = IntOffset(press.popupLeftPx.roundToInt(), topPx.roundToInt()),
        properties = PopupProperties(focusable = false),
    ) {
        Surface(
            shape = FluidShapes.Popup,
            color = LocalSemanticColors.current.keyboardBase,
            tonalElevation = FluidElevation.Flat,
            shadowElevation = FluidElevation.Popup,
        ) {
            Row(modifier = Modifier.padding(KeyboardMetrics.PopupPadding)) {
                press.hitBox.spec.longPressVariants().forEachIndexed { idx, variant ->
                    val selected = idx == press.popupSelectedIndex
                    Box(
                        contentAlignment = Alignment.Center,
                        modifier = Modifier
                            .size(width = itemWidth, height = FluidSize.TouchTarget)
                            .clip(FluidShapes.KeyInner)
                            .background(
                                if (selected) MaterialTheme.colorScheme.primary
                                else LocalSemanticColors.current.raisedSurface,
                            ),
                    ) {
                        KeyGlyphContent(
                            keyId = variant.keyId,
                            label = variant.label,
                            color = if (selected) MaterialTheme.colorScheme.onPrimary else MaterialTheme.colorScheme.onSurface,
                            fontSize = if (variant.label.length >= 4) KeyboardMetrics.LongFunction else MathTextSize.Inline,
                            fontWeight = FontWeight.SemiBold,
                            iconHeight = FluidSize.Icon,
                        )
                    }
                }
            }
        }
    }
}

@Composable
private fun KeyGlyphContent(
    keyId: KeyId,
    label: String,
    color: Color,
    fontSize: TextUnit,
    fontWeight: FontWeight,
    iconHeight: Dp,
    modifier: Modifier = Modifier,
) {
    when (keyId) {
        KeyId.FRACTION -> FractionKeyIcon(mixed = false, color = color, heightDp = iconHeight, modifier = modifier)
        KeyId.MIXED_FRACTION -> FractionKeyIcon(mixed = true, color = color, heightDp = iconHeight, modifier = modifier)
        else -> KeyText(label, color, fontSize, fontWeight, modifier)
    }
}

@Composable
internal fun KeyText(
    label: String,
    color: Color,
    fontSize: TextUnit,
    fontWeight: FontWeight,
    modifier: Modifier = Modifier,
) {
    BasicText(
        text = label,
        modifier = modifier.fitKeyLabel(),
        style = TextStyle(
            color = color,
            fontFamily = MaterialTheme.typography.labelLarge.fontFamily,
            // The slot centers each complete run. Origin-relative alignment avoids an infinite
            // right edge during natural-size measurement of Arabic labels on Skia.
            textAlign = TextAlign.Left,
            fontSize = fontSize,
            fontWeight = fontWeight,
        ),
        maxLines = 1,
        softWrap = false,
    )
}

/**
 * Measure the complete glyph once at the requested system scale. In a fixed key slot even
 * the smallest text role may be too tall or too wide. Fit only the ink, keeping hit testing,
 * the baseline of the keyboard, the preview and the accessible name independent of the fit.
 */
private fun Modifier.fitKeyLabel() = layout { measurable, bounds ->
    val label = measurable.measure(Constraints())
    val scale = minOf(
        1f,
        bounds.maxWidth.toFloat() / label.width.coerceAtLeast(1),
        bounds.maxHeight.toFloat() / label.height.coerceAtLeast(1),
    )
    val width = (label.width * scale).roundToInt().coerceIn(bounds.minWidth, bounds.maxWidth)
    val height = (label.height * scale).roundToInt().coerceIn(bounds.minHeight, bounds.maxHeight)
    layout(width, height) {
        val x = ((width - label.width * scale) / 2f).roundToInt()
        val y = ((height - label.height * scale) / 2f).roundToInt()
        if (scale == 1f) {
            label.place(x, y)
        } else {
            label.placeWithLayer(x, y) {
                transformOrigin = TransformOrigin(0f, 0f)
                scaleX = scale
                scaleY = scale
            }
        }
    }
}

/**
 * Vector key-cap glyph for simple (`□` over `□`) and mixed (`□` beside `□` over `□`) fractions
 * so the numerator always sits vertically above the denominator across caps, popups, and hints.
 */
@Composable
private fun FractionKeyIcon(
    mixed: Boolean,
    color: Color,
    heightDp: Dp,
    modifier: Modifier = Modifier,
) {
    val widthDp = if (mixed) heightDp * 1.24f else heightDp * 0.80f
    Canvas(modifier = modifier.size(width = widthDp, height = heightDp)) {
        val h = size.height
        val cy = h * 0.5f
        val boxStroke = (h * 0.065f).coerceIn(KeyboardMetrics.MinSlotStroke.toPx(), KeyboardMetrics.MaxSlotStroke.toPx())
        val barStroke = (h * 0.075f).coerceIn(FluidSize.Hairline.toPx(), KeyboardMetrics.MaxBarStroke.toPx())
        val corner = CornerRadius(h * 0.075f, h * 0.075f)
        val fill = color.copy(alpha = FluidEmphasis.SlotFill)

        fun drawSlotBox(left: Float, top: Float, width: Float, height: Float) {
            drawRoundRect(fill, Offset(left, top), Size(width, height), corner)
            drawRoundRect(color, Offset(left, top), Size(width, height), corner, style = Stroke(boxStroke))
        }

        val barW: Float
        val boxW: Float
        val boxH: Float
        val fracCx: Float
        if (mixed) {
            val wholeW = h * 0.36f
            val wholeH = h * 0.48f
            val wholeLeft = h * 0.05f
            drawSlotBox(wholeLeft, cy - wholeH * 0.5f, wholeW, wholeH)
            barW = h * 0.60f
            boxW = h * 0.38f
            boxH = h * 0.32f
            fracCx = wholeLeft + wholeW + h * 0.11f + barW * 0.5f
        } else {
            barW = h * 0.68f
            boxW = h * 0.42f
            boxH = h * 0.34f
            fracCx = size.width * 0.5f
        }

        val gap = h * 0.095f
        drawSlotBox(fracCx - boxW * 0.5f, cy - gap - boxH, boxW, boxH)
        drawLine(
            color = color,
            start = Offset(fracCx - barW * 0.5f, cy),
            end = Offset(fracCx + barW * 0.5f, cy),
            strokeWidth = barStroke,
            cap = StrokeCap.Round,
        )
        drawSlotBox(fracCx - boxW * 0.5f, cy + gap, boxW, boxH)
    }
}
