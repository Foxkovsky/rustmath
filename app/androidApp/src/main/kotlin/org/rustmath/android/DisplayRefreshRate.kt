package org.rustmath.android

import android.app.Activity
import android.graphics.Paint
import android.os.Build
import android.os.SystemClock
import android.view.Choreographer
import android.view.Display
import android.view.MotionEvent
import android.view.View
import android.view.ViewConfiguration
import android.view.ViewGroup
import androidx.annotation.RequiresApi
import java.util.concurrent.atomic.AtomicBoolean
import kotlin.math.abs

private const val TAP_VOTE_HOLD_MS = 240L
private const val DRAG_VOTE_HOLD_MS = 350L
private const val FLING_VOTE_HOLD_MS = 1_400L
private const val KEY_VOTE_HOLD_MS = 350L
private val fontWarmupDone = AtomicBoolean(false)

/**
 * Selects the highest refresh-rate display mode matching the active physical resolution so
 * multi-resolution panels never change resolution when opting into 90/120 Hz. Always pins
 * `preferredDisplayModeId` whenever it differs from [best.modeId], even if launch touch-boost
 * already placed `display.mode` at max Hz, and updates cleanly across foldable/display switches.
 */
internal fun selectPreferredHighRefreshMode(activity: Activity) {
    val display = resolveDisplay(activity) ?: return
    val current = display.mode ?: return
    val best = display.supportedModes
        .filter { it.physicalWidth == current.physicalWidth && it.physicalHeight == current.physicalHeight }
        .maxByOrNull { it.refreshRate }
        ?: return
    val attrs = activity.window.attributes
    if (attrs.preferredDisplayModeId != best.modeId) {
        attrs.preferredDisplayModeId = best.modeId
        activity.window.attributes = attrs
    }
}

/**
 * Per-window Android 15+ (API 35+) high-refresh-rate voter.
 *
 * Attaches one backgroundless `1x1` view (`alpha = 1f` to avoid ARR visibility culling) to the
 * activity content root (never a static map). Requests the display's actual maximum refresh rate
 * only while an interaction/fling is active and resets to `REQUESTED_FRAME_RATE_CATEGORY_DEFAULT`
 * at rest or when stopped so incidental idle redraws do not hold max Hz.
 */
internal class HighRefreshRateVoter(private val activity: Activity) {
    private var voterView: View? = null
    private var maxRefreshHz: Float = 0f
    private var voteUntilUptimeMs: Long = 0L
    private var started: Boolean = false
    private var ticking: Boolean = false
    private var downX: Float = 0f
    private var downY: Float = 0f
    private var movedBeyondSlop: Boolean = false
    private val touchSlopPx: Float by lazy(LazyThreadSafetyMode.NONE) {
        ViewConfiguration.get(activity).scaledTouchSlop.toFloat()
    }

    private val pulseRunnable: Runnable = object : Runnable {
        override fun run() {
            val view = voterView
            if (!started || SystemClock.uptimeMillis() >= voteUntilUptimeMs || view == null || !view.isAttachedToWindow) {
                ticking = false
                if (view != null && Build.VERSION.SDK_INT >= 35) {
                    Api35FrameRateHelpers.clearRequestedRate(view)
                }
                return
            }
            view.invalidate()
            view.postOnAnimation(this)
        }
    }

    private val attachListener = object : View.OnAttachStateChangeListener {
        override fun onViewAttachedToWindow(v: View) {
            refreshDisplayRate()
            if (started && SystemClock.uptimeMillis() < voteUntilUptimeMs && !ticking) {
                startVoting(v)
            }
        }

        override fun onViewDetachedFromWindow(v: View) {
            stopVoting(v)
        }
    }

    fun attach() {
        if (Build.VERSION.SDK_INT < 35) return
        if (voterView != null) return
        val content = activity.findViewById<ViewGroup>(android.R.id.content) ?: return
        val pixel = View(activity).apply {
            importantForAccessibility = View.IMPORTANT_FOR_ACCESSIBILITY_NO
            isClickable = false
            isFocusable = false
            layoutParams = ViewGroup.LayoutParams(1, 1)
            addOnAttachStateChangeListener(attachListener)
        }
        refreshDisplayRate()
        content.addView(pixel)
        voterView = pixel
    }

    fun onAttachedToWindow() {
        refreshDisplayRate()
    }

    fun onStart() {
        started = true
        refreshDisplayRate()
    }

    fun onStop() {
        started = false
        voterView?.let(::stopVoting)
    }

    fun onDestroy() {
        onStop()
        val view = voterView
        voterView = null
        if (view != null) {
            view.removeOnAttachStateChangeListener(attachListener)
            (view.parent as? ViewGroup)?.removeView(view)
        }
    }

    fun onTouchEvent(ev: MotionEvent?) {
        if (ev == null) return
        when (ev.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                downX = ev.x
                downY = ev.y
                movedBeyondSlop = false
                pulseInteraction(TAP_VOTE_HOLD_MS)
            }
            MotionEvent.ACTION_MOVE -> {
                if (!movedBeyondSlop && (abs(ev.x - downX) > touchSlopPx || abs(ev.y - downY) > touchSlopPx)) {
                    movedBeyondSlop = true
                }
                pulseInteraction(DRAG_VOTE_HOLD_MS)
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                // Only drags/flings need an extended 120 Hz hold; short taps settle in ~240ms.
                pulseInteraction(if (movedBeyondSlop) FLING_VOTE_HOLD_MS else TAP_VOTE_HOLD_MS)
                movedBeyondSlop = false
            }
            else -> pulseInteraction(TAP_VOTE_HOLD_MS)
        }
    }

    fun onKeyEvent() {
        pulseInteraction(KEY_VOTE_HOLD_MS)
    }

    fun pulseInteraction(durationMs: Long = TAP_VOTE_HOLD_MS) {
        if (Build.VERSION.SDK_INT < 35 || !started) return
        val view = voterView ?: return
        val target = SystemClock.uptimeMillis() + durationMs.coerceAtLeast(100L)
        if (target > voteUntilUptimeMs) voteUntilUptimeMs = target
        if (!ticking && view.isAttachedToWindow) {
            startVoting(view)
        }
    }

    private fun startVoting(view: View) {
        if (Build.VERSION.SDK_INT < 35) return
        ticking = true
        Api35FrameRateHelpers.applyRequestedRate(view, maxRefreshHz)
        view.postOnAnimation(pulseRunnable)
    }

    private fun stopVoting(view: View) {
        ticking = false
        view.removeCallbacks(pulseRunnable)
        if (Build.VERSION.SDK_INT >= 35) {
            Api35FrameRateHelpers.clearRequestedRate(view)
        }
    }

    private fun refreshDisplayRate() {
        if (Build.VERSION.SDK_INT < 35) return
        val hz = resolveMaxRefreshRate(activity)
        if (hz > 0f) maxRefreshHz = hz
    }
}

/**
 * Waits two VSync frames after the first draw so cold-start rendering is never contended, then
 * warms up system math and fallback glyphs once on a short-lived daemon thread (zero leaked pool).
 */
internal fun scheduleFallbackFontWarmup(activity: Activity) {
    if (fontWarmupDone.get()) return
    val choreographer = Choreographer.getInstance()
    choreographer.postFrameCallback {
        if (activity.isFinishing || activity.isDestroyed) return@postFrameCallback
        choreographer.postFrameCallback {
            if (activity.isFinishing || activity.isDestroyed) return@postFrameCallback
            if (fontWarmupDone.compareAndSet(false, true)) {
                Thread(
                    { Paint().measureText("∑∫√π∞±≤≥≠∈ℝℂ∂Δλμあ漢한😀") },
                    "rustmath-font-warmup",
                ).apply { isDaemon = true }.start()
            }
        }
    }
}

@Suppress("DEPRECATION")
private fun resolveDisplay(activity: Activity): Display? =
    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
        Api30DisplayHelpers.display(activity)
    } else {
        activity.windowManager.defaultDisplay
    }

private fun resolveMaxRefreshRate(activity: Activity): Float {
    val display = resolveDisplay(activity) ?: return 0f
    val current = display.mode ?: return 0f
    return display.supportedModes
        .filter { it.physicalWidth == current.physicalWidth && it.physicalHeight == current.physicalHeight }
        .maxOfOrNull { it.refreshRate }
        ?.takeIf { it > 0f }
        ?: 0f
}

@RequiresApi(Build.VERSION_CODES.R)
private object Api30DisplayHelpers {
    fun display(activity: Activity): Display? = activity.display
}

@RequiresApi(35)
private object Api35FrameRateHelpers {
    fun applyRequestedRate(view: View, maxRefreshHz: Float) {
        view.requestedFrameRate = if (maxRefreshHz > 0f) {
            maxRefreshHz
        } else {
            View.REQUESTED_FRAME_RATE_CATEGORY_HIGH
        }
    }

    fun clearRequestedRate(view: View) {
        view.requestedFrameRate = View.REQUESTED_FRAME_RATE_CATEGORY_DEFAULT
    }
}
