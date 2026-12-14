package org.rustmath.android

import android.os.Bundle
import android.view.KeyEvent
import android.view.MotionEvent
import androidx.activity.ComponentActivity
import androidx.activity.compose.setContent
import androidx.activity.enableEdgeToEdge
import org.rustmath.state.LocalStorage
import org.rustmath.ui.RustMathApp
import org.rustmath.ui.glass.resumePlatformGlassCaches
import org.rustmath.ui.glass.trimPlatformGlassCaches

class MainActivity : ComponentActivity() {
    private var refreshVoter: HighRefreshRateVoter? = null

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        enableEdgeToEdge()
        LocalStorage.init(applicationContext.filesDir)
        val voter = HighRefreshRateVoter(this)
        refreshVoter = voter
        setContent {
            RustMathApp()
        }
        voter.attach()
        scheduleFallbackFontWarmup(this)
    }

    override fun onAttachedToWindow() {
        super.onAttachedToWindow()
        selectPreferredHighRefreshMode(this)
        refreshVoter?.onAttachedToWindow()
    }

    override fun onStart() {
        super.onStart()
        resumePlatformGlassCaches()
        selectPreferredHighRefreshMode(this)
        refreshVoter?.onStart()
    }

    override fun onStop() {
        refreshVoter?.onStop()
        if (!isChangingConfigurations) {
            // Release cached GPU blur/backdrop targets directly on stop; OEMs may suppress onTrimMemory.
            trimPlatformGlassCaches()
        }
        super.onStop()
    }

    override fun onDestroy() {
        refreshVoter?.onDestroy()
        refreshVoter = null
        super.onDestroy()
    }

    override fun dispatchTouchEvent(ev: MotionEvent?): Boolean {
        refreshVoter?.onTouchEvent(ev)
        return super.dispatchTouchEvent(ev)
    }

    override fun dispatchKeyEvent(event: KeyEvent): Boolean {
        refreshVoter?.onKeyEvent()
        return super.dispatchKeyEvent(event)
    }
}
