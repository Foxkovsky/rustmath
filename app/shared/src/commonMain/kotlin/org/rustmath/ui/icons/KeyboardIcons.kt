package org.rustmath.ui.icons

internal object KeyboardIcons {
    val Backspace = lineIcon("Backspace") {
        moveTo(8f, 5f)
        lineTo(21f, 5f)
        lineTo(21f, 19f)
        lineTo(8f, 19f)
        lineTo(2f, 12f)
        close()
        moveTo(11f, 9.5f)
        lineTo(16f, 14.5f)
        moveTo(16f, 9.5f)
        lineTo(11f, 14.5f)
    }
    val Enter = lineIcon("Enter") {
        moveTo(20f, 5f)
        lineTo(20f, 14f)
        lineTo(4f, 14f)
        moveTo(9f, 9f)
        lineTo(4f, 14f)
        lineTo(9f, 19f)
    }
    val NextSlot = lineIcon("NextSlot") {
        moveTo(2f, 12f)
        lineTo(10f, 12f)
        moveTo(6f, 8f)
        lineTo(10f, 12f)
        lineTo(6f, 16f)
        moveTo(14f, 7f)
        lineTo(22f, 7f)
        lineTo(22f, 17f)
        lineTo(14f, 17f)
        close()
    }
    val Vertical = lineIcon("MoveVertically") {
        moveTo(12f, 3f)
        lineTo(12f, 21f)
        moveTo(8f, 7f)
        lineTo(12f, 3f)
        lineTo(16f, 7f)
        moveTo(8f, 17f)
        lineTo(12f, 21f)
        lineTo(16f, 17f)
    }
}
