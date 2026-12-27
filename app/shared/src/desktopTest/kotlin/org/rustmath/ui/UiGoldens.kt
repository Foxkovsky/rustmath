package org.rustmath.ui

import java.awt.image.BufferedImage
import java.io.File
import javax.imageio.ImageIO
import kotlin.math.abs
import org.jetbrains.skia.Bitmap
import org.jetbrains.skia.Image
import org.jetbrains.skia.ImageInfo

/** Decode both codecs into the same raster. Encoder metadata and compression never enter the comparison. */
private class Pixels(val width: Int, val height: Int, val bytes: ByteArray)

private fun pixels(encoded: ByteArray): Pixels = Image.makeFromEncoded(encoded).use { image ->
    Bitmap.makeFromImage(image).use { bitmap ->
        val info = ImageInfo.makeN32Premul(image.width, image.height)
        Pixels(image.width, image.height, requireNotNull(bitmap.readPixels(info)))
    }
}

private fun difference(expected: Pixels, actual: Pixels, output: File): String? {
    val w = actual.width
    val h = actual.height
    if (expected.width != w || expected.height != h) {
        return "expected ${expected.width}x${expected.height}, got ${w}x$h"
    }
    if (expected.bytes.contentEquals(actual.bytes)) return null

    // Allow sparse rounding at antialiased edges, never a lost glyph or a shifted rule.
    var changed = 0
    var largest = 0
    val diff = BufferedImage(w, h, BufferedImage.TYPE_INT_RGB)
    for (index in 0 until w * h) {
        var delta = 0
        for (c in index * 4 until index * 4 + 4) {
            val a = expected.bytes[c].toInt() and 255
            val b = actual.bytes[c].toInt() and 255
            delta = maxOf(delta, abs(a - b))
        }
        if (delta == 0) continue
        changed++
        largest = maxOf(largest, delta)
        diff.setRGB(index % w, index / w, if (delta > 2) 0xff384b else 0xffd34d)
    }
    if (largest <= 2 && changed <= w * h / 1000) return null
    ImageIO.write(diff, "png", output)
    return "$changed changed pixels, maximum channel difference $largest"
}

/** Save all candidates on every run. Only reviewed lossless images enter the reference directory. */
internal fun verifyUiGoldens(frames: Map<String, ByteArray>, references: File, report: File) {
    require(frames.isNotEmpty())
    report.mkdirs()
    val errors = mutableListOf<String>()
    for ((id, bytes) in frames) {
        report.resolve("$id.png").writeBytes(bytes)
        val reference = references.resolve("$id.webp")
        val diff = report.resolve("$id.diff.png")
        diff.delete()
        if (!reference.isFile) {
            errors.add("$id missing reference")
            continue
        }
        val mismatch = difference(pixels(reference.readBytes()), pixels(bytes), diff)
        if (mismatch != null) errors.add("$id $mismatch")
    }
    for (file in references.listFiles().orEmpty()) {
        if (file.extension == "webp" && file.nameWithoutExtension !in frames) {
            errors.add("${file.name} missing scene")
        }
    }
    if (errors.isNotEmpty()) {
        throw AssertionError(errors.joinToString("\n", prefix = "Review images in $report\n"))
    }
}
