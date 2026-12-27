package org.rustmath.ui

import java.awt.image.BufferedImage
import java.io.ByteArrayOutputStream
import java.util.Base64
import javax.imageio.ImageIO
import kotlin.io.path.createTempDirectory
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class UiGoldensTest {
    @Test
    fun rejectsMissingScenesAndLostOrShiftedSignsWithoutUpdatingReferences() {
        val temp = createTempDirectory("ui-goldens").toFile()
        try {
            val refs = temp.resolve("references")
            val report = temp.resolve("reports")
            fun check(bytes: ByteArray) = verifyUiGoldens(mapOf("sign" to bytes), refs, report)
            val actual = sign(25)
            assertFailsWith<AssertionError> { check(actual) }
            assertContentEquals(actual, report.resolve("sign.png").readBytes())
            refs.mkdirs()
            val reference = refs.resolve("sign.webp")
            // Lossless WebP of the same 100x50 white sign on black. Skia's encoder is lossy at quality 100.
            val webp = Base64.getDecoder().decode("UklGRigAAABXRUJQVlA4TBwAAAAvY0AMAA8w//M///MfeBALJvOXTqEzov/pY5kH")
            reference.writeBytes(webp)
            check(actual)
            for (changed in listOf(sign(null), sign(24), sign(25, width = 90))) {
                assertFailsWith<AssertionError> { check(changed) }
                assertContentEquals(webp, reference.readBytes())
            }
            assertFailsWith<AssertionError> { check(sign(26)) }
            val diff = report.resolve("sign.diff.png")
            assertTrue(diff.isFile)
            check(actual)
            assertTrue(!diff.exists())
            refs.resolve("unused.webp").writeBytes(webp)
            assertFailsWith<AssertionError> { check(actual) }
            assertFailsWith<IllegalArgumentException> { verifyUiGoldens(emptyMap(), refs, report) }
        } finally {
            temp.deleteRecursively()
        }
    }

    private fun sign(y: Int?, width: Int = 100): ByteArray {
        val frame = BufferedImage(width, 50, BufferedImage.TYPE_INT_RGB)
        if (y != null) for (x in 32..47) frame.setRGB(x, y, 0xffffff)
        val stream = ByteArrayOutputStream()
        ImageIO.write(frame, "png", stream)
        return stream.toByteArray()
    }
}
