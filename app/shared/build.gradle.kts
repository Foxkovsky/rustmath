import java.nio.file.Files
import org.jetbrains.kotlin.gradle.dsl.JvmTarget

plugins {
    alias(libs.plugins.kotlinMultiplatform)
    alias(libs.plugins.androidLibrary)
    alias(libs.plugins.composeMultiplatform)
    alias(libs.plugins.composeCompiler)
    alias(libs.plugins.kotlinSerialization)
}

kotlin {
    sourceSets.all {
        languageSettings.optIn("kotlinx.serialization.ExperimentalSerializationApi")
    }

    androidTarget {
        compilerOptions {
            jvmTarget.set(JvmTarget.JVM_17)
        }
    }

    jvm("desktop") {
        compilerOptions {
            jvmTarget.set(JvmTarget.JVM_17)
        }
    }

    sourceSets {
        commonMain.dependencies {
            implementation(compose.runtime)
            implementation(compose.foundation)
            implementation(compose.material3)
            implementation(compose.ui)
            implementation(libs.kotlinx.serialization.json)
            implementation(libs.kotlinx.coroutines.core)
        }

        commonTest.dependencies {
            implementation(kotlin("test"))
            implementation(libs.kotlinx.coroutines.test)
        }

        androidMain.dependencies {
            implementation(libs.androidx.core.ktx)
            implementation(libs.androidx.activity.compose)
        }

        val desktopMain by getting {
            resources.srcDir("src/commonMain/resources")
            dependencies {
                implementation(compose.desktop.currentOs)
                implementation(libs.kotlinx.coroutines.swing)
            }
        }

        val desktopTest by getting {
            dependencies {
                implementation(kotlin("test"))
            }
        }
    }
}

android {
    namespace = "org.rustmath.shared"
    compileSdk = 36

    defaultConfig {
        minSdk = 24
    }

    sourceSets["main"].assets.srcDir("src/commonMain/resources")

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }
}

composeCompiler {
    val isReleaseLike = gradle.startParameter.taskNames.any { name ->
        val task = name.substringAfterLast(':')
        task.contains("Release", ignoreCase = true) ||
            task.contains("Profileable", ignoreCase = true)
    }
    includeSourceInformation.set(!isReleaseLike)
    if (project.hasProperty("composeMetrics")) {
        metricsDestination.set(layout.buildDirectory.dir("compose-metrics"))
        reportsDestination.set(layout.buildDirectory.dir("compose-reports"))
    }
    stabilityConfigurationFiles.add(
        rootProject.layout.projectDirectory.file("compose_compiler_config.conf"),
    )
}

val kotlinModules = listOf("commonMain", "commonTest", "androidMain", "desktopMain", "desktopTest")

tasks.register("checkKotlinModularity") {
    group = "verification"
    description = "Fails when a Kotlin source file exceeds the 500-line hard cap."
    val sourceRoot = layout.projectDirectory.dir("src")
    doLast {
        val soft: MutableList<String> = mutableListOf()
        val hard: MutableList<String> = mutableListOf()
        kotlinModules.forEach { module ->
            sourceRoot.dir("$module/kotlin").asFile.walkTopDown()
                .filter { it.isFile && it.extension == "kt" }
                .forEach { file ->
                    val lines = file.readLines().size
                    val path = file.relativeTo(sourceRoot.asFile).invariantSeparatorsPath
                    when {
                        lines > 500 -> hard += "$path ($lines lines)"
                        lines > 350 -> soft += "$path ($lines lines)"
                    }
                }
        }
        soft.forEach { logger.lifecycle("checkKotlinModularity: note: $it exceeds 350 lines") }
        if (hard.isNotEmpty()) {
            throw GradleException("Kotlin files exceed 500 lines:\n" + hard.joinToString("\n") { " - $it" })
        }
    }
}

// Use the Kotlin compiler already resolved for this module, outside the app runtime.
tasks.register<JavaExec>("checkUiTokens") {
    group = "verification"
    description = "Check Kotlin UI sources for local colors, metrics, shapes and animation specs."
    val checker = rootProject.file("scripts/CheckUiTokens.java")
    val roots = kotlinModules.filter { it.endsWith("Main") }.map { file("src/$it/kotlin/org/rustmath/ui") }
    inputs.files(checker, roots).withPathSensitivity(PathSensitivity.RELATIVE)
    classpath = configurations.getByName("kotlinCompilerClasspath")
    mainClass.set(checker.absolutePath)
    args(roots.map { it.relativeTo(projectDir) })
}

// Skia uses the host's default font unless Fontconfig is isolated before the fork starts.
tasks.register<Test>("checkUiGoldens") {
    group = "verification"
    description = "Compare paired phone scenes with reviewed lossless images on Linux."
    val tests = kotlin.targets.getByName("desktop").compilations.getByName("test")
    dependsOn("desktopTestClasses")
    testClassesDirs = tests.output.classesDirs
    classpath = files(tests.output.allOutputs, tests.runtimeDependencyFiles)
    filter {
        includeTestsMatching("org.rustmath.ui.UiGalleryTest.keyScreensInBothThemes")
        includeTestsMatching("org.rustmath.ui.UiGoldensTest")
    }
    systemProperty("java.awt.headless", "true")
    systemProperty("user.language", "en")
    systemProperty("user.country", "US")
    val references = file("src/desktopTest/goldens")
    val report = layout.buildDirectory.dir("reports/ui-goldens").get().asFile
    inputs.files(fileTree(references)).withPathSensitivity(PathSensitivity.RELATIVE)
    outputs.dir(report)
    outputs.upToDateWhen { false }
    outputs.doNotCacheIf("Verify actual rasterization on the current system") { true }
    if (System.getProperty("os.name") == "Linux") {
        val overrideDir = providers.environmentVariable("RUSTMATH_UI_FONT_DIR").orNull
        val locations = overrideDir?.let { listOf(file(it)) }
            ?: listOf("truetype/dejavu", "TTF", "dejavu", "dejavu-sans-fonts").map { file("/usr/share/fonts/$it") }
        val names = listOf("DejaVuSans.ttf", "DejaVuSans-Bold.ttf")
        val dir = locations.firstOrNull { location -> names.all { location.resolve(it).isFile } }
        if (dir != null) inputs.files(names.map { dir.resolve(it) }).withPathSensitivity(PathSensitivity.NAME_ONLY)
        systemProperty("rustmath.goldens.dir", references.absolutePath)
        systemProperty("rustmath.goldens.report", report.absolutePath)
        doFirst {
            checkNotNull(dir) { "Install DejaVu Sans regular and bold, or set RUSTMATH_UI_FONT_DIR." }
            val fonts = temporaryDir.resolve("fonts").apply { mkdirs() }
            for (name in names) dir.resolve(name).copyTo(fonts.resolve(name), overwrite = true)
            val config = temporaryDir.resolve("fonts.conf")
            config.writeText(
                """<fontconfig>
                   <dir prefix="relative">fonts</dir>
                   <cachedir prefix="xdg">fontconfig</cachedir>
                   <alias><family>sans-serif</family><prefer><family>DejaVu Sans</family></prefer></alias>
                 </fontconfig>""",
            )
            environment("FONTCONFIG_FILE", config.absolutePath)
            environment("XDG_CACHE_HOME", temporaryDir.resolve("cache").absolutePath)
        }
    } else {
        doFirst { logger.warn("Running paired scene tests only. Linux is required to compare reference pixels.") }
    }
}

tasks.named("check") {
    dependsOn("checkKotlinModularity", "checkUiTokens", "checkUiGoldens")
}

// A rendered controller persists the document immediately. Keep every test
// and interaction replay in a fresh storage directory, including local gallery runs.
fun Task.isolatedStorage() = Files.createTempDirectory(temporaryDir.toPath(), "state-").toFile()

tasks.register<JavaExec>("interactionReplay") {
    group = "verification"
    description = "Replay two million seeded editor/UI sequences or a range specified by --args='count start'."
    val tests = kotlin.targets.getByName("desktop").compilations.getByName("test")
    dependsOn("desktopTestClasses")
    classpath(tests.output.allOutputs, tests.runtimeDependencyFiles)
    mainClass.set("org.rustmath.state.InteractionReplayTestKt")
    maxHeapSize = "2g"
    doFirst { systemProperty("rustmath.storage.dir", isolatedStorage().absolutePath) }
}

tasks.register("exportAuditClasspath") {
    group = "verification"
    description = "Writes the desktop test runtime classpath for standalone headless verification."
    dependsOn("compileTestKotlinDesktop", "desktopProcessResources", "desktopTestProcessResources")
    doLast {
        val outPath = (project.findProperty("auditClasspathOut") as? String)
            ?: layout.buildDirectory.file("audit-classpath.txt").get().asFile.absolutePath
        val desktopComp = kotlin.targets.getByName("desktop").compilations.getByName("test")
        val runtimeFiles = desktopComp.runtimeDependencyFiles ?: files()
        val cp = (desktopComp.output.allOutputs + runtimeFiles).asPath
        val outFile = file(outPath)
        outFile.parentFile?.mkdirs()
        outFile.writeText(cp)
        logger.lifecycle("Exported desktop audit classpath to ${outFile.absolutePath}")
    }
}

tasks.withType<Test>().configureEach {
    doFirst { systemProperty("rustmath.storage.dir", isolatedStorage().absolutePath) }
    val gallery = providers.environmentVariable("RUSTMATH_GALLERY_OUT_DIR")
    if (name == "desktopTest" && gallery.isPresent) {
        outputs.upToDateWhen { false }
        outputs.doNotCacheIf("Gallery output must be rendered on this machine") { true }
        systemProperty("rustmath.gallery.outDir", gallery.get())
    }
    val nativeDir = rootProject.file("desktopApp/native")
    systemProperty("rustmath.native.dir", nativeDir.absolutePath)
    val corpusFile = rootProject.file("../crates/math-core/tests/fixtures/inputs_144.json")
    systemProperty("rustmath.corpus.path", corpusFile.absolutePath)
    val contractFile = rootProject.file("../crates/math-core/tests/fixtures/protocol_contract.json")
    systemProperty("rustmath.contract.path", contractFile.absolutePath)
    if (name == "desktopTest") {
        // The JVM properties identify paths, while test results depend on the files' contents.
        val bridge = nativeDir.resolve(System.mapLibraryName("rustmath_bridge"))
        inputs.files(bridge, corpusFile, contractFile).withPathSensitivity(PathSensitivity.RELATIVE)
    }
}
