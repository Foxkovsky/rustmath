import org.jetbrains.kotlin.gradle.dsl.JvmTarget

plugins {
    alias(libs.plugins.androidApplication)
    alias(libs.plugins.kotlinAndroid)
    alias(libs.plugins.composeCompiler)
}

android {
    namespace = "org.rustmath.android"
    compileSdk = 36

    defaultConfig {
        applicationId = "org.rustmath.app"
        minSdk = 24
        targetSdk = 36
        versionCode = 18
        versionName = "3.0.0"
    }

    buildFeatures {
        compose = true
        buildConfig = false
    }

    splits {
        abi {
            isEnable = true
            reset()
            include("arm64-v8a", "x86_64")
        }
    }

    buildTypes {
        release {
            isMinifyEnabled = true
            isShrinkResources = true
            signingConfig = signingConfigs.getByName("debug")
            proguardFiles(
                getDefaultProguardFile("proguard-android-optimize.txt"),
                "proguard-rules.pro",
            )
        }
        create("profileable") {
            initWith(getByName("release"))
            isDebuggable = false
            isProfileable = true
            matchingFallbacks += listOf("release")
            proguardFile("proguard-profileable.pro")
        }
    }

    packaging {
        resources {
            excludes += setOf(
                "/META-INF/{AL2.0,LGPL2.1}",
                "META-INF/versions/9/previous-compilation-data.bin",
            )
        }
    }

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }

    kotlin {
        compilerOptions {
            jvmTarget.set(JvmTarget.JVM_17)
        }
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

dependencies {
    implementation(project(":shared"))
    implementation(libs.androidx.activity.compose)
}
