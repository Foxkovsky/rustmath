# Phone reference images

Run `make ui-check` from the repository root. The Linux check draws the same
input, solution, examples sheet and graph in light and dark themes. It runs in
a separate headless process with isolated storage, fixed dimensions, a test
clock and the app's bundled math fonts. Install DejaVu Sans regular and bold
or point `RUSTMATH_UI_FONT_DIR` at a directory containing `DejaVuSans.ttf` and
`DejaVuSans-Bold.ttf`. Other desktop systems run the paired rendering tests
without comparing platform-specific font rasterization.

Inspect `app/shared/build/reports/ui-goldens/`. Each PNG captures the new
scene. Red pixels in a diff show channel differences above two levels. Yellow
marks smaller differences. The check tolerates small differences only when
they affect at most 0.1% of the image. A missing or extra scene also fails.

Review the change in both themes and verify that the formula, controls and
status cues are correct. To replace a single reviewed reference, use a
lossless WebP encoder. For example, from the repository root run

```sh
id=phone_input_dark
magick "app/shared/build/reports/ui-goldens/$id.png" -strip -define webp:lossless=true \
    -define webp:method=6 "app/shared/src/desktopTest/goldens/$id.webp"
make ui-check
```

ImageMagick is only used for intentional reference updates. The check itself
uses the project's Skia decoder and never overwrites a reference.
