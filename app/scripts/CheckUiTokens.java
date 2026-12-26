import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.jetbrains.kotlin.cli.jvm.compiler.EnvironmentConfigFiles;
import org.jetbrains.kotlin.cli.jvm.compiler.KotlinCoreEnvironment;
import org.jetbrains.kotlin.com.intellij.openapi.util.Disposer;
import org.jetbrains.kotlin.com.intellij.psi.PsiComment;
import org.jetbrains.kotlin.com.intellij.psi.PsiElement;
import org.jetbrains.kotlin.com.intellij.psi.PsiErrorElement;
import org.jetbrains.kotlin.com.intellij.psi.util.PsiTreeUtil;
import org.jetbrains.kotlin.config.CompilerConfiguration;
import org.jetbrains.kotlin.psi.*;

/** Source-level UI rules. Use the project's own Kotlin parser so strings and comments stay inert. */
final class CheckUiTokens {
    private static final Set<String> SHAPES = Set.of(
        "RoundedCornerShape", "AbsoluteRoundedCornerShape", "CutCornerShape", "SmoothCornerShape"
    );
    private static final Set<String> MOTION = Set.of(
        "spring", "tween", "keyframes", "infiniteRepeatable", "delay", "SpringSpec", "TweenSpec"
    );
    private static final Set<String> PROPERTIES = Set.of(
        "alpha", "tonalElevation", "shadowElevation", "elevation"
    );

    private static boolean numeric(KtConstantExpression literal) {
        char first = literal.getText().charAt(0);
        return first == '.' || Character.isDigit(first);
    }

    private static boolean literalIn(KtExpression expression, boolean allowRangeBounds) {
        if (expression instanceof KtConstantExpression value) return numeric(value);
        if (expression == null) return false;
        for (var value : PsiTreeUtil.findChildrenOfType(expression, KtConstantExpression.class)) {
            if (!numeric(value)) continue;
            // Keep progress, inversion and clamping math separate from visual opacity.
            if (allowRangeBounds && value.getText().matches("[01](?:[.]0+)?[fF]?")) continue;
            return true;
        }
        return false;
    }

    private static String name(KtExpression expression, Map<String, String> aliases) {
        if (expression instanceof KtDotQualifiedExpression dot) expression = dot.getSelectorExpression();
        if (!(expression instanceof KtNameReferenceExpression reference)) return "";
        String id = reference.getReferencedName();
        return aliases.getOrDefault(id, id);
    }

    private static String violation(KtElement node, Map<String, String> aliases) {
        if (node instanceof KtCallExpression call) {
            var id = name(call.getCalleeExpression(), aliases);
            if (SHAPES.contains(id)) return "Use FluidShapes";
            if (MOTION.contains(id)) return "Use a motion or gesture token";
            if (id.equals("Color") || id.equals("Dp") || PROPERTIES.contains(id)) {
                for (var argument : call.getValueArguments()) {
                    if (literalIn(argument.getArgumentExpression(), PROPERTIES.contains(id))) {
                        return "Use a theme role for " + id;
                    }
                }
            }
        }
        if (node instanceof KtDotQualifiedExpression dot) {
            var id = name(dot.getSelectorExpression(), aliases);
            if ((id.equals("dp") || id.equals("sp")) && literalIn(dot.getReceiverExpression(), false)) {
                return "Use spacing, typography or measured geometry from the theme";
            }
            var owner = dot.getReceiverExpression();
            if (owner instanceof KtDotQualifiedExpression receiver && name(owner, aliases).equals("Companion")) {
                owner = receiver.getReceiverExpression();
            }
            if ((id.equals("White") || id.equals("Black")) && name(owner, aliases).equals("Color")) {
                return "Use a palette role";
            }
        }
        if (node instanceof KtValueArgument arg && arg.getArgumentName() != null) {
            var id = arg.getArgumentName().getAsName().asString();
            if (PROPERTIES.contains(id) && literalIn(arg.getArgumentExpression(), true)) {
                return "Use a theme role for " + id;
            }
        }
        if (node instanceof KtBinaryExpression assignment && assignment.getOperationReference().getText().equals("=")) {
            var id = name(assignment.getLeft(), aliases);
            if (PROPERTIES.contains(id) && literalIn(assignment.getRight(), true)) {
                return "Use a theme role for " + id;
            }
        }
        return null;
    }

    private static List<String> check(KtPsiFactory parser, String source) {
        var file = parser.createFile(source);
        var aliases = new HashMap<String, String>();
        for (var directive : file.getImportDirectives()) {
            var imported = directive.getImportedFqName();
            if (directive.getAliasName() != null && imported != null) {
                aliases.put(directive.getAliasName(), imported.shortName().asString());
            }
        }
        var issues = new ArrayList<String>();
        for (var error : PsiTreeUtil.findChildrenOfType(file, PsiErrorElement.class)) {
            if (PsiTreeUtil.getParentOfType(error, PsiComment.class) != null) continue;
            issues.add(at(error) + "Cannot parse Kotlin: " + error.getErrorDescription());
        }
        for (var node : PsiTreeUtil.findChildrenOfType(file, KtElement.class)) {
            var message = violation(node, aliases);
            if (message != null) issues.add(at(node) + message + " (" + node.getText().lines().findFirst().orElse("") + ")");
        }
        return issues;
    }

    private static String at(PsiElement node) {
        var document = node.getContainingFile().getViewProvider().getDocument();
        return ":" + (document.getLineNumber(node.getTextOffset()) + 1) + ": ";
    }

    private static void selfTest(KtPsiFactory parser) {
        String imports = "import androidx.compose.ui.graphics.Color as Ink\nimport androidx.compose.ui.unit.dp as units\n";
        for (var banned : List.of(
            "Ink(0xff_11_22_33)", "Ink.White", "Color.Black", "Color.Companion.White", "RoundedCornerShape(radius)",
            "10.units", "(-2).dp", "14.5f.sp", "spring<Float>()", "tween(42)", "delay(30L)",
            "surface(\n  tonalElevation = 3.dp)", "p.copy(alpha = progress * .45f)",
            "Modifier.alpha(0.4f)", "layer.shadowElevation = 2f", "\"${12.dp}\""
        )) {
            var issues = check(parser, imports + "fun test() { " + banned + " }");
            if (issues.isEmpty() || issues.stream().anyMatch(x -> x.contains("Cannot parse"))) {
                throw new AssertionError("Rule did not recognize " + banned + ": " + issues);
            }
        }
        var ok = check(parser, imports + """
            /** For [left..right] */
            /* 3.dp /* tween(30) */ and Color.Black */
            val hint = "RoundedCornerShape(2.dp)"
            fun layer() { shadowElevation = FluidElevation.Raised.toPx() * progress.coerceIn(0f, 1f) }
            fun ok() = ink.copy(alpha = (1f - progress.coerceIn(0f, 1f)) * FluidEmphasis.Divider)
            """);
        if (!ok.isEmpty()) throw new AssertionError("Unexpected token violations: " + ok);
    }

    public static void main(String[] args) throws Exception {
        var disposable = Disposer.newDisposable();
        try {
            var environment = KotlinCoreEnvironment.createForProduction(
                disposable, new CompilerConfiguration(), EnvironmentConfigFiles.JVM_CONFIG_FILES
            );
            var parser = new KtPsiFactory(environment.getProject(), false);
            selfTest(parser);
            int total = 0;
            int failures = 0;
            for (var arg : args) {
                var root = Path.of(arg);
                int count = 0;
                try (var files = Files.walk(root)) {
                    for (var file : files.filter(f -> f.toString().endsWith(".kt")).sorted().toList()) {
                        var area = root.relativize(file).getName(0).toString();
                        if (area.equals("theme") || area.equals("motion")) continue;
                        count++;
                        for (var issue : check(parser, Files.readString(file))) {
                            System.err.println(file + issue);
                            failures++;
                        }
                    }
                }
                if (count == 0) throw new IllegalStateException("No screen sources in " + root);
                total += count;
            }
            if (total == 0) throw new IllegalStateException("Missing UI source roots");
            if (failures > 0) throw new IllegalStateException(failures + " violations in " + total + " UI files");
            System.out.println("Checked design tokens in " + total + " Kotlin UI files.");
        } finally {
            Disposer.dispose(disposable);
        }
    }
}
