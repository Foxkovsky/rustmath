#!/usr/bin/env python3
"""Check package boundaries, historical debt and the independent replay footprint."""

import argparse
from bisect import bisect_right
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
ALLOWED = {
    "math-kernel": set(),
    "math-parse": {"math-kernel"},
    "math-algebra": {"math-kernel"},
    "math-cert": set(),
    "math-cert-legacy": {"math-cert"},
    "rustmath": {"math-kernel", "math-parse", "math-algebra", "math-cert"},
    "math-mcp": {"rustmath"},
    "math-tutor": {"rustmath"},
    "math-steps": {"math-tutor", "rustmath", "math-core"},
    "math-ffi": {"math-tutor", "rustmath", "math-steps", "math-core"},
    "math-core": {"math-algebra", "math-kernel", "math-cert"},
    "math-oracle": {"rustmath", "math-core", "seedgen"},
    "seedgen": {"math-core", "math-steps"},
}
CHECKERS = {"math-cert", "math-cert-legacy"}
LEGACY_MODULES = {"math-core": 580, "math-cert-legacy": 10, "math-ffi": 11, "math-oracle": 1}
PRODUCTS = {"math-kernel", "math-parse", "math-algebra", "rustmath", "math-tutor", "math-mcp"}
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
CERT_DIRECT = {"malachite-base", "malachite-nz", "serde", "serde_json"}
CERT_CLOSURE = set("""
    bytemuck either foldhash hashbrown itertools itoa libm malachite-base
    malachite-nz memchr proc-macro2 quote ryu safe_arch
    serde serde_core serde_derive serde_json syn unicode-ident wide zmij
""".split())
# Exercise identifiers and release-specific modules have no role in a method.
SPECIAL = re.compile(
    r"(?i)(?:^|[^a-z0-9])(?:v\d{2,}(?:_\d+)*|(?:tka|bal|gor|sk|exercise|problem)_\d+)(?:$|[^a-z0-9])"
)
LONG = "tools/ci/long-modules.toml"


def run(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True)


def check_graph(packages):
    errors = []
    for package in packages:
        name = package["name"]
        if name not in ALLOWED:
            errors.append(f"{name} has no declared layer")
            continue
        if name in PRODUCTS | CHECKERS:
            for target in package["targets"]:
                if name in CHECKERS and "lib" in target["kind"]:
                    entry = ROOT / "crates" / name / "src/lib.rs"
                    if Path(target.get("src_path", "")).resolve() != entry:
                        errors.append(f"{name} must build its own checker sources")
                if "custom-build" in target["kind"]:
                    errors.append(f"{name} cannot import generated code through a build script")
                if "bin" in target["kind"] and name != "math-mcp":
                    errors.append(f"{name} cannot publish command line tools")
        for dep in package["dependencies"]:
            other = dep["name"]  # Cargo resolves aliases to original package names here.
            historical_test = (name == "math-steps" and dep["kind"] == "dev"
                               and other == "math-cert-legacy")
            if dep.get("path") or other in ALLOWED:
                if not historical_test and other not in ALLOWED[name]:
                    errors.append(f"forbidden {dep['kind'] or 'normal'} dependency {name} -> {other}")
                base = "tools" if other == "seedgen" else "crates"
                if Path(dep.get("path", "")).resolve() != ROOT / base / other:
                    errors.append(f"unexpected source for {other} used by {name}")
            elif name in CHECKERS and (other not in CERT_DIRECT or dep["source"] != REGISTRY):
                errors.append(f"unreviewed checker dependency {other}")
            elif name == "math-kernel":
                errors.append(f"unexpected external kernel dependency {other}")
    return errors


def trusted_closure(lock, root="math-cert"):
    """Include optional and platform-specific edges in the lock, even on a different host."""
    packages = lock["package"]
    names = Counter(p["name"] for p in packages)
    by_key = {p["name"] + " " + p["version"]: p for p in packages}
    by_key.update({p["name"]: p for p in packages if names[p["name"]] == 1})
    pending = [root]
    seen = set()
    errors = []
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        package = by_key.get(key)
        if not package:
            errors.append(f"unresolved checker dependency {key}")
            continue
        if key not in {"math-cert", root} and (
            package["name"] not in CERT_CLOSURE
            or package.get("source") != REGISTRY
            or not package.get("checksum")
        ):
            errors.append(f"unreviewed transitive checker dependency {key}")
        pending.extend(package.get("dependencies", []))
    return seen, errors


def length_errors(files, policy):
    errors = []
    remaining = set(policy)
    for name, count in files.items():
        limit = 500
        if name in policy:
            remaining.remove(name)
            item = policy[name]
            limit = item.get("limit", 0)
            if not isinstance(limit, int) or limit < 501 or len(item.get("reason", "").strip()) < 36:
                errors.append(f"{name} needs a reviewed size limit and an algorithm rationale")
                continue
            if count <= 500:
                errors.append(f"remove obsolete exception for {name}")
        if count > limit:
            errors.append(f"{name} has {count} lines, review cohesion or document an exception in {LONG}")
    errors.extend(f"file missing for size exception {name}" for name in sorted(remaining))
    return errors


def independent_core_path(path):
    """The checker also shares syntax and basic polynomial operations."""
    if not path.parts:
        return False
    if path.parts[0] in {"verify", "ast"}:
        return True
    search = {"mod.rs", "surd_poly.rs", "mfactor.rs", "factor_split.rs",
              "algebra_bridge.rs", "algebra_order.rs", "factor.rs"}
    return path.parts[0] == "poly" and path.relative_to("poly").as_posix() not in search


def solver_reference(text):
    """Block direct and grouped references to the legacy search adapters."""
    code = re.sub(r"(?s)/\*.*?\*/|//[^\n]*", " ", text)
    if re.search(r"\b(?:math_algebra|math_kernel|algebra_bridge|algebra_order|engine)\b|\bfactor\s*::", code):
        return True
    return any(re.search(r"\bpoly\b", path) and re.search(r"\bfactor\b|\bpoly\s*::\s*\*", path)
               for path in re.findall(r"(?s)\buse\s+([^;]+);", code))


def check_text(name, text, trusted=False):
    errors = []
    historical = name.startswith("crates/math-cert-legacy/")
    if (not trusted or not historical) and (SPECIAL.search(name) or SPECIAL.search(text)):
        errors.append(f"{name} references a release or exercise identifier")
    if re.search(r"\binclude\s*!\s*[\[({]", text):
        errors.append(f"{name} contains an unreviewed source inclusion")
    for path in re.findall(r'#\s*\[\s*path\s*=\s*"([^"]+)"', text):
        if Path(path).is_absolute() or ".." in Path(path).parts:
            errors.append(f"{name} imports source from outside its module tree")
    if trusted and re.search(r"\bf(?:32|64)\b|\bunsafe\s*\{", text):
        errors.append(f"{name} uses floating point or unsafe code inside exact replay")
    return errors


def clones(sources):
    """Report repeated substantial token sequences across the new production modules."""
    # The independent checker must never be refactored to call search.
    seen = {}
    width = 136
    for name, source in sources:
        clean = re.sub(r"//[^\n]*|/\*.*?\*/", "", source, flags=re.S)
        breaks = [i for i, c in enumerate(clean) if c == "\n"]
        tokens = list(re.finditer(r'\w+|::|->|=>|[^\s]', clean))
        words = [token.group() for token in tokens]
        for i in range(len(words) - width + 1):
            window = tuple(words[i:i+width])
            if len(set(window)) < 22:
                continue
            fingerprint = hash(window)
            first = seen.get(fingerprint)
            if first is None:
                seen[fingerprint] = (name, i, bisect_right(breaks, tokens[i].start()) + 1, words)
            elif (first[0] != name or i - first[1] >= width) and first[3][first[1]:first[1]+width] == words[i:i+width]:
                line = bisect_right(breaks, tokens[i].start()) + 1
                yield f"repeated code at {first[0]}:{first[2]} and {name}:{line}"
                break


def staged():
    names = run("git", "ls-files", "-z", "--", "crates", "tools").split("\0")
    policy = tomllib.loads(run("git", "show", ":" + LONG))["exceptions"]
    files = set(run("git", "diff", "--cached", "--name-only", "--diff-filter=ACMR").splitlines())
    selected = {name for name in names if name.endswith(".rs") and (name in files or name in policy)}
    return length_errors({name: len(run("git", "show", ":" + name).splitlines()) for name in selected}, policy)


def check():
    metadata = json.loads(run("cargo", "metadata", "--locked", "--format-version", "1",
                              "--all-features", "--no-deps"))
    errors = check_graph(metadata["packages"])
    lock = tomllib.loads((ROOT / "Cargo.lock").read_text())
    trusted, violations = trusted_closure(lock)
    errors.extend(violations)
    historical, violations = trusted_closure(lock, "math-cert-legacy")
    errors.extend(violations)
    files, products = {}, []
    counts = Counter()
    versioned = Counter()
    for package in sorted(metadata["packages"], key=lambda p:p["name"]):
        name = package["name"]
        directory = Path(package["manifest_path"]).parent
        for path in sorted(directory.rglob("*.rs")):
            if "target" in path.parts or ".venv" in path.parts:
                continue
            filename = str(path.relative_to(ROOT))
            if path.is_symlink() or path.resolve() != path:
                errors.append(f"external source link {filename}")
                continue
            text = path.read_text()
            files[filename] = len(text.splitlines())
            if not path.is_relative_to(directory / "src"):
                continue
            counts[name] += files[filename]
            if re.search(r"v\d{2,}", path.name):
                versioned[name] += 1
            if name == "math-core" and re.search(r"\b(?:math_algebra|math_kernel)\b",text) and path.parent != directory / "src/poly":
                errors.append(f"{filename} bypasses the polynomial migration adapter")
            if name == "math-core" and independent_core_path(path.relative_to(directory / "src")):
                if solver_reference(text.split("#[cfg(test)]", 1)[0]):
                    errors.append(f"{filename} uses a solver adapter in replay or shared code")
            if name in PRODUCTS:
                errors.extend(check_text(filename, text))
                products.append((filename, text))
            elif name in CHECKERS:
                errors.extend(check_text(filename, text, trusted=True))
    for name, count in versioned.items():
        if count > LEGACY_MODULES.get(name, 0):
            errors.append(f"{name} has {count} versioned modules, remove new specialization")
    policy = tomllib.loads((ROOT / LONG).read_text())["exceptions"]
    errors.extend(length_errors(files, policy))
    errors.extend(clones(products))
    print("Production Rust lines", dict(counts))
    print("Versioned modules", dict(versioned))
    print("Checker packages including transitive dependencies", len(trusted),
          "historical checker", len(historical))
    return errors


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--staged", action="store_true")
    args = parser.parse_args()
    issues = staged() if args.staged else check()
    for message in issues:
        print("ERROR", message, file=sys.stderr)
    sys.exit(1 if issues else 0)
