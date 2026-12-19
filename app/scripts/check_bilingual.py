"""Replay archived editor gestures and pasted input against the desktop bridge."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

APP = Path(__file__).resolve().parents[1]
OUT = APP / "shared/build/bilingual"
MULTILINGUAL = APP / "shared/build/multilingual"
BILINGUAL = ("ru", "en")
ALL_LOCALES = ("en", "ru", "es", "fr", "de", "ar", "zh-Hans", "pt-BR")
SCRIPTS = {"ru": r"[А-Яа-яЁё]", "ar": r"[ء-ي]", "zh-Hans": r"[\u3400-\u9fff]"}
FROZEN_SHA256 = "a5e6408906cfec8cbeb4e9d9adeafd16f5260d84930b9dc3f2e69fa5ff4de6f8"


def actions(archive, case):
    wave = case["wave"]
    run = {1: "wave-1-pass2", 99: "holdout-40-kbd"}.get(wave, f"wave-{wave}")
    path = archive / "runs" / run / "typist" / (case["id"] + "_ru.json")
    keys = json.loads(path.read_text())["actions"]
    # Archived scripts spelled arctan as six variables and used matrix multiplication.
    if case["id"] == "w4_der_06":
        return "TAB:FUNCTIONS TAP:DERIV TAB:FUNCTIONS FLICK:TAN TAB:MAIN TAP:DIGIT_3 TAP:VAR_X CTRL:RIGHT CTRL:RIGHT"
    if case["id"] in {"w5_vec_01", "w5_vec_02", "ho_37_vec"}:
        variant = 3 if case["id"] == "w5_vec_02" else 2
        left, right = keys.split(" TAP:MUL ")
        return f"TAB:FUNCTIONS LP:MATRIX_2X2:{variant} {left} FLICK:DECIMAL {right} TAP:RPAREN"
    return keys


def passed(row, case):
    if row["lint_count"]:
        return False
    if case.get("actions"):
        keys = row["keyboard"]
        if not (keys and keys["ok"] and keys["semantic_match"] and 0 < keys["total_actions"] <= 30):
            return False
    if row["domain"] == "error-ux":
        if "expected" in case:
            return not row["solve_ok"] and row["error_code"] == case["expected"]
        index = int(row["id"].split("_")[1])
        code = "OUT_OF_SCOPE"
        if index in (1, 2, 4):
            code = "PARSE_ERROR"
        elif index in (5, 6):
            code = "NEEDS_ASSUMPTION"
        return not row["solve_ok"] and row["error_code"] == code
    return row["solve_ok"] and row["verified"] and bool(case.get("actions"))


def prepare_archive(archive, bank):
    ids = set()
    with bank.open("w") as stream:
        for name, count in (("bank_120", 120), ("error_ux_16", 16), ("holdout_40", 40)):
            lines = (archive / "banks" / (name + ".jsonl")).read_text().splitlines()
            if len(lines) != count:
                raise ValueError(f"{name}: expected {count} cases")
            for line in lines:
                case = json.loads(line)
                if case["id"] in ids:
                    raise ValueError(case["id"])
                ids.add(case["id"])
                if case["domain"] != "error-ux":
                    case["actions"] = actions(archive, case)
                print(json.dumps(case), file=stream)


def check_coverage(cases, rows, locales):
    expected = {(key, locale) for key in cases for locale in locales}
    actual = {(r["id"], r["locale"]) for r in rows}
    if len(rows) != len(expected) or actual != expected:
        raise ValueError(f"Incomplete or duplicate results: {len(rows)}/{len(expected)}, "
                         f"missing={sorted(expected - actual)[:5]}, extra={sorted(actual - expected)[:5]}")


def translation_issues(tag, prose, english):
    text = " ".join(prose.values())
    script = SCRIPTS.get(tag, r"[A-Za-zÀ-ÿ]")
    if not re.search(script, prose.get("error", text)):
        yield "missing target-language prose"
    for other, pattern in SCRIPTS.items():
        if tag != other and re.search(pattern, text):
            yield f"unexpected {other} script"
    if tag == "en":
        return
    if re.search(r"\b(solve|simplify|both sides|like terms|the equation|invalid input|no real solutions)\b", text, re.I):
        yield "English prose leak"
    for key, source in english.items():
        # Single terms can be cognates; compare sentences without math or formatting.
        words = re.findall("[a-z]{2,}", source.lower())
        if not words:
            continue
        target = prose.get(key, "")
        if not any(c.isalpha() for c in target):
            yield f"{key}: missing translation"
        elif (len(words) >= 2 or key == "error" or key.startswith("ui.")) and (
                " ".join(source.lower().split()) == " ".join(target.lower().split())):
            yield f"{key}: unchanged English"


def report(cases, rows):
    check_coverage(cases, rows, ALL_LOCALES)
    english = {r["id"]: r["prose"] for r in rows if r["locale"] == "en"}
    groups = {tag: dict(total=0, passed=0, keyboard=0, errors=0, domains={}, failures={}) for tag in ALL_LOCALES}
    for row in rows:
        key, tag = row["id"], row["locale"]
        case, group = cases[key], groups[tag]
        group["total"] += 1
        group["keyboard"] += bool(row["keyboard"])
        group["errors"] += case["domain"] == "error-ux"
        domain = group["domains"].setdefault(case["domain"], dict(total=0, passed=0))
        domain["total"] += 1
        issues = list(translation_issues(tag, row["prose"], english[key]))
        if row["latex"] != case["latex"] or row["domain"] != case["domain"] or not passed(row, case):
            issues.append("failed replay or lint")
        if issues:
            group["failures"][key] = issues
        else:
            group["passed"] += 1
            domain["passed"] += 1
    return groups


def main(source, all_locales=False):
    root = MULTILINGUAL if all_locales else OUT
    locales = ALL_LOCALES if all_locales else BILINGUAL
    if source.is_file():
        cohort = source.read_bytes()
        if hashlib.sha256(cohort).hexdigest() != FROZEN_SHA256:
            raise ValueError("Frozen cohort fingerprint mismatch")
        out = root / "frozen"
        out.mkdir(parents=True, exist_ok=True)
        bank = out / "cases.jsonl"
        bank.write_bytes(cohort)
    else:
        out = root
        out.mkdir(parents=True, exist_ok=True)
        bank = out / "cases.jsonl"
        prepare_archive(source, bank)
    cases = {c["id"]: c for c in map(json.loads, bank.read_text().splitlines())}
    cp = (APP / "shared/build/audit-classpath.txt").read_text().strip()
    subprocess.run(["java", f"-Drustmath.native.dir={APP}/desktopApp/native", "-cp", cp,
                    "org.rustmath.audit.HeadlessAuditCli", "--mode", "batch",
                    "--bank", bank, "--out-dir", out, "--locales", ",".join(locales)], check=True)
    rows = json.loads((out / "batch_summary.json").read_text())
    if all_locales:
        groups = report(cases, rows)
        path = out / "coverage.json"
        path.write_text(json.dumps(groups, indent=2, ensure_ascii=False) + "\n")
        for tag, group in groups.items():
            print(f"{tag}: {group['passed']}/{group['total']} passed; "
                  f"keyboard={group['keyboard']}, error-ux={group['errors']}")
        print(path)
        return all(not group["failures"] for group in groups.values())
    check_coverage(cases, rows, locales)
    failures = [(r["id"], r["locale"]) for r in rows if not passed(r, cases[r["id"]])]
    if failures:
        raise SystemExit(f"Failed cases: {failures}")
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-locales", action="store_true", help="audit all eight languages in shared/build/multilingual")
    parser.add_argument("sources", nargs="+", type=Path, metavar="ARCHIVE_DIR|FROZEN_JSONL")
    args = parser.parse_args()
    # Collect both reports even if the first cohort has translation failures.
    results = [main(source, args.all_locales) for source in args.sources]
    if not all(results):
        raise SystemExit("Multilingual replay failed; see coverage.json")
