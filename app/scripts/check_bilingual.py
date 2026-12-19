"""Replay archived editor gestures and pasted input against the desktop bridge."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

APP = Path(__file__).resolve().parents[1]
OUT = APP / "shared/build/bilingual"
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


def main(source):
    if source.is_file():
        cohort = source.read_bytes()
        if hashlib.sha256(cohort).hexdigest() != FROZEN_SHA256:
            raise ValueError("Frozen cohort fingerprint mismatch")
        out = OUT / "frozen"
        out.mkdir(parents=True, exist_ok=True)
        bank = out / "cases.jsonl"
        bank.write_bytes(cohort)
    else:
        out = OUT
        out.mkdir(parents=True, exist_ok=True)
        bank = out / "cases.jsonl"
        prepare_archive(source, bank)
    cases = {c["id"]: c for c in map(json.loads, bank.read_text().splitlines())}
    cp = (APP / "shared/build/audit-classpath.txt").read_text().strip()
    subprocess.run(["java", f"-Drustmath.native.dir={APP}/desktopApp/native", "-cp", cp,
                    "org.rustmath.audit.HeadlessAuditCli", "--mode", "batch",
                    "--bank", bank, "--out-dir", out], check=True)
    rows = json.loads((out / "batch_summary.json").read_text())
    expected = {(key, locale) for key in cases for locale in ("ru", "en")}
    if len(rows) != len(expected) or {(r["id"], r["locale"]) for r in rows} != expected:
        raise ValueError("Incomplete bilingual results")
    failures = [(r["id"], r["locale"]) for r in rows if not passed(r, cases[r["id"]])]
    if failures:
        raise SystemExit(f"Failed cases: {failures}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_bilingual.py ARCHIVE_DIR|FROZEN_JSONL")
    main(Path(sys.argv[1]))
