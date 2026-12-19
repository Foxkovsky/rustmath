"""Prepare or validate offline Stage D reviews of current renders."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path

from check_bilingual import ALL_LOCALES, BILINGUAL, FROZEN_SHA256, MULTILINGUAL, OUT, passed, report


def release_cases(all_locales=False):
    root = MULTILINGUAL if all_locales else OUT
    locales = ALL_LOCALES if all_locales else BILINGUAL
    cases = {}
    for folder, count in ((root, 136), (root / "frozen", 40)):
        rows = json.loads((folder / "batch_summary.json").read_text())
        # The old 40 are useful regressions but cannot stand in for the frozen sample.
        bank = (folder / "cases.jsonl").read_bytes()
        if folder != root and hashlib.sha256(bank).hexdigest() != FROZEN_SHA256:
            raise ValueError("Frozen cohort fingerprint mismatch")
        inputs = {c["id"]: c for c in map(json.loads, bank.splitlines())
                  if folder != root or c["wave"] != 99}
        rows = [r for r in rows if r["id"] in inputs]
        expected = {(key, loc) for key in inputs for loc in locales}
        if (len(inputs) != count or len(rows) != len(expected) or expected.intersection(cases)
                or {(r["id"], r["locale"]) for r in rows} != expected):
            raise ValueError(f"Incomplete or duplicate results in {folder}")
        if all_locales and any(group["failures"] for group in report(inputs, rows).values()):
            raise ValueError(f"Failed multilingual audit in {folder}")
        for r in rows:
            case = inputs[r["id"]]
            if (not passed(r, case) or r["latex"] != case["latex"] or r["domain"] != case["domain"]
                    or (r["png_triggers"] and not r["png_path"])):
                raise ValueError(f"Failed replay or missing render: {r['id']} {r['locale']}")
            digest = hashlib.sha256(json.dumps(case, sort_keys=True).encode())
            if all_locales:
                digest.update(json.dumps(r["prose"], sort_keys=True).encode())
            digest.update(Path(r["transcript_path"]).read_bytes())
            if r["png_path"]:
                digest.update(Path(r["png_path"]).read_bytes())
            cases[r["id"], r["locale"]] = r["domain"], digest.hexdigest()
    return cases


def check_reviews(cases, reviews):
    remaining = set(cases)
    failures = []
    groups = defaultdict(list)
    for review in reviews:
        key = review["id"], review["locale"]
        if key not in remaining:
            failures.append(f"{key}: duplicate or unknown")
            continue
        remaining.remove(key)
        domain, digest = cases[key]
        scores = review.get("scores")
        if review.get("evidence") != digest:
            failures.append(f"{key}: stale evidence")
        if (not isinstance(scores, list) or len(scores) != 6 or
                any(type(n) is not int or not 1 <= n <= 5 for n in scores)):
            failures.append(f"{key}: expected six integer scores in 1..5")
            continue
        if (scores[0] != 5 or min(scores[1], scores[2], scores[4]) <= 3
                or review.get("blockers") != []):
            failures.append(f"{key}: P0/P1 or unresolved blockers")
        if (any(not isinstance(review.get(k), str) or not review[k].strip()
                for k in ("observation", "surface", "change")) or
                any(review.get(k) not in ("low", "medium", "high") for k in ("impact", "effort"))):
            failures.append(f"{key}: missing observation or recommendation")
        groups[domain, key[1]].extend(scores)
    if remaining:
        failures.append(f"{len(remaining)} missing reviews: {sorted(remaining)[:5]}")
    for group, values in sorted(groups.items()):
        if sum(values) * 2 < 9 * len(values):
            failures.append(f"{group}: mean {sum(values) / len(values):.3f} below 4.5")
    return failures


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-locales", action="store_true")
    parser.add_argument("reviews", nargs="?", type=Path)
    args = parser.parse_args()
    cases = release_cases(args.all_locales)
    if args.reviews is None:
        for (key, loc), (domain, digest) in cases.items():
            print(json.dumps(dict(id=key, locale=loc, domain=domain, evidence=digest, scores=[],
                                  observation="", surface="", change="", impact="", effort="", blockers=[])))
    else:
        with args.reviews.open() as stream:
            failures = check_reviews(cases, map(json.loads, stream))
        if failures:
            raise SystemExit("\n".join(failures))
        print(f"Stage D: {len(cases)} current reviews passed")
