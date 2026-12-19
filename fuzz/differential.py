# /// script
# dependencies = ["python-flint==0.8.0", "sympy==1.14.0"]
# ///
"""Seeded exact and ball-arithmetic checks over the desktop editor bridge."""
import argparse
from collections import Counter
from fractions import Fraction
import itertools
import json
from pathlib import Path
import random
import re
import signal
import subprocess
import sys

from flint import arb, ctx, fmpq, fmpz_poly
import sympy as sp

APP = Path(__file__).resolve().parents[1] / "app"
X = sp.Symbol("x", real=True)


def number(n):
    return {"number": str(n)}


def call(name, *args):
    return {"call": {"name": name, "args": args}}


def cases(seed):
    rng = random.Random(seed)
    if seed % 2:
        a, b, c, d = (rng.randint(1, 1000) for _ in range(4))
        op = rng.choice("+-")
        for sign in (op, "-" if op == "+" else "+"):
            row = [call("frac", number(a), number(b)), {"sign": sign},
                   call("frac", number(c), number(d))]
            yield (a, b, c, d, sign), row, [
                rf"\frac{{{a}}}{{{b}}}{sign}\frac{{{c}}}{{{d}}}", f"{a}/{b}{sign}{c}/{d}"]
    else:
        a = rng.randint(2, 20)
        p, q = rng.randint(-30, 30), rng.randint(-30, 30)
        for root in (q, q + 1):
            b, c = -a * (p + root), a * p * root
            x = {"symbol": "x"}
            row = [number(a), {"sign": "*"}, call("pow", x, number(2))]
            for n, tail in [(b, [{"sign": "*"}, x]), (c, [])]:
                row.extend([{"sign": "-" if n < 0 else "+"}, number(abs(n)), *tail])
            row.extend([{"sign": "="}, number(0)])
            yield (a, b, c), row, [f"{a}x^{{2}}{b:+}x{c:+}=0", f"{a}*x^2{b:+}*x{c:+}=0"]


def reference(params):
    if len(params) == 3:
        a, b, c = params
        poly = sp.Poly(a*X**2 + b*X + c, X)
        exact = Counter(map(Fraction, poly.all_roots()))
        other = Counter({int(x): m for x, m in fmpz_poly([c, b, a]).roots()})
        roots = [arb(fmpq(x.numerator, x.denominator)) for x in exact]
        balls = [(a*x + b)*x + c for x in roots]
        enclosed = all(v.contains(0) for v in balls)
    else:
        a, b, c, d, sign = params
        if sign == "-":
            c = -c
        exact = Counter([Fraction(sp.Rational(a, b) + sp.Rational(c, d))])
        other = Counter([Fraction(str(fmpq(a, b) + fmpq(c, d)))])
        ball = arb(a)/b + arb(c)/d
        value = next(iter(exact))
        # contains(q) converts q to a second, possibly wider ball at working precision.
        q = fmpq(value.numerator, value.denominator)
        enclosed = ball.lower().fmpq() <= q <= ball.upper().fmpq()
    return exact, other, enclosed


def matches(reply, expected, equation):
    if not reply["verified"] or reply["domain"] != ("ℝ" if equation else ""):
        return False
    actual = Counter()
    for token in reply["answer"].split(", "):
        m = re.fullmatch(r"(-?\d+(?:/[1-9]\d*)?)(?: \(multiplicity ([1-9]\d*)\))?", token)
        if not m:
            return False
        actual[Fraction(m[1])] += int(m[2] or 1)
    return actual == expected


def timeout(*_):
    raise TimeoutError


def run(start, count):
    cp = (APP / "shared/build/audit-classpath.txt").read_text().strip()
    command = ["java", f"-Drustmath.native.dir={APP}/desktopApp/native", "-cp", cp,
               "org.rustmath.audit.DifferentialProbe"]
    stats = Counter(agreement=0, disagreement=0, timeout=0, inconclusive=0)
    signal.signal(signal.SIGALRM, timeout)
    proc = None
    try:
        for i in range(count) if count else itertools.count():
            seed = start + i
            for params, row, latex in cases(seed):
                requests = [{"editor_ast": {"version": 1, "root": {"row": row}}}]
                requests.extend({"latex": text} for text in latex)
                replies = []
                evidence = dict(seed=seed, params=params, requests=requests, replies=replies)
                signal.alarm(10)
                try:
                    expected, other, enclosed = reference(params)
                    evidence.update(sympy=str(expected), flint=str(other), arb=enclosed)
                    if proc is None:
                        proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
                    for request in requests:
                        print(json.dumps(request), file=proc.stdin, flush=True)
                        replies.append(json.loads(proc.stdout.readline()))
                    if expected != other or not enclosed:
                        status = "disagreement"
                    elif any(r["error"] for r in replies):
                        status = "inconclusive"
                    elif all(matches(r, expected, len(params) == 3) for r in replies):
                        status = "agreement"
                    else:
                        status = "disagreement"
                except TimeoutError:
                    status = "timeout"
                    if proc:
                        proc.kill()
                        proc.wait()
                        proc = None
                finally:
                    signal.alarm(0)
                stats[status] += 1
                if status != "agreement":
                    print(json.dumps(dict(status=status, **evidence)), flush=True)
            if (i + 1) % 1000 == 0:
                print(seed, stats, file=sys.stderr)
    finally:
        if proc:
            proc.stdin.close()
            proc.wait()
        print(stats, file=sys.stderr)
    return int(stats.total() != stats["agreement"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int, default=1000, help="0 runs continuously")
    args = parser.parse_args()
    if args.count < 0:
        parser.error("negative count")
    ctx.prec = 192
    sys.exit(run(args.start, args.count))
