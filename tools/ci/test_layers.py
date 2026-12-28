"""Mutation tests for the architecture policy. No repository files are modified."""

import unittest
from pathlib import Path
from check_layers import (check_graph, check_text, clones, length_errors,
                          trusted_closure, REGISTRY, ROOT, solver_reference, independent_core_path)


class Layers(unittest.TestCase):
    def package(self, name, dependencies):
        return {"name": name, "dependencies": dependencies, "targets": []}

    def test_direct_and_renamed_edges(self):
        for kind in (None, "build", "dev"):
            dep = {"name": "math-core", "rename": "helpers", "kind": kind,
                   "path": str(ROOT / "crates/math-core")}
            self.assertTrue(check_graph([self.package("math-cert", [dep])]))
            self.assertTrue(check_graph([self.package("math-kernel", [dep])]))
            self.assertTrue(check_graph([self.package("rustmath", [dep])]))
        dep = {"name": "math-kernel", "path": str(ROOT / "crates/math-kernel"), "kind": None}
        self.assertFalse(check_graph([self.package("math-parse", [dep])]))
        dep["path"] = "/unrelated"
        self.assertTrue(check_graph([self.package("math-parse", [dep])]))

    def test_legacy_dispatch_has_one_way_access_to_the_new_libraries(self):
        def edge(name):
            return {"name": name, "kind": None, "path": str(ROOT / "crates" / name)}
        self.assertFalse(check_graph([self.package("math-core", [edge(target) for target in ("math-algebra","math-kernel","math-cert")])]))
        for source,target in [("math-algebra","math-core"),("math-cert","math-algebra"),
                              ("math-core","rustmath"),("math-cert","math-core"),
                              ("math-core","math-parse"),("math-kernel","math-core")]:
            self.assertTrue(check_graph([self.package(source, [edge(target)])]))

    def test_historical_certificates_are_isolated(self):
        old = {"name": "math-cert-legacy", "kind": "dev", "rename": "proof",
               "path": str(ROOT / "crates/math-cert-legacy")}
        self.assertFalse(check_graph([self.package("math-steps", [old])]))
        for source in ("rustmath", "math-cert", "math-mcp", "math-tutor"):
            self.assertTrue(check_graph([self.package(source, [old])]))
        self.assertTrue(check_graph([self.package("math-steps", [dict(old, kind=None)])]))
        self.assertTrue(check_graph([self.package("math-steps", [dict(old, path="/elsewhere")])]))
        new = self.package("math-cert", [])
        new["targets"] = [{"kind": ["lib"], "src_path": old["path"] + "/src/lib.rs"}]
        self.assertTrue(check_graph([new]))
        self.assertTrue(check_text("crates/math-cert/src/lib.rs", "mod v43_route;", trusted=True))
        self.assertTrue(check_text("crates/math-cert/src/lib.rs",
                                   '#[path="../../math-cert-legacy/src/lib.rs"]', trusted=True))

    def test_checker_closure(self):
        lock = {"package": [
            {"name": "math-cert", "version": "1", "dependencies": ["serde"]},
            {"name": "serde", "version": "1", "source": REGISTRY, "checksum": "fixture"},
        ]}
        self.assertFalse(trusted_closure(lock)[1])
        historical = {"name": "math-cert-legacy", "version": "1", "dependencies": ["math-cert"]}
        lock["package"].append(historical)
        self.assertFalse(trusted_closure(lock, "math-cert-legacy")[1])
        lock["package"][0]["dependencies"].append("math-cert-legacy")
        self.assertTrue(trusted_closure(lock)[1])
        lock["package"][0]["dependencies"].pop()
        lock["package"][1]["dependencies"] = ["other 1"]
        self.assertTrue(trusted_closure(lock)[1])
        lock["package"].append({"name": "other", "version": "1", "source": REGISTRY, "checksum": "fixture"})
        self.assertTrue(trusted_closure(lock)[1])

    def test_reviewed_size_bound(self):
        name = "src/group.rs"
        policy = {name: {"limit": 551, "reason": "one structural recursion that must be reviewed together"}}
        self.assertFalse(length_errors({name: 550}, policy))
        self.assertTrue(length_errors({name: 552}, policy))
        self.assertTrue(length_errors({name: 500}, policy))
        self.assertTrue(length_errors({name: 501}, {}))
        self.assertTrue(length_errors({}, policy))

    def test_shared_polynomials_remain_independent(self):
        for name in ("ast/input.rs", "verify/foo.rs", "poly/new.rs",
                     "poly/nested/mod.rs", "poly/quadratic_fiber.rs"):
            self.assertTrue(independent_core_path(Path(name)))
        for name in ("engine/solve.rs", "poly/factor.rs", "poly/algebra_bridge.rs","poly/algebra_order.rs"):
            self.assertFalse(independent_core_path(Path(name)))

    def test_search_adapter_boundary(self):
        for source in ["use crate::poly::algebra_bridge as bridge;",
                       "use crate::poly::{self, algebra_bridge::{det, rref}};",
                       "crate::poly::factor::split(x)", "use crate::poly::factor as x;",
                       "use crate::poly::*;", "use crate::{poly::{factor as x, UniPoly}};",
                       "use crate::{engine as e, ast};", "crate::engine::solve(x)",
                       "math_algebra::rref(a, b)", "math_kernel::Builder::new()",
                       "crate::poly::algebra_order::propose(r)"]:
            self.assertTrue(solver_reference(source), source)
        self.assertFalse(solver_reference("// no poly::factor::split\nuse crate::poly::UniPoly;"))
        self.assertFalse(solver_reference("match x { EqScale { factor } => foo(factor) }"))

    def test_specialization_and_replay(self):
        self.assertFalse(check_text("roots.rs", "let x: i128 = 4"))
        for bad in ["mod v43_solve", "fn from_tka_345()", 'include!("source")',
                    '#[path = "../engine.rs"]', "fn solve_problem_78()"]:
            self.assertTrue(check_text("file.rs", bad))
        self.assertTrue(check_text("check.rs", "let x: f64 = 0.", trusted=True))

    def test_copied_body(self):
        body = "\n".join(f"let term_{n} = reduce(bound({n}));" for n in range(25))
        self.assertFalse(list(clones([("first", body)])))
        self.assertTrue(list(clones([("first", body), ("second", body.replace("\n", " // note\n"))])))


if __name__ == "__main__":
    unittest.main()
