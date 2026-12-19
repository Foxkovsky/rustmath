import unittest

import check_bilingual as audit


class MultilingualTest(unittest.TestCase):
    def setUp(self):
        labels = {"en": "Solve the equation", "ru": "Решить уравнение",
                  "es": "Resolver la ecuación", "fr": "Résoudre l’équation",
                  "de": "Gleichung lösen", "ar": "حل المعادلة",
                  "zh-Hans": "解方程", "pt-BR": "Resolver a equação"}
        self.cases = {"a": dict(latex="x=1", domain="algebra", actions="keys")}
        self.rows = [dict(id="a", locale=tag, prose={"step": label}, lint_count=0,
                          domain="algebra", latex="x=1", solve_ok=True, verified=True,
                          keyboard=dict(ok=True, semantic_match=True, total_actions=3))
                     for tag, label in labels.items()]

    def test_exact_matrix(self):
        self.assertEqual(len(audit.ALL_LOCALES), 8)
        audit.check_coverage(self.cases, self.rows, audit.ALL_LOCALES)
        for rows in (self.rows[:-1], self.rows[:-1] + self.rows[:1]):
            with self.assertRaises(ValueError):
                audit.check_coverage(self.cases, rows, audit.ALL_LOCALES)
        audit.check_coverage(self.cases, self.rows[:2], audit.BILINGUAL)

    def test_translation_and_keyboard_failures_are_locale_specific(self):
        report = audit.report(self.cases, self.rows)
        self.assertTrue(all(group["passed"] == 1 for group in report.values()))
        self.rows[2]["prose"]["step"] = "Solve the equation"
        self.rows[3]["keyboard"]["semantic_match"] = False
        self.rows[4]["prose"].clear()
        self.rows[5]["prose"]["step"] = "Equation solution"
        self.rows[6]["prose"]["step"] = "Решить уравнение"
        report = audit.report(self.cases, self.rows)
        self.assertEqual({tag for tag, group in report.items() if group["failures"]},
                         {"es", "fr", "de", "ar", "zh-Hans"})

    def test_expected_error_still_requires_translation(self):
        self.cases["a"] = dict(domain="error-ux", latex="(", expected="PARSE_ERROR")
        for row in self.rows:
            row.update(domain="error-ux", latex="(", solve_ok=False, error_code="PARSE_ERROR",
                       keyboard=None, prose={"error": "Invalid expression"})
        report = audit.report(self.cases, self.rows)
        self.assertEqual(report["en"]["passed"], 1)
        self.assertEqual(report["pt-BR"]["passed"], 0)

    def test_partial_fallback_and_empty_error(self):
        english = {"error": "Unsupported", "action": "Try another expression"}
        for error in ("", "Unsupported", "خطأ: Solve the equation"):
            with self.subTest(error=error):
                issues = audit.translation_issues("ar", {"error": error, "action": "حاول مرة أخرى"}, english)
                self.assertTrue(list(issues))
        self.assertTrue(list(audit.translation_issues("en", {"error": "", "action": "Retry"}, {})))
