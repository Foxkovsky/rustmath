import unittest

from release_rubric import check_reviews


class ReleaseRubricTest(unittest.TestCase):
    def setUp(self):
        self.cases = {(str(i), locale): ("algebra", str(i))
                      for i in range(2) for locale in ("en", "ru")}
        self.reviews = [
            dict(id=key, locale=locale, evidence=digest, scores=[5, 5, 5, 5, 5, 5],
                 observation="Both parameter branches are derived.", surface="steps_spine",
                 change="Put the zero case first.", effort="low", impact="medium", blockers=[])
            for (key, locale), (_, digest) in self.cases.items()
        ]

    def test_exact_coverage_and_current_evidence(self):
        self.assertFalse(check_reviews(self.cases, self.reviews))
        self.assertTrue(check_reviews(self.cases, self.reviews[:-1]))
        self.assertTrue(check_reviews(self.cases, self.reviews + self.reviews[:1]))
        self.reviews[0]["evidence"] = "previous build"
        self.assertTrue(check_reviews(self.cases, self.reviews))

    def test_no_pooling_locales_or_averaging_away_blockers(self):
        self.reviews[0]["scores"][0] = 4
        self.assertTrue(check_reviews(self.cases, self.reviews))
        self.reviews[0]["scores"][0] = 5
        for review in self.reviews:
            if review["locale"] == "ru":
                review["scores"] = [5, 4, 4, 4, 4, 4]
        self.assertTrue(check_reviews(self.cases, self.reviews))

    def test_rejects_missing_or_invalid_scores_and_explicit_defects(self):
        for value in (None, [], [5] * 5, [5] * 7, [5, 5, 5, 5, 5, 6], [5, True, 5, 5, 5, 5]):
            self.reviews[0]["scores"] = value
            self.assertTrue(check_reviews(self.cases, self.reviews))
        self.reviews[0].update(scores=[5] * 6, blockers=["P1: denominator clipped"])
        self.assertTrue(check_reviews(self.cases, self.reviews))
