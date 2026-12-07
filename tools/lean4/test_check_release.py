"""The outcome of check_release.py for each case of the release rule: python3 test_check_release.py"""

import unittest
from check_release import JOIN, NEW_VERSION, REVIEW, STOP, FAILED, Row, compare, decide

A, R = "accepted", "rejected"
# eta_partial: `structure P (α : Type) where`, `theorem eta_partial (g : (α : Type) → P α) : g = @P.mk := rfl`.
eta_partial = Row("eta_partial", listed=R, candidate=A, nanoda=R)
same = Row("p1", listed=A, candidate=A, nanoda=A)


class Rule(unittest.TestCase):
    def test_compare(self):
        self.assertEqual(compare(A, A), "same")
        self.assertEqual(compare(R, R), "same")
        self.assertEqual(compare(R, A), "accepts more")
        self.assertEqual(compare(A, R), "accepts less")
        self.assertEqual(compare(A, "error"), "error")

    def test_same_verdicts_same_builtins_unchanged_kernel_joins(self):
        self.assertEqual(decide([], [same], kernel_changed=False, reviewed=False), JOIN)

    def test_a_changed_kernel_needs_review_then_joins(self):
        self.assertEqual(decide([], [same], kernel_changed=True, reviewed=False), REVIEW)
        self.assertEqual(decide([], [same], kernel_changed=True, reviewed=True), JOIN)

    def test_a_kernel_that_accepts_more_is_a_new_version(self):
        self.assertEqual(decide([], [same, eta_partial], kernel_changed=True, reviewed=True), NEW_VERSION)

    def test_a_built_in_that_translates_differently_is_a_new_version(self):
        self.assertEqual(decide(["String"], [same], kernel_changed=False, reviewed=False), NEW_VERSION)

    def test_a_kernel_that_accepts_less_stops_whatever_else_holds(self):
        less = Row("p1", listed=A, candidate=R, nanoda=A)
        self.assertEqual(decide(["String"], [eta_partial, less], kernel_changed=True, reviewed=True), STOP)

    def test_nanoda_disagreeing_with_the_listed_kernel_needs_review(self):
        self.assertEqual(decide([], [Row("p1", A, A, R)], kernel_changed=False, reviewed=True), REVIEW)

    def test_no_verdict_means_no_conclusion(self):
        crashed = Row("p1", listed=A, candidate="error", nanoda=A)
        self.assertEqual(decide([], [crashed], kernel_changed=False, reviewed=False), FAILED)
        self.assertEqual(decide([], [Row("p1", A, A, "error")], kernel_changed=False, reviewed=False), FAILED)


if __name__ == "__main__":
    unittest.main()
