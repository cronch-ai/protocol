"""The outcome of check_release.py for each case: python3 test_check_release.py"""

import unittest
from check_release import AGREE, DISAGREE, REVIEW, FAILED, Row, compare, decide, unlisted_fields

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

    def test_same_verdicts_unchanged_kernel_agree(self):
        self.assertEqual(decide([same], kernel_changed=False, reviewed=False), AGREE)

    def test_a_changed_kernel_needs_review_then_agrees(self):
        self.assertEqual(decide([same], kernel_changed=True, reviewed=False), REVIEW)
        self.assertEqual(decide([same], kernel_changed=True, reviewed=True), AGREE)

    def test_a_kernel_that_accepts_more_disagrees(self):
        self.assertEqual(decide([same, eta_partial], kernel_changed=True, reviewed=True), DISAGREE)

    def test_a_kernel_that_accepts_less_disagrees(self):
        less = Row("p1", listed=A, candidate=R, nanoda=A)
        self.assertEqual(decide([less], kernel_changed=False, reviewed=False), DISAGREE)

    def test_nanoda_disagreeing_with_the_listed_kernel_needs_review(self):
        self.assertEqual(decide([Row("p1", A, A, R)], kernel_changed=False, reviewed=True), REVIEW)

    def test_a_field_that_the_table_lacks_needs_review(self):
        table = "## Appendix A. Fields\n| `types.hasEta` | Bool |\n| `types.numParams` | Nat |\n"
        self.assertEqual(unlisted_fields("types.hasEta Bool\ntypes.numParams Nat\n", table), [])
        new = unlisted_fields("types.numParams Name\ntypes.arity Nat\n", table)
        self.assertEqual(new, ["types.numParams Name", "types.arity Nat"])
        self.assertEqual(decide([same], kernel_changed=False, reviewed=True, new_fields=tuple(new)), REVIEW)

    def test_no_verdict_means_no_conclusion(self):
        crashed = Row("p1", listed=A, candidate="error", nanoda=A)
        self.assertEqual(decide([crashed], kernel_changed=False, reviewed=False), FAILED)
        self.assertEqual(decide([Row("p1", A, A, "error")], kernel_changed=False, reviewed=False), FAILED)


if __name__ == "__main__":
    unittest.main()
