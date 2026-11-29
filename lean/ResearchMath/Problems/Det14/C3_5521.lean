import ResearchMath.Problems.Det14.C3Shape4333

/-! DET14 C3 finite evaluation for the deletion shape `[5, 5, 2, 1]` (`tab:ext`). -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem cap_5521 : normCap [5, 5, 2, 1] = 27 := by
  decide_cbv

theorem representatives_length_5521 : (representatives [5, 5, 2, 1]).length = 193 := by
  decide_cbv

theorem passing_certificate_5521 : passing [5, 5, 2, 1] =
    [[[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0)],
      [(-1, 0)]]] := by
  decide_cbv

theorem passing_length_5521 : (passing [5, 5, 2, 1]).length = 1 := by
  rewrite [passing_certificate_5521]
  decide

theorem passing_are_block_5521 : (passing [5, 5, 2, 1]).all blockCriterion = true := by
  rewrite [passing_certificate_5521]
  decide

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.cap_5521
#print axioms ResearchMath.Det14.C3.representatives_length_5521
#print axioms ResearchMath.Det14.C3.passing_certificate_5521
#print axioms ResearchMath.Det14.C3.passing_length_5521
#print axioms ResearchMath.Det14.C3.passing_are_block_5521
