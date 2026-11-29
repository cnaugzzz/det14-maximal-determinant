import ResearchMath.Problems.Det14.C3Shape4333

/-! DET14 C3 finite evaluation for the deletion shape `[4, 4, 4, 1]` (`tab:ext`). -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem cap_4441 : normCap [4, 4, 4, 1] = 27 := by
  decide_cbv

theorem representatives_length_4441 : (representatives [4, 4, 4, 1]).length = 200 := by
  decide_cbv

theorem passing_certificate_4441 : passing [4, 4, 4, 1] =
    [[[(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0), (2, 0)],
      [(-1, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0)]],
     [[(2, 0), (2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0)]]] := by
  decide_cbv

theorem passing_length_4441 : (passing [4, 4, 4, 1]).length = 4 := by
  rewrite [passing_certificate_4441]
  decide

theorem passing_are_block_4441 : (passing [4, 4, 4, 1]).all blockCriterion = true := by
  rewrite [passing_certificate_4441]
  decide

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.cap_4441
#print axioms ResearchMath.Det14.C3.representatives_length_4441
#print axioms ResearchMath.Det14.C3.passing_certificate_4441
#print axioms ResearchMath.Det14.C3.passing_length_4441
#print axioms ResearchMath.Det14.C3.passing_are_block_4441
