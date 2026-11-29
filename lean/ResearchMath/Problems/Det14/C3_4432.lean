import ResearchMath.Problems.Det14.C3Shape4333

/-! DET14 C3 finite evaluation for the deletion shape `[4, 4, 3, 2]` (`tab:ext`). -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem cap_4432 : normCap [4, 4, 3, 2] = 27 := by
  decide_cbv

theorem representatives_length_4432 : (representatives [4, 4, 3, 2]).length = 226 := by
  decide_cbv

theorem passing_certificate_4432 : passing [4, 4, 3, 2] =
    [[[(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0)]],
     [[(2, 0), (2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0)]]] := by
  decide_cbv

theorem passing_length_4432 : (passing [4, 4, 3, 2]).length = 4 := by
  rewrite [passing_certificate_4432]
  decide

theorem passing_are_block_4432 : (passing [4, 4, 3, 2]).all blockCriterion = true := by
  rewrite [passing_certificate_4432]
  decide

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.cap_4432
#print axioms ResearchMath.Det14.C3.representatives_length_4432
#print axioms ResearchMath.Det14.C3.passing_certificate_4432
#print axioms ResearchMath.Det14.C3.passing_length_4432
#print axioms ResearchMath.Det14.C3.passing_are_block_4432
