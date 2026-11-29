import ResearchMath.Problems.Det14.C3Shape4333
import ResearchMath.Problems.Det14.C3Chunks

/-! DET14 C3 finite evaluation for the deletion shape `[5, 3, 3, 2]` (`tab:ext`). -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem cap_5332 : normCap [5, 3, 3, 2] = 29 := by
  decide_cbv

theorem representatives_length_5332 : (representatives [5, 3, 3, 2]).length = 582 := by
  rewrite [representatives_as_chunks, length_two_flatMaps]
  decide_cbv

theorem passing_certificate_5332 : passing [5, 3, 3, 2] =
    [[[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0)]]] := by
  rewrite [passing, representatives_as_chunks, filter_two_flatMaps]
  decide_cbv

theorem passing_length_5332 : (passing [5, 3, 3, 2]).length = 3 := by
  rewrite [passing_certificate_5332]
  decide

theorem passing_are_block_5332 : (passing [5, 3, 3, 2]).all blockCriterion = true := by
  rewrite [passing_certificate_5332]
  decide

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.cap_5332
#print axioms ResearchMath.Det14.C3.representatives_length_5332
#print axioms ResearchMath.Det14.C3.passing_certificate_5332
#print axioms ResearchMath.Det14.C3.passing_length_5332
#print axioms ResearchMath.Det14.C3.passing_are_block_5332
