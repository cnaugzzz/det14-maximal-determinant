import ResearchMath.Problems.Det14.C3Shape4333
import ResearchMath.Problems.Det14.C3Chunks

/-! DET14 C3 finite evaluation for the deletion shape `[5, 4, 4]` (`tab:ext`). -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem cap_544 : normCap [5, 4, 4] = 30 := by
  decide_cbv

theorem representatives_length_544 : (representatives [5, 4, 4]).length = 285 := by
  rewrite [representatives_as_chunks, length_two_flatMaps]
  decide_cbv

theorem passing_certificate_544 : passing [5, 4, 4] =
    [[[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0), (2, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)]],
     [[(2, 0), (2, 0), (2, 0), (2, 0), (2, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)]]] := by
  rewrite [passing, representatives_as_chunks, filter_two_flatMaps]
  decide_cbv

theorem passing_length_544 : (passing [5, 4, 4]).length = 4 := by
  rewrite [passing_certificate_544]
  decide

theorem passing_are_block_544 : (passing [5, 4, 4]).all blockCriterion = true := by
  rewrite [passing_certificate_544]
  decide

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.cap_544
#print axioms ResearchMath.Det14.C3.representatives_length_544
#print axioms ResearchMath.Det14.C3.passing_certificate_544
#print axioms ResearchMath.Det14.C3.passing_length_544
#print axioms ResearchMath.Det14.C3.passing_are_block_544
