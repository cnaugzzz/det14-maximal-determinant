import ResearchMath.Problems.Det14.C3Shape4333
import ResearchMath.Problems.Det14.C3Chunks

/-! DET14 C3 finite evaluation for the deletion shape `[6, 4, 3]` (`tab:ext`). -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem cap_643 : normCap [6, 4, 3] = 30 := by
  decide_cbv

theorem representatives_length_643 : (representatives [6, 4, 3]).length = 280 := by
  rewrite [representatives_as_chunks, length_two_flatMaps]
  decide_cbv

theorem passing_certificate_643 : passing [6, 4, 3] =
    [[[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0)]]] := by
  rewrite [passing, representatives_as_chunks, filter_two_flatMaps]
  decide_cbv

theorem passing_length_643 : (passing [6, 4, 3]).length = 1 := by
  rewrite [passing_certificate_643]
  decide

theorem passing_are_block_643 : (passing [6, 4, 3]).all blockCriterion = true := by
  rewrite [passing_certificate_643]
  decide

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.cap_643
#print axioms ResearchMath.Det14.C3.representatives_length_643
#print axioms ResearchMath.Det14.C3.passing_certificate_643
#print axioms ResearchMath.Det14.C3.passing_length_643
#print axioms ResearchMath.Det14.C3.passing_are_block_643
