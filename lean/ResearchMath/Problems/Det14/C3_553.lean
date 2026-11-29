import ResearchMath.Problems.Det14.C3Shape4333
import ResearchMath.Problems.Det14.C3Chunks

/-! DET14 C3 finite evaluation for the deletion shape `[5, 5, 3]` (`tab:ext`). -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem cap_553 : normCap [5, 5, 3] = 28 := by
  decide_cbv

theorem representatives_length_553 : (representatives [5, 5, 3]).length = 281 := by
  rewrite [representatives_as_chunks, length_two_flatMaps]
  decide_cbv

theorem passing_certificate_553 : passing [5, 5, 3] =
    [[[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0)]],
     [[(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(-1, 0), (-1, 0), (-1, 0), (-1, 0), (-1, 0)],
      [(2, 0), (2, 0), (2, 0)]]] := by
  rewrite [passing, representatives_as_chunks, filter_two_flatMaps]
  decide_cbv

theorem passing_length_553 : (passing [5, 5, 3]).length = 2 := by
  rewrite [passing_certificate_553]
  decide

theorem passing_are_block_553 : (passing [5, 5, 3]).all blockCriterion = true := by
  rewrite [passing_certificate_553]
  decide

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.cap_553
#print axioms ResearchMath.Det14.C3.representatives_length_553
#print axioms ResearchMath.Det14.C3.passing_certificate_553
#print axioms ResearchMath.Det14.C3.passing_length_553
#print axioms ResearchMath.Det14.C3.passing_are_block_553
