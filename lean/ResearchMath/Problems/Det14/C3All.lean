import ResearchMath.Problems.Det14.C3_4432
import ResearchMath.Problems.Det14.C3_4441
import ResearchMath.Problems.Det14.C3_5332
import ResearchMath.Problems.Det14.C3_5422
import ResearchMath.Problems.Det14.C3_5431
import ResearchMath.Problems.Det14.C3_544
import ResearchMath.Problems.Det14.C3_5521
import ResearchMath.Problems.Det14.C3_553
import ResearchMath.Problems.Det14.C3_643

/-! DET14 C3: norm caps, representative counts, passing counts, and zero
non-block among the passing columns, in the row order of `tab:ext`. -/

namespace ResearchMath.Det14.C3

open C3Shape4333

theorem extension_table :
    (normCap [4, 3, 3, 3] = 27 ∧
      (representatives [4, 3, 3, 3]).length = 231 ∧
      (passing [4, 3, 3, 3]).length = 4 ∧
      (passing [4, 3, 3, 3]).all blockCriterion = true) ∧
    (normCap [4, 4, 3, 2] = 27 ∧
      (representatives [4, 4, 3, 2]).length = 226 ∧
      (passing [4, 4, 3, 2]).length = 4 ∧
      (passing [4, 4, 3, 2]).all blockCriterion = true) ∧
    (normCap [4, 4, 4, 1] = 27 ∧
      (representatives [4, 4, 4, 1]).length = 200 ∧
      (passing [4, 4, 4, 1]).length = 4 ∧
      (passing [4, 4, 4, 1]).all blockCriterion = true) ∧
    (normCap [5, 3, 3, 2] = 29 ∧
      (representatives [5, 3, 3, 2]).length = 582 ∧
      (passing [5, 3, 3, 2]).length = 3 ∧
      (passing [5, 3, 3, 2]).all blockCriterion = true) ∧
    (normCap [5, 4, 2, 2] = 28 ∧
      (representatives [5, 4, 2, 2]).length = 561 ∧
      (passing [5, 4, 2, 2]).length = 2 ∧
      (passing [5, 4, 2, 2]).all blockCriterion = true) ∧
    (normCap [5, 4, 3, 1] = 29 ∧
      (representatives [5, 4, 3, 1]).length = 498 ∧
      (passing [5, 4, 3, 1]).length = 3 ∧
      (passing [5, 4, 3, 1]).all blockCriterion = true) ∧
    (normCap [5, 4, 4] = 30 ∧
      (representatives [5, 4, 4]).length = 285 ∧
      (passing [5, 4, 4]).length = 4 ∧
      (passing [5, 4, 4]).all blockCriterion = true) ∧
    (normCap [5, 5, 2, 1] = 27 ∧
      (representatives [5, 5, 2, 1]).length = 193 ∧
      (passing [5, 5, 2, 1]).length = 1 ∧
      (passing [5, 5, 2, 1]).all blockCriterion = true) ∧
    (normCap [5, 5, 3] = 28 ∧
      (representatives [5, 5, 3]).length = 281 ∧
      (passing [5, 5, 3]).length = 2 ∧
      (passing [5, 5, 3]).all blockCriterion = true) ∧
    (normCap [6, 4, 3] = 30 ∧
      (representatives [6, 4, 3]).length = 280 ∧
      (passing [6, 4, 3]).length = 1 ∧
      (passing [6, 4, 3]).all blockCriterion = true) :=
  ⟨⟨C3Shape4333.cap_eq, C3Shape4333.representatives_length,
     C3Shape4333.passing_length, C3Shape4333.passing_are_block⟩,
   ⟨cap_4432, representatives_length_4432, passing_length_4432, passing_are_block_4432⟩,
   ⟨cap_4441, representatives_length_4441, passing_length_4441, passing_are_block_4441⟩,
   ⟨cap_5332, representatives_length_5332, passing_length_5332, passing_are_block_5332⟩,
   ⟨cap_5422, representatives_length_5422, passing_length_5422, passing_are_block_5422⟩,
   ⟨cap_5431, representatives_length_5431, passing_length_5431, passing_are_block_5431⟩,
   ⟨cap_544, representatives_length_544, passing_length_544, passing_are_block_544⟩,
   ⟨cap_5521, representatives_length_5521, passing_length_5521, passing_are_block_5521⟩,
   ⟨cap_553, representatives_length_553, passing_length_553, passing_are_block_553⟩,
   ⟨cap_643, representatives_length_643, passing_length_643, passing_are_block_643⟩⟩

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.extension_table
