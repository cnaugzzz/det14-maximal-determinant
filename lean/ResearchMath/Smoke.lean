import Mathlib.Tactic.NormNum

namespace ResearchMath

/-- A small compilation check for the pinned mathlib environment. -/
theorem two_add_two : (2 : ℕ) + 2 = 4 := by
  norm_num

end ResearchMath

#print axioms ResearchMath.two_add_two
