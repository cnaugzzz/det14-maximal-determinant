import Mathlib

/-!
# DET14: shared definitions for the row-cloning step

Informal source: `candidate-proof.md`, Section 2 (PR #31 head `eda2d25b`, presentation
revision PR #34 head `1133881d`). With the two selected indices moved to the end,

`G = [[A, a, b], [a*, 14, α], [b*, conj α, 14]]`, `p = a* A⁻¹ a`, `q = b* A⁻¹ b`,
`t = a* A⁻¹ b`, and the clone `G'` replaces `a` by `b` and `α` by `2`.
-/

namespace ResearchMath.Det14

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `twoExt A a b d α = [[A, a, b], [a*, d, α], [b*, conj α, d]]`, as a block matrix
indexed by `n ⊕ Fin 2` (the two selected indices last). -/
def twoExt (A : Matrix n n ℂ) (a b : n → ℂ) (d α : ℂ) :
    Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks A (Matrix.of fun i j => ![a i, b i] j)
    (Matrix.of ![star a, star b]) !![d, α; star α, d]

/-- The `A⁻¹`-sesquilinear form `x* A⁻¹ y` (`A⁻¹` is `Matrix.inv`, zero when singular). -/
noncomputable def form (A : Matrix n n ℂ) (x y : n → ℂ) : ℂ := star x ⬝ᵥ (A⁻¹ *ᵥ y)

end ResearchMath.Det14
