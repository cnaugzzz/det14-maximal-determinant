import ResearchMath.Problems.Det14.Defs

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem star_form (A : Matrix n n ℂ) (hA : A.IsHermitian) (x y : n → ℂ) :
    star (form A x y) = form A y x :=
  hA.inv.star_dotProduct_mulVec_comm x y

theorem det_twoExt (A : Matrix n n ℂ) (hA : A.IsHermitian) (hdet : IsUnit A.det)
    (a b : n → ℂ) (d α : ℂ) :
    (twoExt A a b d α).det =
      A.det * ((d - form A a a) * (d - form A b b)
        - (α - form A a b) * star (α - form A a b)) := by
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hdet
  rw [twoExt, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc,
    Matrix.det_fin_two]
  -- Associating the product as C * (A⁻¹ * B) exposes the four forms by definition.
  change A.det * ((d - form A a a) * (d - form A b b)
    - (α - form A a b) * (star α - form A b a)) = _
  rw [star_sub, star_form A hA a b]

/-- The paper's identity for (det G' - det G), G' = clone of row b with alpha replaced by 2. -/
theorem det_clone_sub (A : Matrix n n ℂ) (hA : A.IsHermitian) (hdet : IsUnit A.det)
    (a b : n → ℂ) (α : ℂ) :
    (twoExt A b b 14 2).det - (twoExt A a b 14 α).det =
      A.det * ((form A a a - form A b b) * (14 - form A b b) - (2 - form A b b) ^ 2
        + (α - form A a b) * star (α - form A a b)) := by
  rw [det_twoExt A hA hdet b b 14 2, det_twoExt A hA hdet a b 14 α,
    star_sub (2 : ℂ) (form A b b), star_ofNat, star_form A hA b b]
  ring

end ResearchMath.Det14

#print axioms ResearchMath.Det14.det_twoExt
#print axioms ResearchMath.Det14.det_clone_sub
