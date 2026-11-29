import ResearchMath.Problems.Det14.Defs

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Strict Schur-complement criterion (positive-definite version of
`Matrix.PosDef.fromBlocks₁₁`). -/
theorem posDef_fromBlocks₁₁_iff {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (hA : A.PosDef) (B : Matrix n m ℂ) (D : Matrix m m ℂ) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (Matrix.isUnit_iff_isUnit_det A |>.mp hA.isUnit)
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  constructor
  · intro h
    have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef := (hA.fromBlocks₁₁ B D).mp h.posSemidef
    rw [hS.posDef_iff_det_ne_zero]
    have := (h.posSemidef.posDef_iff_det_ne_zero).mp h
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at this
    exact right_ne_zero_of_mul this
  · intro h
    have hP : (Matrix.fromBlocks A B Bᴴ D).PosSemidef := (hA.fromBlocks₁₁ B D).mpr h.posSemidef
    rw [hP.posDef_iff_det_ne_zero, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact mul_ne_zero hdet (h.posSemidef.posDef_iff_det_ne_zero.mp h)

/-- The 2x2 Schur complement `[[14 - r, 2 - r], [2 - r, 14 - r]]` is positive definite for `r < 8`. -/
theorem posDef_two_by_two (r : ℝ) (hr : r < 8) :
    (!![14 - (r : ℂ), 2 - r; 2 - r, 14 - r]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro x hx
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hx
      ext i
      fin_cases i
      · exact hc.1
      · exact hc.2
    have hS : 0 < (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
      rcases hx' with h | h
      · have : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr h
        rw [Complex.normSq_apply] at this
        nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
      · have : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr h
        rw [Complex.normSq_apply] at this
        nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
    rw [Complex.pos_iff]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    constructor
    · rcases le_or_gt 2 r with h2 | h2
      · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (sq_nonneg ((x 0).re - (x 1).re)) (sq_nonneg ((x 0).im - (x 1).im))), mul_pos (by linarith : (0:ℝ) < 16 - 2 * r) hS]
      · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - r) (add_nonneg (sq_nonneg ((x 0).re + (x 1).re)) (sq_nonneg ((x 0).im + (x 1).im)))]
    · ring

/-- The off-diagonal blocks of `twoExt` are conjugate transposes of each other. -/
theorem twoExt_eq_fromBlocks (A : Matrix n n ℂ) (a b : n → ℂ) (d α : ℂ) :
    twoExt A a b d α = Matrix.fromBlocks A (Matrix.of fun i j => ![a i, b i] j)
      (Matrix.of fun i j => ![a i, b i] j)ᴴ !![d, α; star α, d] := by
  rw [twoExt]
  congr 1
  ext i j
  fin_cases i <;> simp

/-- The clone `G'` stays positive definite (paper: Schur complement eigenvalues 12, 16 - 2q). -/
theorem posDef_twoExt_clone (A : Matrix n n ℂ) (hA : A.PosDef) (b : n → ℂ)
    (hq : (form A b b).re < 8) : (twoExt A b b 14 2).PosDef := by
  set q := form A b b with hqdef
  have hqim : q.im = 0 := by
    have h1 : star q = q := hA.isHermitian.inv.star_dotProduct_mulVec_comm b b
    have := congrArg Complex.im h1
    simp at this
    linarith
  rw [twoExt_eq_fromBlocks, posDef_fromBlocks₁₁_iff A hA]
  have hS : (!![(14 : ℂ), 2; star 2, 14] - (Matrix.of fun i j => ![b i, b i] j)ᴴ * A⁻¹ *
      (Matrix.of fun i j => ![b i, b i] j)) = !![14 - q, 2 - q; 2 - q, 14 - q] := by
    rw [Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hq' : q = (q.re : ℂ) := Complex.ext (by simp) (by simp [hqim])
  rw [hS, hq']
  exact posDef_two_by_two q.re hq

/-- Final Schur step of diagonal reduction: if `[[A, a], [a*, c]]` is positive definite then
`a* A⁻¹ a < c`. (Deriving `p < 2` itself: `form_lt_two_of_det_gt` in `DiagReduce.lean`.) -/
theorem form_re_lt_of_posDef (A : Matrix n n ℂ) (hA : A.PosDef) (a : n → ℂ) (c : ℝ)
    (h : (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => a i)
      (Matrix.of fun (_ : Unit) j => star (a j)) (Matrix.of fun _ _ => (c : ℂ))).PosDef) :
    (form A a a).re < c := by
  have hB : (Matrix.of fun (_ : Unit) j => star (a j)) =
      (Matrix.of fun i (_ : Unit) => a i)ᴴ := by
    ext; simp
  rw [hB, posDef_fromBlocks₁₁_iff A hA] at h
  have h0 := h.diag_pos (i := ())
  rw [Matrix.mul_assoc] at h0
  change 0 < (c : ℂ) - form A a a at h0
  have := (Complex.pos_iff.mp h0).1
  simp at this
  linarith

end ResearchMath.Det14

#print axioms ResearchMath.Det14.twoExt_eq_fromBlocks
#print axioms ResearchMath.Det14.posDef_twoExt_clone
#print axioms ResearchMath.Det14.form_re_lt_of_posDef
