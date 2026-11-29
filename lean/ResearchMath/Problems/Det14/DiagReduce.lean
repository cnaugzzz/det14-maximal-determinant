import ResearchMath.Problems.Det14.CloneDet
import ResearchMath.Problems.Det14.CloneGain

/-!
# DET14: diagonal reduction in determinant form (Section 2, `p < 2`)

Paper route: `det G > 12 Δ_{m-1} ≥ 12 det G_î`. With `î` the overwritten index (`inr 0`),
`G_î = [[A, b], [b*, 14]]` and `det G_î = det A (14 - q)` (`det_oneExt`); then
`det G - 12 det G_î = det A ((2 - p)(14 - q) - |α - t|²)`, so `q < 14` gives `p < 2`.
Proofs written by the Fable statement reviewer as scratch probes (AIP-261128-1442-C) and
adopted unchanged apart from names. Identifying `G_î` with the principal submatrix of a
reindexed matrix, and `Δ_{m-1}`, are not formalized here.
-/

namespace ResearchMath.Det14
open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem p_lt_two_of_gain (p q s : ℝ) (hq14 : q < 14) (hs : 0 ≤ s)
    (h : 12 * (14 - q) < (14 - p) * (14 - q) - s) : p < 2 := by
  by_contra hp
  push Not at hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_pos.mpr hq14).le]

/-- One-column bordered determinant (det of the principal submatrix `G_î`). -/
theorem det_oneExt (A : Matrix n n ℂ) (hA : A.PosDef) (b : n → ℂ) (c : ℂ) :
    (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
      (Matrix.of fun (_ : Unit) j => star (b j)) (Matrix.of fun _ _ => c)).det =
      A.det * (c - form A b b) := by
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc]
  congr 1
  rw [Matrix.det_unique]
  rfl

/-- Diagonal reduction in determinant form: `det G > 12 det G_î` (î = the `a`-index, so
`det G_î = det A (14 - q)`) and `q < 14` give `p < 2`. -/
theorem form_lt_two_of_det_gt (A : Matrix n n ℂ) (hA : A.PosDef) (a b : n → ℂ) (α : ℂ)
    (hq14 : (form A b b).re < 14)
    (h : 12 * (A.det * (14 - form A b b)).re < (twoExt A a b 14 α).det.re) :
    (form A a a).re < 2 := by
  have hdet := hA.det_pos
  have hd := Complex.pos_iff.mp hdet
  have hp : 0 ≤ form A a a := hA.inv.posSemidef.dotProduct_mulVec_nonneg a
  have hq : 0 ≤ form A b b := hA.inv.posSemidef.dotProduct_mulVec_nonneg b
  obtain ⟨-, hpim⟩ := Complex.nonneg_iff.mp hp
  obtain ⟨-, hqim⟩ := Complex.nonneg_iff.mp hq
  have hP : form A a a = ((form A a a).re : ℂ) := Complex.ext rfl hpim.symm
  have hQ : form A b b = ((form A b b).re : ℂ) := Complex.ext rfl hqim.symm
  have hD : A.det = (A.det.re : ℂ) := Complex.ext rfl hd.2.symm
  have hN : (α - form A a b) * star (α - form A a b) =
      ((Complex.normSq (α - form A a b) : ℝ) : ℂ) := Complex.mul_conj _
  have key : (twoExt A a b 14 α).det =
      ((A.det.re * ((14 - (form A a a).re) * (14 - (form A b b).re)
        - Complex.normSq (α - form A a b)) : ℝ) : ℂ) := by
    rw [det_twoExt A hA.isHermitian (isUnit_iff_ne_zero.mpr hdet.ne') a b 14 α, hN]
    conv_lhs => rw [hD, hP, hQ]
    push_cast <;> ring
  have key2 : A.det * (14 - form A b b) = ((A.det.re * (14 - (form A b b).re) : ℝ) : ℂ) := by
    conv_lhs => rw [hD, hQ]
    push_cast <;> ring
  rw [key, key2, Complex.ofReal_re, Complex.ofReal_re] at h
  have hN0 := Complex.normSq_nonneg (α - form A a b)
  have h' : 12 * (14 - (form A b b).re) < (14 - (form A a a).re) * (14 - (form A b b).re)
      - Complex.normSq (α - form A a b) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hd.1.le]
  exact p_lt_two_of_gain _ _ _ hq14 hN0 h'

end ResearchMath.Det14

#print axioms ResearchMath.Det14.det_oneExt
#print axioms ResearchMath.Det14.form_lt_two_of_det_gt
