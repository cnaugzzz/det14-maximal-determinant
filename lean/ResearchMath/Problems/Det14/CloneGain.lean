import ResearchMath.Problems.Det14.Defs

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cauchy–Schwarz for the form of a positive-definite matrix: |a* A⁻¹ b|^2 ≤ (a* A⁻¹ a)(b* A⁻¹ b). -/
theorem normSq_form_le (A : Matrix n n ℂ) (hA : A.PosDef) (a b : n → ℂ) :
    Complex.normSq (form A a b) ≤ (form A a a).re * (form A b b).re := by
  have hB : A⁻¹.PosDef := hA.inv
  have hcs := hB.star_dotProduct_mulVec_mul_le a b
  have ha : 0 ≤ form A a a := hB.posSemidef.dotProduct_mulVec_nonneg a
  have hb : 0 ≤ form A b b := hB.posSemidef.dotProduct_mulVec_nonneg b
  change star (form A a b) * form A a b ≤ form A a a * form A b b at hcs
  rw [Complex.nonneg_iff] at ha hb
  rw [Complex.le_def] at hcs
  obtain ⟨hre, -⟩ := hcs
  have h1 : (star (form A a b) * form A a b).re = Complex.normSq (form A a b) := by
    rw [Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [h1, Complex.mul_re, ← ha.2, ← hb.2] at hre
  simpa using hre

/-- Scalar core of the strict-improvement estimate (paper: gain ≥ 14(p-q) - 4(√(pq) - q) ≥ 12(p-q)). -/
theorem clone_gain_ge (p q : ℝ) (t α : ℂ) (hq : 0 ≤ q) (hpq : q ≤ p) (hp2 : p < 2)
    (ht : Complex.normSq t ≤ p * q) (hα : 2 ≤ ‖α‖) :
    12 * (p - q) ≤ (p - q) * (14 - q) - (2 - q) ^ 2 + Complex.normSq (α - t) := by
  set s := ‖t‖ with hs_def
  have hs0 : 0 ≤ s := norm_nonneg t
  have hs2 : s ^ 2 ≤ p * q := by rw [hs_def, ← Complex.normSq_eq_norm_sq]; exact ht
  set g := Real.sqrt (p * q) with hg_def
  have hpq0 : 0 ≤ p * q := by nlinarith
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = p * q := Real.sq_sqrt hpq0
  have hsg : s ≤ g := by
    rw [hg_def]; exact Real.le_sqrt_of_sq_le hs2
  have hgpq : g ≤ (p + q) / 2 := by nlinarith [sq_nonneg (p - q), sq_nonneg (g - (p + q) / 2)]
  have hnorm : 2 - s ≤ ‖α - t‖ := by
    have := norm_sub_norm_le α t
    linarith
  have h2s : 0 ≤ 2 - s := by linarith
  have hsq : (2 - s) ^ 2 ≤ Complex.normSq (α - t) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ h2s hnorm 2
  -- reduce to (2-p)(2-q) ≤ (2-s)^2
  have key : (2 - p) * (2 - q) ≤ (2 - s) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsg) (by linarith : (0:ℝ) ≤ 4 - g - s)]
  nlinarith
end ResearchMath.Det14

#print axioms ResearchMath.Det14.normSq_form_le
#print axioms ResearchMath.Det14.clone_gain_ge
