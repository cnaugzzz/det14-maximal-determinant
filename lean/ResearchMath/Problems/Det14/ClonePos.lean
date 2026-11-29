import ResearchMath.Problems.Det14.CloneMain
import ResearchMath.Problems.Det14.ClonePosDef

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a common level of the quadratic form, distinct vectors have strictly smaller
real cross term. This is positivity of the form on their difference. -/
private theorem re_form_lt_of_ne (A : Matrix n n ℂ) (hA : A.PosDef) (a b : n → ℂ)
    (he : (form A a a).re = (form A b b).re) (hne : a ≠ b) :
    (form A a b).re < (form A b b).re := by
  have hpos : 0 < form A (a - b) (a - b) :=
    hA.inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hexpand : form A (a - b) (a - b) =
      (form A a a - form A b a) - (form A a b - form A b b) := by
    simp only [form, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  have hstar : star (form A a b) = form A b a :=
    hA.isHermitian.inv.star_dotProduct_mulVec_comm a b
  have hcross : (form A a b).re = (form A b a).re := by
    simpa using congrArg Complex.re hstar
  have hre := (Complex.pos_iff.mp hpos).1
  rw [hexpand] at hre
  simp only [Complex.sub_re] at hre
  linarith only [hre, he, hcross]

/-- Strictness cases of Section 2. `hα` encodes that the only element of `R = 2 + 3ℤ[ω]` of
modulus exactly 2 is `2`. -/
theorem clone_gain_pos (A : Matrix n n ℂ) (hA : A.PosDef) (a b : n → ℂ) (α : ℂ)
    (hpq : (form A b b).re ≤ (form A a a).re) (hp2 : (form A a a).re < 2)
    (hα : 2 < ‖α‖ ∨ α = 2)
    (hstrict : (form A b b).re < (form A a a).re ∨ 2 < ‖α‖ ∨ a ≠ b) :
    0 < ((twoExt A b b 14 2).det - (twoExt A a b 14 α).det).re := by
  have hq : 0 ≤ form A b b := hA.inv.posSemidef.dotProduct_mulVec_nonneg b
  obtain ⟨hqre, hqim⟩ := Complex.nonneg_iff.mp hq
  have ht := normSq_form_le A hA a b
  have hgain : 0 < ((form A a a).re - (form A b b).re) * (14 - (form A b b).re)
      - (2 - (form A b b).re) ^ 2 + Complex.normSq (α - form A a b) := by
    rcases lt_or_eq_of_le hpq with hlt | he
    · have hαle : 2 ≤ ‖α‖ := by
        rcases hα with h | rfl
        · exact h.le
        · simp
      exact (mul_pos (by norm_num : (0 : ℝ) < 12) (sub_pos.mpr hlt)).trans_le
        (clone_gain_ge _ _ _ α hqre hpq hp2 ht hαle)
    · have hdist : 2 - (form A b b).re < ‖α - form A a b‖ := by
        rcases hα with habs | rfl
        · -- Here p = q, so Cauchy–Schwarz bounds the cross term's norm by q.
          rw [← he, Complex.normSq_eq_norm_sq] at ht
          have hnorm : ‖form A a b‖ ≤ (form A b b).re :=
            (sq_le_sq₀ (norm_nonneg _) hqre).mp (by simpa only [sq] using ht)
          linarith only [habs, hnorm, norm_sub_norm_le α (form A a b)]
        · have hne : a ≠ b := by
            rcases hstrict with h | h | h
            · exact (h.ne he).elim
            · simp at h
            · exact h
          have hre := re_form_lt_of_ne A hA a b he.symm hne
          calc
            2 - (form A b b).re < 2 - (form A a b).re := sub_lt_sub_left hre 2
            _ = ((2 : ℂ) - form A a b).re := by simp
            _ ≤ _ := Complex.re_le_norm _
      have hsq : (2 - (form A b b).re) ^ 2 < Complex.normSq (α - form A a b) := by
        rw [Complex.normSq_eq_norm_sq]
        exact (sq_lt_sq₀ (sub_nonneg.mpr (hpq.trans hp2.le)) (norm_nonneg _)).mpr hdist
      rw [← he, sub_self, zero_mul, zero_sub]
      linarith only [hsq]
  have hdet := hA.det_pos
  have hd := Complex.pos_iff.mp hdet
  have mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  rw [det_clone_sub A hA.isHermitian (isUnit_iff_ne_zero.mpr hdet.ne') a b α, mul_star]
  simpa only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, ← hd.2, ← hqim,
    mul_zero, zero_mul, sub_zero] using mul_pos hd.1 hgain

end ResearchMath.Det14

#print axioms ResearchMath.Det14.clone_gain_pos
