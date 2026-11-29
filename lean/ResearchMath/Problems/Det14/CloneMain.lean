import ResearchMath.Problems.Det14.CloneDet
import ResearchMath.Problems.Det14.CloneGain

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Section 2 gain estimate (non-strict): `det G' - det G ≥ 12 (p - q) det A`.
The strict cases are `clone_gain_pos` in `ClonePos.lean`. -/
theorem clone_gain (A : Matrix n n ℂ) (hA : A.PosDef) (a b : n → ℂ) (α : ℂ)
    (hpq : (form A b b).re ≤ (form A a a).re) (hp2 : (form A a a).re < 2) (hα : 2 ≤ ‖α‖) :
    12 * ((form A a a).re - (form A b b).re) * A.det.re ≤
      ((twoExt A b b 14 2).det - (twoExt A a b 14 α).det).re := by
  have hdet := hA.det_pos
  have hd := Complex.pos_iff.mp hdet
  have hq : 0 ≤ form A b b := hA.inv.posSemidef.dotProduct_mulVec_nonneg b
  obtain ⟨hqre, hqim⟩ := Complex.nonneg_iff.mp hq
  have hgain := clone_gain_ge _ _ _ α hqre hpq hp2 (normSq_form_le A hA a b) hα
  have mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  rw [det_clone_sub A hA.isHermitian (isUnit_iff_ne_zero.mpr hdet.ne') a b α,
    mul_star, mul_comm (12 * _) A.det.re]
  simpa only [sq, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, ← hd.2, ← hqim,
    mul_zero, zero_mul, sub_zero] using mul_le_mul_of_nonneg_left hgain hd.1.le

end ResearchMath.Det14

#print axioms ResearchMath.Det14.clone_gain
