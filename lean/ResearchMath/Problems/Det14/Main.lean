import ResearchMath.Problems.Det14.Parity
import ResearchMath.Problems.Det14.Column
import ResearchMath.Problems.Det14.Normalize
import ResearchMath.Problems.Det14.Witness

/-!
# DET14 Main Theorem: `thm:exclusion` assembly, the upper bound, attainment and maximality
Manuscript: `manuscript/v2/det14.tex` at PR #34 head (`lem:parity`, `lem:normalize`, `lem:column`,
`lem:energy`, C4, `thm:exclusion`, `prop:witness`, Main Theorem).
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- `thm:exclusion` -/
theorem exclusion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j ^ 3 = 1)
    (r : List ℕ) (hr : r ∈ C2.highShapes)
    (e : BIdx r ≃ ι) (hG : (M * Mᴴ).submatrix e e = blockMatrix r) : False := by
  simp only [C2.highShapes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h <;> subst h
  · exact exclusion_parity M hM _ (by simp) e hG
  · exact exclusion_parity M hM _ (by simp) e hG
  · exact exclusion_column M hM _ (by simp) e hG
  · exact exclusion_parity M hM _ (by simp) e hG
  · exact exclusion_parity M hM _ (by simp) e hG
  · exact exclusion_column M hM _ (by simp) e hG
  · exact exclusion_column M hM _ (by simp) e hG
  · exact exclusion_parity M hM _ (by simp) e hG

theorem normSq_eq_one_of_pow_three {z : ℂ} (hz : z ^ 3 = 1) : Complex.normSq z = 1 := by
  have h3 : Complex.normSq z ^ 3 = 1 := by rw [← map_pow, hz, map_one]
  have h0 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg _
  exact (pow_eq_one_iff_of_nonneg h0 (by norm_num)).1 h3

theorem L_cast : ((C2.L : ℤ) : ℝ) = 223 * 2 ^ 24 * 3 ^ 13 := by
  rw [C2.L, C2.U]; push_cast; ring

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_gram_diag_mul {p : ι → ℂ} (hp : ∀ i, p i ^ 3 = 1) (M : Matrix ι ι ℂ) :
    ((diagonal p * M) * (diagonal p * M)ᴴ).det = Complex.ofReal (Complex.normSq M.det) := by
  have hN : Complex.normSq (diagonal p * M).det = Complex.normSq M.det := by
    rw [det_mul, det_diagonal, map_mul, map_prod]
    simp [normSq_eq_one_of_pow_three (hp _)]
  rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, hN]

theorem gram_L_lt {p : ι → ℂ} (hp : ∀ i, p i ^ 3 = 1) (M : Matrix ι ι ℂ)
    (h : 223 * 2 ^ 24 * 3 ^ 13 < Complex.normSq M.det) :
    (C2.L : ℝ) < ((diagonal p * M) * (diagonal p * M)ᴴ).det.re := by
  rw [det_gram_diag_mul hp M, Complex.ofReal_re, L_cast]
  exact h

theorem pow_three_diag_mul {p : ι → ℂ} (hp : ∀ i, p i ^ 3 = 1) {M : Matrix ι ι ℂ}
    (hM : ∀ i j, M i j ^ 3 = 1) (i j : ι) : (diagonal p * M) i j ^ 3 = 1 := by
  rw [diagonal_mul, mul_pow, hp, hM, one_mul]

theorem upper_gen (hm : Fintype.card ι = 14) (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j ^ 3 = 1) :
    Complex.normSq M.det ≤ 223 * 2 ^ 24 * 3 ^ 13 := by
  by_cases hdet : M.det = 0
  · rw [hdet, map_zero]; positivity
  obtain ⟨p, hp, hG⟩ := normalize hm M hM hdet
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨r, hr, e, he⟩ := aboveBlock hm _ hG (gram_L_lt hp M hlt)
  exact exclusion _ (pow_three_diag_mul hp hM) r hr e he

end Generic

/-- Main Theorem, upper bound. -/
theorem det14_upper (M : Matrix (Fin 14) (Fin 14) ℂ) (hM : ∀ i j, M i j ^ 3 = 1) :
    Complex.normSq M.det ≤ 223 * 2 ^ 24 * 3 ^ 13 :=
  upper_gen (Fintype.card_fin 14) M hM

/-- Main Theorem, attainment -/
theorem M14_entries (i j : Fin 14) : M14 i j ^ 3 = 1 := by
  have h3 : ω ^ 3 = 1 := by
    have h := omega_sq_add_omega_add_one
    linear_combination (ω - 1) * h
  simp only [M14, of_apply]
  rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]

theorem det14_attained : ∃ M : Matrix (Fin 14) (Fin 14) ℂ,
    (∀ i j, M i j ^ 3 = 1) ∧ Complex.normSq M.det = 223 * 2 ^ 24 * 3 ^ 13 :=
  ⟨M14, M14_entries, normSq_det_M14⟩

/-- Main Theorem: `223·2²⁴·3¹³` is the maximum of `|det M|²` over `μ₃^{14×14}`. -/
theorem det14_max : IsGreatest
    {x : ℝ | ∃ M : Matrix (Fin 14) (Fin 14) ℂ, (∀ i j, M i j ^ 3 = 1) ∧ Complex.normSq M.det = x}
    (223 * 2 ^ 24 * 3 ^ 13) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, h⟩ := det14_attained
    exact ⟨M, hM, h⟩
  · rintro x ⟨M, hM, rfl⟩
    exact det14_upper M hM

end ResearchMath.Det14

#print axioms ResearchMath.Det14.det14_upper
#print axioms ResearchMath.Det14.det14_attained
#print axioms ResearchMath.Det14.det14_max
