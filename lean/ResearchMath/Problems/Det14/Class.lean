import ResearchMath.Problems.Det14.ClonePosDef

/-!
# DET14: Eisenstein ring layer and the relaxed class `𝒢_m` (manuscript Section 2)

`ω = exp(2πi/3)`, `R = 2 + 3ℤ[ω]`, and `𝒢` = Hermitian positive definite, diagonal 14,
off-diagonal entries in `R` (manuscript Definition `def:G`).
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- `ω = exp(2πi/3)`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Membership in `R = 2 + 3ℤ[ω] = {a + bω : a ≡ 2, b ≡ 0 (mod 3)}`. -/
def InR (z : ℂ) : Prop := ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * ω ∧ a % 3 = 2 ∧ b % 3 = 0

/-- The relaxed class `𝒢` on index type `m` (manuscript Definition `def:G`). -/
structure InClass {m : Type*} [Fintype m] [DecidableEq m] (G : Matrix m m ℂ) : Prop where
  posDef : G.PosDef
  diag : ∀ i, G i i = 14
  offDiag : ∀ i j, i ≠ j → InR (G i j)

private theorem omega_parts : ω.re = -(1 / 2) ∧ ω.im = Real.sqrt 3 / 2 := by
  have h : ω = Complex.exp (((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    unfold ω
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

theorem omega_sq_add_omega_add_one : ω ^ 2 + ω + 1 = 0 := by
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im, omega_parts.1, omega_parts.2] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem star_omega : star ω = ω ^ 2 := by
  have h : star ω = -1 - ω := by
    apply Complex.ext <;> simp [omega_parts.1]; ring
  rw [h]
  linear_combination -omega_sq_add_omega_add_one

theorem InR.star {z : ℂ} (hz : InR z) : InR (star z) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  refine ⟨a - b, -b, ?_, by omega, by omega⟩
  have hω : ω ^ 2 = -1 - ω := by linear_combination omega_sq_add_omega_add_one
  simp only [star_add, star_mul, star_intCast, star_omega, hω, Int.cast_sub, Int.cast_neg]
  ring

theorem inR_two : InR 2 := by
  exact ⟨2, 0, by norm_num, rfl, rfl⟩

/-- Manuscript Lemma `lem:small`: if `z ∈ R` and `|z| ≤ 2` then `z ∈ {-1, 2}`. -/
theorem InR.eq_neg_one_or_two {z : ℂ} (hz : InR z) (h2 : ‖z‖ ≤ 2) : z = -1 ∨ z = 2 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hz
  have him := abs_le.mp ((Complex.abs_im_le_norm _).trans h2)
  simp [Complex.mul_im, omega_parts.2] at him
  have hs : (4 / 3 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hb0 : b = 0 := by
    by_contra h
    obtain hneg | hpos : b ≤ -3 ∨ 3 ≤ b := by omega
    · have h' : (b : ℝ) ≤ -3 := by exact_mod_cast hneg
      nlinarith [mul_nonneg (by linarith : 0 ≤ -(b : ℝ) - 3) (Real.sqrt_nonneg 3)]
    · have h' : 3 ≤ (b : ℝ) := by exact_mod_cast hpos
      nlinarith [mul_nonneg (by linarith : 0 ≤ (b : ℝ) - 3) (Real.sqrt_nonneg 3)]
  subst b
  simp only [Int.cast_zero, zero_mul, add_zero] at h2 ⊢
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans h2)
  simp only [Complex.intCast_re] at hre
  have hal : (-2 : ℤ) ≤ a := by exact_mod_cast hre.1
  have hau : a ≤ 2 := by exact_mod_cast hre.2
  rcases (show a = -1 ∨ a = 2 by omega) with rfl | rfl <;> norm_num

/-- Every principal submatrix (along an injective reindexing) stays in the class. -/
theorem InClass.submatrix {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] {G : Matrix m m ℂ} (hG : InClass G) (f : k → m)
    (hf : Function.Injective f) : InClass (G.submatrix f f) := by
  exact ⟨hG.posDef.submatrix hf, fun i => hG.diag (f i),
    fun i j hij => hG.offDiag (f i) (f j) (hf.ne hij)⟩

/-- The clone `G'` of a class member (manuscript Lemma `lem:clone`, "hence `G' ∈ 𝒢_m`"). -/
theorem InClass.clone {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (a b : n → ℂ) (α : ℂ) (hG : InClass (twoExt A a b 14 α))
    (hq : (form A b b).re < 8) : InClass (twoExt A b b 14 2) := by
  have hA : InClass A := hG.submatrix (Sum.inl : n → n ⊕ Fin 2) Sum.inl_injective
  have hb (i : n) : InR (b i) := hG.offDiag (.inl i) (.inr 1) (by simp)
  refine ⟨posDef_twoExt_clone A hA.posDef b hq, ?_, ?_⟩
  · rintro (i | j)
    · exact hA.diag i
    · fin_cases j <;> rfl
  · rintro (i | i) (j | j) hij
    · exact hA.offDiag i j (fun h => hij (congrArg Sum.inl h))
    · fin_cases j <;> exact hb i
    · fin_cases i <;> exact (hb j).star
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact inR_two

end ResearchMath.Det14

#print axioms ResearchMath.Det14.omega_sq_add_omega_add_one
#print axioms ResearchMath.Det14.star_omega
#print axioms ResearchMath.Det14.InR.star
#print axioms ResearchMath.Det14.inR_two
#print axioms ResearchMath.Det14.InR.eq_neg_one_or_two
#print axioms ResearchMath.Det14.InClass.submatrix
#print axioms ResearchMath.Det14.InClass.clone
