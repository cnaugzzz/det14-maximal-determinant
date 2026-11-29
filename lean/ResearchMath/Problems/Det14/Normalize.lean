import ResearchMath.Problems.Det14.AboveBlock
import ResearchMath.Problems.Det14.BlockInv
import ResearchMath.Problems.Det14.C3Bridge
import ResearchMath.Problems.Det14.C2

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

private theorem normalize_primitive : IsPrimitiveRoot ω 3 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 3 (by decide)

private noncomputable def phaseChar (x : ZMod 3) : ℂ := ω ^ x.val

private theorem phaseChar_surj {z : ℂ} (h : z ^ 3 = 1) : ∃ x, phaseChar x = z := by
  obtain ⟨k, hk, hkz⟩ := normalize_primitive.eq_pow_of_pow_eq_one h
  exact ⟨(⟨k, hk⟩ : Fin 3), hkz⟩

private theorem phaseChar_add (x y : ZMod 3) :
    phaseChar (x + y) = phaseChar x * phaseChar y := by
  have h (n : ℕ) : ω ^ (n % 3) = ω ^ n := by
    rw [normalize_primitive.eq_orderOf, pow_mod_orderOf]
  simp only [phaseChar, ZMod.val_add, h, pow_add]

private theorem phaseChar_cube (x : ZMod 3) : phaseChar x ^ 3 = 1 := by
  rw [phaseChar, ← pow_mul, Nat.mul_comm, pow_mul, normalize_primitive.pow_eq_one, one_pow]

private theorem phaseChar_neg (x : ZMod 3) : phaseChar (-x) = star (phaseChar x) := by
  have h : ∀ y : ZMod 3, -y = y + y := by decide_cbv
  rw [h, phaseChar_add, phaseChar, star_pow, star_omega, ← pow_mul, Nat.mul_comm, pow_mul, pow_two]

-- Integral coordinates of the three roots with respect to the basis (1, ω).
private def coordA (x : ZMod 3) : ℤ := ![1, 0, -1] x
private def coordB (x : ZMod 3) : ℤ := ![0, 1, -1] x

private theorem phaseChar_coords (x : ZMod 3) :
    phaseChar x = (coordA x : ℂ) + (coordB x : ℂ) * ω := by
  fin_cases x
  · change ω ^ 0 = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω
    simp
  · change ω ^ 1 = ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * ω
    simp
  · change ω ^ 2 = ((-1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * ω
    push_cast
    linear_combination omega_sq_add_omega_add_one

private theorem phaseChar_sum_inR {ι : Type*} [Fintype ι] (hm : Fintype.card ι = 14)
    (f : ι → ZMod 3) (hf : ∑ i, f i = 0) : InR (∑ i, phaseChar (f i)) := by
  have ha : ∀ x : ZMod 3, (coordA x : ZMod 3) = 1 - x := by decide_cbv
  have hb : ∀ x : ZMod 3, (coordB x : ZMod 3) = x := by decide_cbv
  refine ⟨∑ i, coordA (f i), ∑ i, coordB (f i), ?_, ?_, ?_⟩
  · simp only [phaseChar_coords, Finset.sum_add_distrib, Int.cast_sum, Finset.sum_mul]
  · apply (ZMod.intCast_eq_intCast_iff' _ 2 3).mp
    simp only [Int.cast_sum, ha, Finset.sum_sub_distrib, hf, sub_zero]
    simp [hm]
    decide_cbv
  · apply (ZMod.intCast_eq_intCast_iff' _ 0 3).mp
    simpa only [Int.cast_sum, hb, Int.cast_zero] using hf

/-- `lem:normalize`. -/
theorem normalize {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : Fintype.card ι = 14)
    (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j ^ 3 = 1) (hdet : M.det ≠ 0) :
    ∃ p : ι → ℂ, (∀ i, p i ^ 3 = 1) ∧
      InClass ((diagonal p * M) * (diagonal p * M)ᴴ) := by
  choose e he using fun i j => phaseChar_surj (hM i j)
  let s (i : ι) : ZMod 3 := ∑ j, e i j
  let p (i : ι) : ℂ := phaseChar (s i)
  let d (i j : ι) : ZMod 3 := s i + e i j
  have hbal (i : ι) : ∑ j, d i j = 0 := by
    have h : ∀ x : ZMod 3, 14 • x + x = 0 := by decide_cbv
    simpa only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm] using h (s i)
  have hN (i j : ι) : (diagonal p * M) i j = phaseChar (d i j) := by
    change (diagonal p * M) i j = phaseChar (s i + e i j)
    rw [Matrix.diagonal_mul, ← he, phaseChar_add]
  have hG (i j : ι) : ((diagonal p * M) * (diagonal p * M)ᴴ) i j =
      ∑ k, phaseChar (d i k - d j k) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, hN, sub_eq_add_neg, phaseChar_add, phaseChar_neg]
  have hp (i : ι) : p i ^ 3 = 1 := phaseChar_cube (s i)
  refine ⟨p, hp, ⟨?_, ?_, ?_⟩⟩
  · have hn : (diagonal p * M).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      apply mul_ne_zero _ hdet
      apply Finset.prod_ne_zero_iff.mpr
      intro i _ hi
      simpa [hi] using hp i
    apply (Matrix.posSemidef_self_mul_conjTranspose _).posDef_iff_det_ne_zero.mpr
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero hn ((map_ne_zero (starRingEnd ℂ)).mpr hn)
  · intro i
    rw [hG]
    simp [phaseChar, hm]
  · intro i j _
    rw [hG]
    apply phaseChar_sum_inR hm
    rw [Finset.sum_sub_distrib, hbal, hbal, sub_zero]

end ResearchMath.Det14

#print axioms ResearchMath.Det14.normalize
