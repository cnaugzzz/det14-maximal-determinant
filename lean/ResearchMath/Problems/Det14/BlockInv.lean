import ResearchMath.Problems.Det14.Block

/-!
# DET14: inverse quadratic form of `B(r)` (manuscript eq. `invB`, candidate-proof eq. (2))

`x* B(r)⁻¹ x = ‖x‖²/12 - Σᵢ |Sᵢ|²/(4 dᵢ) + |Σᵢ Sᵢ/dᵢ|² / (1 - Σᵢ rᵢ/dᵢ)`, with
`dᵢ = 12 + 3 rᵢ` and `Sᵢ` the sum of `x` over block `i`; and the integer-numerator form used
by Computation C3: `x* B(r)⁻¹ x = (P h ‖x‖² - 3 h Σ cᵢ |Sᵢ|² + 12 |Σ cᵢ Sᵢ|²) / (12 P h)` for any
`P` divisible by every `dᵢ`, `cᵢ = P/dᵢ`, `h = P - Σ rᵢ cᵢ`.
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- Block sum `Sᵢ`. -/
def blockSumC (r : List ℕ) (x : BIdx r → ℂ) (i : Fin r.length) : ℂ :=
  ∑ k : Fin (r.get i), x ⟨i, k⟩

/-- `dᵢ = 12 + 3 rᵢ`. -/
def blockDC (r : List ℕ) (i : Fin r.length) : ℂ := 12 + 3 * (r.get i : ℂ)

private lemma blockDC_ne (r : List ℕ) (i : Fin r.length) : blockDC r i ≠ 0 := by
  have hn : ((12 + 3 * r.get i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 12 + 3 * r.get i ≠ 0)
  simpa [blockDC] using hn

private lemma blockDen_ne (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) (hm : r.sum ≤ 14) :
    (1 - ∑ i : Fin r.length, (r.get i : ℂ) / blockDC r i) ≠ 0 := by
  have hu := (isUnit_iff_isUnit_det (blockMatrix r)).mp (posDef_blockMatrix r hr hm).isUnit
  have hneg : (∑ i : Fin r.length, (r.get i : ℂ) * (-1 / (12 + 3 * (r.get i : ℂ)))) =
      - ∑ i, (r.get i : ℂ) / blockDC r i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [blockDC, div_eq_mul_inv]
  intro h
  apply hu.ne_zero
  rw [BlockAux.det_formula, hneg, ← sub_eq_add_neg, h, mul_zero]

private lemma sum_star_block_weight (r : List ℕ) (x : BIdx r → ℂ) (w : Fin r.length → ℂ) :
    (∑ p : BIdx r, star (x p) * w p.1) = ∑ i, star (blockSumC r x i) * w i := by
  rw [Fintype.sum_sigma]
  simp [blockSumC, star_sum, Finset.sum_mul]

theorem quadForm_inv_blockMatrix (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) (hm : r.sum ≤ 14)
    (x : BIdx r → ℂ) :
    star x ⬝ᵥ ((blockMatrix r)⁻¹ *ᵥ x) =
      (∑ y, star (x y) * x y) / 12
      - ∑ i, star (blockSumC r x i) * blockSumC r x i / (4 * blockDC r i)
      + star (∑ i, blockSumC r x i / blockDC r i) * (∑ i, blockSumC r x i / blockDC r i)
        / (1 - ∑ i, (r.get i : ℂ) / blockDC r i) := by
  classical
  let S := blockSumC r x
  let d := blockDC r
  let Z := ∑ i, S i / d i
  let G := ∑ i : Fin r.length, (r.get i : ℂ) / d i
  let T := Z / (1 - G)
  let w := fun i => (T - S i / 4) / d i
  let y := fun p : BIdx r => x p / 12 + w p.1
  have hG : 1 - G ≠ 0 := blockDen_ne r hr hm
  have hT : T * (1 - G) = Z := (div_mul_cancel₀ _ hG)
  have hblock (i : Fin r.length) : BlockAux.ysum r y i =
      S i / d i + (r.get i : ℂ) / d i * T := by
    change (∑ k : Fin (r.get i), (x ⟨i,k⟩ / 12 + w i)) = _
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change S i / 12 + (r.get i : ℂ) * ((T - S i / 4) / d i) = _
    field_simp [show d i ≠ 0 from blockDC_ne r i]
    dsimp only [d, blockDC]
    ring
  have htotal : ∑ i, BlockAux.ysum r y i = T := by
    simp only [hblock, Finset.sum_add_distrib, ← Finset.sum_mul]
    change Z + G * T = T
    linear_combination -hT
  have hBy : blockMatrix r *ᵥ y = x := by
    rw [BlockAux.mulVec_eq]
    funext p
    change 12 * y p + 3 * BlockAux.ysum r y p.1 - ∑ i, BlockAux.ysum r y i = x p
    rw [htotal, hblock]
    dsimp only [y, w]
    field_simp [show d p.1 ≠ 0 from blockDC_ne r p.1]
    dsimp only [d, blockDC]
    ring
  have hy : (blockMatrix r)⁻¹ *ᵥ x = y := by
    let _ := (posDef_blockMatrix r hr hm).isUnit.invertible
    exact inv_mulVec_eq_vec hBy.symm
  have hdot : star x ⬝ᵥ y = (∑ p, star (x p) * x p) / 12 + ∑ i, star (S i) * w i := by
    simp only [dotProduct, y, Pi.star_apply, mul_add, mul_div_assoc', Finset.sum_add_distrib,
      ← Finset.sum_div, sum_star_block_weight, S]
  have hstar : star Z = ∑ i, star (S i) / d i := by
    simp [Z, star_sum, star_div₀, d, blockDC]
  have hw : (∑ i, star (S i) * w i) =
      -(∑ i, star (S i) * S i / (4 * d i)) + star Z * T := by
    rw [hstar, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    ring
  rw [hy, hdot, hw]
  change _ = _ - _ + star Z * Z / (1 - G)
  dsimp only [T]
  ring

/-- Integer-numerator form (C3's `eq:exacttest` numerator), for any common multiple `P`. -/
theorem quadForm_inv_blockMatrix_num (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) (hm : r.sum ≤ 14)
    (P : ℕ) (hP : ∀ i : Fin r.length, (12 + 3 * r.get i) ∣ P) (hP0 : 0 < P)
    (x : BIdx r → ℂ) :
    let c : Fin r.length → ℂ := fun i => ((P / (12 + 3 * r.get i) : ℕ) : ℂ)
    let h : ℂ := (P : ℂ) - ∑ i, (r.get i : ℂ) * c i
    star x ⬝ᵥ ((blockMatrix r)⁻¹ *ᵥ x) =
      ((P : ℂ) * h * (∑ y, star (x y) * x y)
        - 3 * h * ∑ i, c i * (star (blockSumC r x i) * blockSumC r x i)
        + 12 * (star (∑ i, c i * blockSumC r x i) * (∑ i, c i * blockSumC r x i)))
        / (12 * (P : ℂ) * h) := by
  classical
  dsimp only
  let c := fun i : Fin r.length => ((P / (12 + 3 * r.get i) : ℕ) : ℂ)
  let S := blockSumC r x
  let d := blockDC r
  let G := ∑ i : Fin r.length, (r.get i : ℂ) / d i
  let Z := ∑ i, S i / d i
  let A := ∑ i, star (S i) * S i / (4 * d i)
  let N := ∑ p, star (x p) * x p
  have hc (i : Fin r.length) : c i * d i = (P : ℂ) := by
    dsimp [c, d, blockDC]
    exact_mod_cast Nat.div_mul_cancel (hP i)
  have hc' (i : Fin r.length) : c i = (P : ℂ) / d i :=
    (eq_div_iff (blockDC_ne r i)).mpr (hc i)
  have hG : (∑ i, (r.get i : ℂ) * c i) = P * G := by
    rw [show (P : ℂ) * G = ∑ i, (P : ℂ) * ((r.get i : ℂ) / d i) from Finset.mul_sum ..]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc']; ring
  have hZ : (∑ i, c i * S i) = P * Z := by
    rw [show (P : ℂ) * Z = ∑ i, (P : ℂ) * (S i / d i) from Finset.mul_sum ..]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc']; ring
  have hA : (∑ i, c i * (star (S i) * S i)) = (4 * P : ℂ) * A := by
    dsimp only [A]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc']
    field_simp [show d i ≠ 0 from blockDC_ne r i]
  have h0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  have h1 : 1 - G ≠ 0 := blockDen_ne r hr hm
  let H : ℂ := (P : ℂ) - ∑ i, (r.get i : ℂ) * c i
  have hH : H = P * (1 - G) := by dsimp only [H]; rw [hG]; ring
  rw [quadForm_inv_blockMatrix r hr hm x]
  change N / 12 - A + star Z * Z / (1 - G) =
    ((P : ℂ) * H * N - 3 * H * (∑ i, c i * (star (S i) * S i)) +
      12 * (star (∑ i, c i * S i) * (∑ i, c i * S i))) / (12 * P * H)
  rw [hA, hZ, hH, star_mul, star_natCast]
  field_simp [h0, h1]
  ring

end ResearchMath.Det14

#print axioms ResearchMath.Det14.quadForm_inv_blockMatrix
#print axioms ResearchMath.Det14.quadForm_inv_blockMatrix_num
