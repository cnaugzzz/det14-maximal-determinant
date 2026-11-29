import ResearchMath.Problems.Det14.Class
import ResearchMath.Problems.Det14.C1Defs

/-!
# DET14: block matrices `B(r)` (manuscript Lemma `lem:block`)

`B(r) = 12 I + 3 diag(J_{r_1}, …, J_{r_s}) - J`, indexed by `Σ i : Fin r.length, Fin r[i]`:
diagonal 14, entry 2 inside a block, -1 between blocks.
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- Index type of `B(r)`: block `i`, position inside block `i`. -/
abbrev BIdx (r : List ℕ) := Σ i : Fin r.length, Fin (r.get i)

/-- `B(r)`. -/
def blockMatrix (r : List ℕ) : Matrix (BIdx r) (BIdx r) ℂ :=
  Matrix.of fun x y => if x = y then 14 else if x.1 = y.1 then 2 else -1

namespace BlockAux

/-- Block indicator `U`. -/
def bU (r : List ℕ) : Matrix (BIdx r) (Fin r.length) ℂ :=
  Matrix.of fun p a => if p.1 = a then 1 else 0

/-- `C = 3 I - J` on blocks. -/
def bC (r : List ℕ) : Matrix (Fin r.length) (Fin r.length) ℂ :=
  Matrix.of fun a b => (if a = b then 3 else 0) - 1

lemma blockMatrix_eq (r : List ℕ) :
    blockMatrix r = (12 : ℂ) • (1 : Matrix (BIdx r) (BIdx r) ℂ) + bU r * (bC r * (bU r)ᵀ) := by
  ext p q
  simp [blockMatrix, bU, bC, Matrix.mul_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; norm_num
  · by_cases h2 : p.1 = q.1 <;> norm_num [h, h2]

lemma card_BIdx (r : List ℕ) : Fintype.card (BIdx r) = r.sum := by
  simp [Fintype.card_sigma]

lemma small_eq (r : List ℕ) :
    1 + ((12 : ℂ)⁻¹ • (bC r * (bU r)ᵀ)) * bU r =
      diagonal (fun a => (12 + 3 * (r.get a : ℂ)) / 12) *
        (1 + replicateCol (Fin 1) (fun a => -1 / (12 + 3 * (r.get a : ℂ))) *
          replicateRow (Fin 1) (fun b => (r.get b : ℂ))) := by
  ext a b
  simp [bU, bC, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, diagonal_apply]
  have hd : (12 + 3 * (r[a.1] : ℂ)) ≠ 0 := by
    have : (0:ℝ) ≤ r[a.1] := Nat.cast_nonneg _
    intro h; have := congrArg Complex.re h; simp at this; linarith
  by_cases h : a = b
  · subst h; simp; field_simp; ring
  · simp [h]; field_simp

lemma det_formula (r : List ℕ) :
    (blockMatrix r).det = 12 ^ r.sum * (∏ a, (12 + 3 * (r.get a : ℂ)) / 12) *
      (1 + ∑ b, (r.get b : ℂ) * (-1 / (12 + 3 * (r.get b : ℂ)))) := by
  rw [blockMatrix_eq]
  have : (12 : ℂ) • (1 : Matrix (BIdx r) (BIdx r) ℂ) + bU r * (bC r * (bU r)ᵀ) =
      (12 : ℂ) • (1 + bU r * ((12 : ℂ)⁻¹ • (bC r * (bU r)ᵀ))) := by
    rw [smul_add, Matrix.mul_smul, smul_smul]; norm_num
  rw [this, det_smul, card_BIdx, det_one_add_mul_comm, small_eq, det_mul, det_diagonal]
  have h := det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
    (fun a : Fin r.length => -1 / (12 + 3 * (r.get a : ℂ))) (fun b => (r.get b : ℂ))
  erw [h]
  simp [dotProduct, mul_assoc]

lemma blockPS_cast (r : List ℕ) :
    ((C1.blockPS r).1 : ℂ) = (r.map fun x : ℕ => (12 + 3 * (x : ℂ))).prod ∧
    ((C1.blockPS r).2 : ℂ) =
      ((C1.blockPS r).1 : ℂ) * (r.map fun x : ℕ => (x : ℂ) / (12 + 3 * (x : ℂ))).sum := by
  induction r with
  | nil => simp [C1.blockPS]
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd : (12 + 3 * (x : ℂ)) ≠ 0 := by
      have : (0:ℝ) ≤ x := Nat.cast_nonneg _
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [C1.blockPS, List.map_cons, List.prod_cons, List.sum_cons]
    push_cast
    rw [h2, h1]
    constructor
    · ring
    · field_simp; ring

lemma sum_neg_aux (r : List ℕ) :
    (r.map fun x : ℕ => (x : ℂ) * (-1 / (12 + 3 * (x : ℂ)))).sum =
      -(r.map fun x : ℕ => (x : ℂ) / (12 + 3 * (x : ℂ))).sum := by
  induction r with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
lemma entry_eq (r : List ℕ) (p q : BIdx r) :
    blockMatrix r p q = (if p = q then 12 else 0) + ((if p.1 = q.1 then 3 else 0) - 1) := by
  simp only [blockMatrix, of_apply]
  by_cases h : p = q
  · subst h; norm_num
  · by_cases h2 : p.1 = q.1 <;> norm_num [h, h2]

lemma isHermitian_blockMatrix (r : List ℕ) : (blockMatrix r).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, entry_eq]
  by_cases h : p = q
  · subst h; simp
  · have h' : q ≠ p := fun e => h e.symm
    by_cases h2 : p.1 = q.1
    · have h2' : q.1 = p.1 := h2.symm
      simp [h, h', h2']
    · have h2' : ¬ q.1 = p.1 := fun e => h2 e.symm
      simp [h, h', h2, h2']

/-- Block sums `y_a`. -/
def ysum (r : List ℕ) (x : BIdx r → ℂ) (a : Fin r.length) : ℂ := ∑ j, x ⟨a, j⟩

lemma mulVec_eq (r : List ℕ) (x : BIdx r → ℂ) :
    blockMatrix r *ᵥ x = fun p => 12 * x p + 3 * ysum r x p.1 - ∑ a, ysum r x a := by
  funext p
  simp only [mulVec, dotProduct, entry_eq, add_mul, sub_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp [ysum, Finset.mul_sum]
  ring

lemma star_mul_self' (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

lemma quad_eq (r : List ℕ) (x : BIdx r → ℂ) :
    star x ⬝ᵥ (blockMatrix r *ᵥ x) =
      ((12 * ∑ p, ‖x p‖ ^ 2 + 3 * ∑ a, ‖ysum r x a‖ ^ 2 - ‖∑ a, ysum r x a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mulVec_eq]
  have hT : ∑ p : BIdx r, x p = ∑ a, ysum r x a := by simp [ysum, Fintype.sum_sigma]
  have h3 : ∑ p : BIdx r, star (x p) * ysum r x p.1 = ∑ a, star (ysum r x a) * ysum r x a := by
    rw [Fintype.sum_sigma]; simp [ysum, star_sum, Finset.sum_mul]
  have hc : star x ⬝ᵥ (fun p => 12 * x p + 3 * ysum r x p.1 - ∑ a, ysum r x a) =
      12 * ∑ p, star (x p) * x p + 3 * ∑ p : BIdx r, star (x p) * ysum r x p.1 -
        star (∑ p, x p) * ∑ a, ysum r x a := by
    simp only [dotProduct, Pi.star_apply]
    rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hc, h3, hT]
  simp only [star_mul_self']
  push_cast
  ring

lemma quad_pos (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) (hm : r.sum ≤ 14) (x : BIdx r → ℂ)
    (hx : x ≠ 0) :
    0 < 12 * ∑ p, ‖x p‖ ^ 2 + 3 * ∑ a, ‖ysum r x a‖ ^ 2 - ‖∑ a, ysum r x a‖ ^ 2 := by
  set y := ysum r x with hy_def
  have hX : 0 < ∑ p, ‖x p‖ ^ 2 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hp) 2)
      (Finset.single_le_sum (f := fun q => ‖x q‖ ^ 2) (fun q _ => sq_nonneg ‖x q‖)
        (Finset.mem_univ p))
  have hr1 : ∀ a : Fin r.length, (1 : ℝ) ≤ r.get a := fun a => by
    have := hr _ (List.get_mem r a); exact_mod_cast this
  have hrpos : ∀ a : Fin r.length, (0 : ℝ) < r.get a := fun a => by linarith [hr1 a]
  set t : Fin r.length → ℝ := fun a => ∑ j, ‖x ⟨a, j⟩‖ ^ 2 with ht_def
  have hXt : ∑ p, ‖x p‖ ^ 2 = ∑ a, t a := Fintype.sum_sigma _
  have hy : ∀ a, ‖y a‖ ^ 2 ≤ r.get a * t a := by
    intro a
    have h1 : ‖y a‖ ≤ ∑ j, ‖x ⟨a, j⟩‖ := norm_sum_le _ _
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin (r.get a) => ‖x ⟨a, j⟩‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    calc ‖y a‖ ^ 2 ≤ (∑ j, ‖x ⟨a, j⟩‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  set G := ∑ a, (r.get a : ℝ) / (12 + 3 * r.get a) with hG_def
  have hsumr : ∑ a : Fin r.length, ((r.get a : ℕ) : ℝ) = (r.sum : ℝ) := by
    rw [← Nat.cast_sum]; congr 1; simp
  have hG : G ≤ 14 / 15 := by
    calc G ≤ ∑ a : Fin r.length, (r.get a : ℝ) / 15 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [div_le_div_iff₀ (by linarith [hrpos a]) (by norm_num)]
          nlinarith [hr1 a]
      _ = (r.sum : ℝ) / 15 := by rw [← Finset.sum_div, hsumr]
      _ ≤ 14 / 15 := by
          have : (r.sum : ℝ) ≤ 14 := by exact_mod_cast hm
          linarith
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun a _ => div_nonneg (hrpos a).le (by linarith [hrpos a])
  have hT : ‖∑ a, y a‖ ^ 2 ≤ G * ∑ a, (12 + 3 * (r.get a : ℝ)) * ‖y a‖ ^ 2 / r.get a := by
    have h1 : ‖∑ a, y a‖ ≤ ∑ a, ‖y a‖ := norm_sum_le _ _
    have h2 : (∑ a, ‖y a‖) ^ 2 ≤ G * ∑ a, (12 + 3 * (r.get a : ℝ)) * ‖y a‖ ^ 2 / r.get a := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun a _ => div_nonneg (hrpos a).le (by linarith [hrpos a]))
        (fun a _ => div_nonneg (mul_nonneg (by linarith [hrpos a]) (sq_nonneg _)) (hrpos a).le)
        (fun a _ => ?_)
      have h12 : (12 + 3 * (r.get a : ℝ)) ≠ 0 := by linarith [hrpos a]
      have h0 : (r.get a : ℝ) ≠ 0 := (hrpos a).ne'
      apply le_of_eq
      field_simp
    calc ‖∑ a, y a‖ ^ 2 ≤ (∑ a, ‖y a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  have hterm : ∀ a, (12 + 3 * (r.get a : ℝ)) * ‖y a‖ ^ 2 / r.get a ≤ 12 * t a + 3 * ‖y a‖ ^ 2 := by
    intro a
    rw [div_le_iff₀ (hrpos a)]
    nlinarith [hy a, hrpos a]
  have hsum : ∑ a, (12 + 3 * (r.get a : ℝ)) * ‖y a‖ ^ 2 / r.get a ≤
      12 * ∑ a, t a + 3 * ∑ a, ‖y a‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => hterm a
  have hY0 : 0 ≤ ∑ a, ‖y a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [hXt] at hX ⊢
  have k1 := mul_le_mul_of_nonneg_left hsum hG0
  have k2 := mul_le_mul_of_nonneg_right hG (by positivity : (0 : ℝ) ≤ 12 * ∑ a, t a + 3 * ∑ a, ‖y a‖ ^ 2)
  nlinarith

end BlockAux

open BlockAux

/-- Manuscript (eq:detB): `det B(r) = d(r)`, with `d(r)` the integer evaluated in C1. -/
theorem det_blockMatrix (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) :
    (blockMatrix r).det = (C1.blockDet r : ℂ) := by
  rw [det_formula, C1.blockDet]
  obtain ⟨h1, h2⟩ := blockPS_cast r
  have hs : r.length ≤ r.sum := List.length_le_sum_of_one_le r (fun x hx => hr x hx)
  push_cast
  rw [h2, h1]
  simp only [List.get_eq_getElem]
  rw [Finset.prod_div_distrib]
  have e1 := Fin.prod_univ_fun_getElem r (fun x : ℕ => (12 + 3 * (x : ℂ)))
  have e2 := Fin.sum_univ_fun_getElem r (fun x : ℕ => (x : ℂ) * (-1 / (12 + 3 * (x : ℂ))))
  rw [e1, e2]
  have e3 : (12 : ℂ) ^ r.sum = 12 ^ (r.sum - r.length) * 12 ^ r.length := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [sum_neg_aux, e3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h12 : (12 : ℂ) ^ r.length ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring

/-- Manuscript `lem:block`: `B(r)` is positive definite for `|r| ≤ 14`. -/
theorem posDef_blockMatrix (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) (hm : r.sum ≤ 14) :
    (blockMatrix r).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_blockMatrix r) fun x hx => ?_
  rw [quad_eq]
  exact_mod_cast quad_pos r hr hm x hx

/-- Hence `B(r) ∈ 𝒢`. -/
theorem inClass_blockMatrix (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) (hm : r.sum ≤ 14) :
    InClass (blockMatrix r) := by
  refine ⟨posDef_blockMatrix r hr hm, fun i => by simp [blockMatrix], fun i j hij => ?_⟩
  simp only [blockMatrix, of_apply]
  rw [if_neg hij]
  split_ifs
  · exact inR_two
  · exact ⟨-1, 0, by simp, by decide, by decide⟩

end ResearchMath.Det14

#print axioms ResearchMath.Det14.det_blockMatrix
#print axioms ResearchMath.Det14.posDef_blockMatrix
#print axioms ResearchMath.Det14.inClass_blockMatrix
