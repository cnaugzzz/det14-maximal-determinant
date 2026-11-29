import ResearchMath.Problems.Det14.AboveBlock
import ResearchMath.Problems.Det14.BlockInv
import ResearchMath.Problems.Det14.C3Bridge
import ResearchMath.Problems.Det14.C2

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- Exponents of `M₁₄` (manuscript eq. `M14`; Munemasa–Núñez Ponasso §4). -/
def e14 : Fin 14 → Fin 14 → ℕ := ![
  ![0,0,0,1,0,0,2,2,0,1,1,1,1,0],
  ![0,0,1,0,0,0,2,1,1,0,2,1,0,1],
  ![0,1,0,0,0,0,1,2,1,2,0,0,1,1],
  ![1,0,0,2,0,0,1,1,2,2,2,1,1,2],
  ![0,0,0,0,1,2,1,2,2,1,2,1,2,1],
  ![0,0,0,0,2,1,2,1,2,2,1,2,1,1],
  ![2,2,1,1,1,2,0,1,0,2,0,1,1,1],
  ![2,1,2,1,2,1,1,0,0,0,2,1,1,1],
  ![0,1,1,2,2,2,0,0,2,0,0,1,1,0],
  ![1,0,2,2,1,2,2,0,0,0,0,0,1,1],
  ![1,2,0,2,2,1,0,2,0,0,0,1,0,1],
  ![1,1,0,1,1,2,1,1,1,0,1,2,0,0],
  ![1,0,1,1,2,1,1,1,1,1,0,0,2,0],
  ![0,1,1,2,1,1,1,1,0,1,1,0,0,2]]

/-- `M₁₄ = (ω^{e_ij})`. -/
noncomputable def M14 : Matrix (Fin 14) (Fin 14) ℂ := of fun i j => ω ^ e14 i j

namespace WitnessAux

open C3Shape4333 C3Bridge

/-- Coordinates in the contiguous blocks of sizes 6, 5 and 3. -/
private def addr (i : Fin 14) : BIdx [6,5,3] :=
  if h : i.val < 6 then ⟨0, ⟨i.val, h⟩⟩
  else if h' : i.val < 11 then ⟨1, ⟨i.val - 6, by change i.val - 6 < 5; omega⟩⟩
  else ⟨2, ⟨i.val - 11, by change i.val - 11 < 3; omega⟩⟩

private def indexEquiv : Fin 14 ≃ BIdx [6,5,3] where
  toFun := addr
  invFun x := Fin.ofNat 14 (x.2.val + ![0,6,11] x.1)
  left_inv := by decide
  right_inv := by decide

/-- Integer coordinates of the power of ω. -/
private def powerEntry : ℕ → Entry
  | 0 => (1, 0)
  | n + 1 => emul (powerEntry n) (0, 1)

private theorem toC_powerEntry (n : ℕ) : toC (powerEntry n) = ω ^ n := by
  induction n with
  | zero => simp [powerEntry, toC]
  | succ n ih =>
    rw [powerEntry, toC_emul, ih, pow_succ]
    simp [toC]

private def productEntry (i k j : Fin 14) : Entry :=
  emul (powerEntry (e14 i j)) (econj (powerEntry (e14 k j)))

private def gramEntry (i k : Fin 14) : Entry := (List.ofFn (productEntry i k)).sum

private theorem gram_sound (i k : Fin 14) : (M14 * M14ᴴ) i k = toC (gramEntry i k) := by
  rw [Matrix.mul_apply, gramEntry, List.sum_ofFn]
  calc
    _ = ∑ j, toC (productEntry i k j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [M14, Matrix.of_apply, Matrix.conjTranspose_apply, productEntry,
        toC_emul, toC_econj, toC_powerEntry]
    _ = _ := by simp [toC, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_add_distrib]

/-- The reflected check is solely on integer pairs; no complex equality is decided. -/
private theorem gram_check : ∀ i k : Fin 14, gramEntry i k =
    (if i = k then (14, 0) else if (addr i).1 = (addr k).1 then (2, 0) else (-1, 0)) := by
  decide_cbv

private theorem gram_block : M14 * M14ᴴ = (blockMatrix [6,5,3]).submatrix indexEquiv indexEquiv := by
  ext i k
  rw [gram_sound, gram_check]
  simp only [submatrix_apply, blockMatrix, of_apply, EmbeddingLike.apply_eq_iff_eq]
  change toC (if i = k then (14, 0) else if (addr i).1 = (addr k).1 then (2, 0) else (-1, 0)) =
    (if i = k then 14 else if (addr i).1 = (addr k).1 then 2 else -1)
  split <;> simp_all [apply_ite, toC]

private theorem gram_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (r : List ℕ) (hr : ∀ x ∈ r, 0 < x) (f : ι ≃ BIdx r)
    (h : M * Mᴴ = (blockMatrix r).submatrix f f) :
    Complex.normSq M.det = (C1.blockDet r : ℝ) := by
  have hh := congrArg Matrix.det h
  rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj,
    det_submatrix_equiv_self, det_blockMatrix r hr] at hh
  simpa only [Complex.ofReal_re, Complex.intCast_re] using congrArg Complex.re hh

end WitnessAux

/-- `prop:witness`. -/
theorem normSq_det_M14 : Complex.normSq M14.det = 223 * 2 ^ 24 * 3 ^ 13 := by
  have h : (C1.blockDet [6,5,3] : ℝ) = 223 * 2 ^ 24 * 3 ^ 13 := by
    rw [C2.witness_det]; norm_num [C2.L, C2.U]
  exact (WitnessAux.gram_det M14 [6,5,3] (by decide) WitnessAux.indexEquiv WitnessAux.gram_block).trans h

end ResearchMath.Det14

#print axioms ResearchMath.Det14.normSq_det_M14
