import ResearchMath.Problems.Det14.Capstone
import ResearchMath.Problems.Det14.C1Main

/-!
# DET14: prerequisites for `prop:principal` (fixed-diagonal principal bound)
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- The squared norm in Eisenstein coordinates. -/
private lemma coord_norm (a b : ℤ) :
    star ((a : ℂ) + b * ω) * ((a : ℂ) + b * ω) = ((a ^ 2 - a*b + b ^ 2 : ℤ) : ℂ) := by
  have hw : star ω = -1 - ω := by rw [star_omega]; linear_combination omega_sq_add_omega_add_one
  simp only [star_add, star_mul, star_intCast, hw]
  push_cast
  linear_combination -(b : ℂ) ^ 2 * omega_sq_add_omega_add_one

private lemma coord_bounded {a b : ℤ} (h : a ^ 2 - a*b + b ^ 2 ≤ 196) :
    a ∈ Set.Icc (-28 : ℤ) 28 ∧ b ∈ Set.Icc (-28 : ℤ) 28 := by
  have ha : a ^ 2 ≤ 28 ^ 2 := by nlinarith [sq_nonneg (a - 2*b)]
  have hb : b ^ 2 ≤ 28 ^ 2 := by nlinarith [sq_nonneg (b - 2*a)]
  have habs (x : ℤ) (hx : x^2 ≤ 28^2) : x ∈ Set.Icc (-28 : ℤ) 28 := by
    change -28 ≤ x ∧ x ≤ 28
    exact abs_le.mp (by simpa using (abs_le_of_sq_le_sq hx))
  exact ⟨habs a ha, habs b hb⟩

private lemma entry_sq_bound {m : ℕ} {G : Matrix (Fin m) (Fin m) ℂ} (hG : InClass G)
    (i j : Fin m) : star (G i j) * G i j ≤ (14 : ℂ) * 14 := by
  simpa [hG.diag] using hG.posDef.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)

/-- `𝒢_m` is finite (manuscript: positivity of 2×2 minors gives `|g_ij| < 14`, and `R` is
discrete). -/
theorem finite_inClass (m : ℕ) : {G : Matrix (Fin m) (Fin m) ℂ | InClass G}.Finite := by
  classical
  let S := Set.Icc (-28 : ℤ) 28
  have hS : S.Finite := Set.finite_Icc _ _
  let T := Set.image2 (fun a b : ℤ => (a : ℂ) + b * ω) S S
  have hT : T.Finite := hS.image2 _ hS
  refine (Set.Finite.pi' fun _ : Fin m => Set.Finite.pi' fun _ : Fin m => hT).subset ?_
  intro G hG i j
  change InClass G at hG
  by_cases hij : i = j
  · subst j
    exact ⟨14, by decide, 0, by decide, by simp [hG.diag]⟩
  obtain ⟨a, b, he, -, -⟩ := hG.offDiag i j hij
  have h := entry_sq_bound hG i j
  rw [he, coord_norm] at h
  have h' : a^2 - a*b + b^2 ≤ 196 := by exact_mod_cast h
  obtain ⟨ha, hb⟩ := coord_bounded h'
  exact ⟨a, ha, b, hb, he.symm⟩

private lemma blockPS_perm {r s : List ℕ} (h : r.Perm s) : C1.blockPS r = C1.blockPS s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [C1.blockPS, ih]
  | swap _ _ _ => apply Prod.ext <;> simp only [C1.blockPS] <;> ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `d(r)` does not depend on the order of the parts. -/
theorem blockDet_perm {r s : List ℕ} (h : r.Perm s) : C1.blockDet r = C1.blockDet s := by
  simp only [C1.blockDet, h.sum_eq, h.length_eq, blockPS_perm h]

/-- A block matrix of order `m` has determinant at most `b_m`. -/
theorem det_le_bmax_of_isBlock (m : ℕ) (G : Matrix (Fin m) (Fin m) ℂ) (hb : IsBlock G) :
    G.det.re ≤ (C1.bmax m : ℝ) := by
  obtain ⟨r, hr, e, he⟩ := hb
  have hs : r.sum = m := by simpa [BlockAux.card_BIdx] using Fintype.card_congr e
  let t := (r : Multiset ℕ).sort (· ≥ ·)
  have hp : t.Perm r := by rw [← Multiset.coe_eq_coe]; exact Multiset.sort_eq _ _
  have ht : t ∈ C1.parts m := (C1.mem_parts m t).mpr
    ⟨Multiset.pairwise_sort _ _, fun x hx => hr x (hp.mem_iff.mp hx), hp.sum_eq.trans hs⟩
  rw [← det_submatrix_equiv_self e G, he, det_blockMatrix r hr, ← blockDet_perm hp, Complex.intCast_re]
  exact_mod_cast C1.blockDet_le_bmax m t ht

/-- `b_m` is attained in `𝒢_m` for `m ≤ 14`. -/
theorem exists_inClass_det_eq_bmax (m : ℕ) (hm : m ≤ 14) :
    ∃ G : Matrix (Fin m) (Fin m) ℂ, InClass G ∧ G.det = (C1.bmax m : ℂ) := by
  obtain ⟨r, hr, hmax⟩ := C1.bmax_mem m
  obtain ⟨-, hpos, hsum⟩ := (C1.mem_parts m r).mp hr
  let e : Fin m ≃ BIdx r := Fintype.equivOfCardEq (by rw [Fintype.card_fin, BlockAux.card_BIdx, hsum])
  refine ⟨(blockMatrix r).submatrix e e,
    (inClass_blockMatrix r hpos (hsum ▸ hm)).submatrix e e.injective, ?_⟩
  rw [det_submatrix_equiv_self, det_blockMatrix r hpos, hmax]

end ResearchMath.Det14

#print axioms ResearchMath.Det14.finite_inClass
#print axioms ResearchMath.Det14.blockDet_perm
#print axioms ResearchMath.Det14.det_le_bmax_of_isBlock
#print axioms ResearchMath.Det14.exists_inClass_det_eq_bmax
