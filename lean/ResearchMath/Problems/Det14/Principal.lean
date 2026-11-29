import ResearchMath.Problems.Det14.PrincipalPrep
import ResearchMath.Problems.Det14.C2

/-!
# DET14: fixed-diagonal principal bound (manuscript Proposition `prop:principal`)

For `m ≤ 13`, every `G ∈ 𝒢_m` has `det G ≤ b_m` (so `Δ_m = b_m` with
`exists_inClass_det_eq_bmax`), the maximum is attained only by block matrices, and
`12 Δ_13 < L`. Stated over an arbitrary finite index type of cardinality `m` so that the
induction can pass to principal submatrices `G_k̂` indexed by `{x // x ≠ k}`.
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

private lemma exists_max_det (m : ℕ) (W : Matrix (Fin m) (Fin m) ℂ) (hW : InClass W) :
    ∃ H : Matrix (Fin m) (Fin m) ℂ, InClass H ∧
      ∀ G : Matrix (Fin m) (Fin m) ℂ, InClass G → G.det.re ≤ H.det.re := by
  classical
  let s := (finite_inClass m).toFinset
  have mem (G : Matrix (Fin m) (Fin m) ℂ) : G ∈ s ↔ InClass G :=
    Set.Finite.mem_toFinset _
  obtain ⟨H, hH, hmax⟩ := s.exists_max_image (fun A => A.det.re) ⟨W, (mem W).mpr hW⟩
  exact ⟨H, (mem H).mp hH, fun G hG => hmax G ((mem G).mpr hG)⟩

private lemma principal_fin (m : ℕ) (hm : m ≤ 13) (G : Matrix (Fin m) (Fin m) ℂ)
    (hG : InClass G) : G.det.re ≤ (C1.bmax m : ℝ) ∧ ((C1.bmax m : ℝ) ≤ G.det.re → IsBlock G) := by
  induction m with
  | zero =>
    have hb : IsBlock G := by
      by_contra hnb
      obtain ⟨i, -⟩ := exists_selected_pair G hG hnb
      exact Fin.elim0 i
    exact ⟨det_le_bmax_of_isBlock 0 G hb, fun _ => hb⟩
  | succ n ih =>
    obtain ⟨W, hW, hw⟩ := exists_inClass_det_eq_bmax (n + 1) (by omega)
    have gap : 12 * (C1.bmax n : ℝ) < (C1.bmax (n + 1) : ℝ) := by
      exact_mod_cast C1.bmax_gt_twelve_mul (n + 1) (by omega) hm
    -- For any determinant maximizer, each single deletion satisfies the clone threshold.
    have block_of_max (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : InClass A)
        (hmax : ∀ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, InClass B → B.det.re ≤ A.det.re) : IsBlock A := by
      have lower : (C1.bmax (n + 1) : ℝ) ≤ A.det.re := by
        simpa only [hw, Complex.intCast_re] using hmax W hW
      by_contra hnb
      obtain ⟨_, B, hB, _, hgt⟩ := exists_strict_clone A hA hnb (by
        intro k
        let v : {x : Fin (n + 1) // x ≠ k} → Fin (n + 1) := Subtype.val
        let D := A.submatrix v v
        have hD : InClass D := hA.submatrix v Subtype.val_injective
        let e := finSuccAboveEquiv k
        have hminor : D.det.re ≤ (C1.bmax n : ℝ) := by
          simpa only [det_submatrix_equiv_self] using
            (ih (by omega) (D.submatrix e e) (hD.submatrix e e.injective)).1
        exact (mul_le_mul_of_nonneg_left hminor (by norm_num : (0 : ℝ) ≤ 12)).trans_lt
          (gap.trans_le lower))
      exact (not_lt_of_ge (hmax B hB)) hgt
    obtain ⟨H, hH, hmax⟩ := exists_max_det (n + 1) W hW
    have hbound := det_le_bmax_of_isBlock (n + 1) H (block_of_max H hH hmax)
    exact ⟨(hmax G hG).trans hbound, fun h =>
      block_of_max G hG (fun B hB => ((hmax B hB).trans hbound).trans h)⟩

theorem det_le_bmax {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : Fintype.card ι ≤ 13)
    (G : Matrix ι ι ℂ) (hG : InClass G) : G.det.re ≤ (C1.bmax (Fintype.card ι) : ℝ) := by
  let e := (Fintype.equivFin ι).symm
  simpa only [det_submatrix_equiv_self] using
    (principal_fin _ hm (G.submatrix e e) (hG.submatrix e e.injective)).1

theorem isBlock_of_bmax_le_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : Fintype.card ι ≤ 13) (G : Matrix ι ι ℂ) (hG : InClass G)
    (h : (C1.bmax (Fintype.card ι) : ℝ) ≤ G.det.re) : IsBlock G := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨r, hr, f, hf⟩ := (principal_fin _ hm (G.submatrix e e) (hG.submatrix e e.injective)).2
    (by simpa only [det_submatrix_equiv_self] using h)
  exact ⟨r, hr, f.trans e, hf⟩

/-- `12 Δ_13 < L` in the form used by `prop:reduction`. -/
theorem twelve_mul_det_lt_L {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : Fintype.card ι = 13) (G : Matrix ι ι ℂ) (hG : InClass G) :
    12 * G.det.re < (C2.L : ℝ) := by
  have h := det_le_bmax hm.le G hG
  rw [hm, C1.bmax_thirteen] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 12)).trans_lt (by norm_num [C2.L, C2.U])

end ResearchMath.Det14

#print axioms ResearchMath.Det14.det_le_bmax
#print axioms ResearchMath.Det14.isBlock_of_bmax_le_det
#print axioms ResearchMath.Det14.twelve_mul_det_lt_L
