import ResearchMath.Problems.Det14.Select
import ResearchMath.Problems.Det14.CloneCap

/-!
# DET14: strict one-row cloning (manuscript Lemma `lem:clone`, threshold form)

For a non-block class member `G` with `12 det G_k̂ < det G` for every `k`, there are an
index `k` and a class member `G'` that agrees with `G` off row and column `k` and has
strictly larger determinant. The manuscript's hypothesis `det G > 12 Δ_{m-1}` implies the
threshold form because every `G_k̂` lies in `𝒢_{m-1}` (`InClass.submatrix`).
-/

namespace ResearchMath.Det14

theorem exists_strict_clone {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hG : InClass G) (hnb : ¬ IsBlock G)
    (hthr : ∀ k : ι,
      12 * (G.submatrix (Subtype.val : {x : ι // x ≠ k} → ι) Subtype.val).det.re < G.det.re) :
    ∃ (k : ι) (G' : Matrix ι ι ℂ), InClass G' ∧
      (∀ x y : ι, x ≠ k → y ≠ k → G' x y = G x y) ∧ G.det.re < G'.det.re := by
  obtain ⟨i, j, hij, hsel⟩ := exists_selected_pair G hG hnb
  exact exists_strict_clone_of_pair G hG hthr i j hij hsel

end ResearchMath.Det14

#print axioms ResearchMath.Det14.exists_strict_clone
