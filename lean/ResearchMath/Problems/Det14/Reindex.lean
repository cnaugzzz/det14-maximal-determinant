import ResearchMath.Problems.Det14.Defs

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- The reindexing equivalence: the complement of `{i, j}` first, then `i`, `j`. -/
def reindexEquiv {ι : Type*} [DecidableEq ι] (i j : ι) (hij : i ≠ j) :
    {k // k ≠ i ∧ k ≠ j} ⊕ Fin 2 ≃ ι where
  toFun := Sum.elim Subtype.val ![i, j]
  invFun k := if h : k ≠ i ∧ k ≠ j then Sum.inl ⟨k, h⟩ else if k = i then Sum.inr 0 else Sum.inr 1
  left_inv := by
    intro x
    rcases x with k | f
    · simp [k.2.1, k.2.2]
    · fin_cases f
      · simp
      · simp [hij.symm]
  right_inv := by
    intro k
    by_cases h : k ≠ i ∧ k ≠ j
    · simp [h]
    · simp only [h, dite_false]
      by_cases hk : k = i
      · subst hk; simp
      · simp only [hk, ite_false, Sum.elim_inr]
        push Not at h
        simp [h hk]

/-- Moving two distinct indices `i, j` of a Hermitian matrix with equal diagonal entries `d`
to the end puts it in `twoExt` form, with the same determinant. -/
theorem exists_twoExt_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hG : G.IsHermitian) (i j : ι) (hij : i ≠ j) (d : ℂ) (hi : G i i = d) (hj : G j j = d) :
    ∃ e : {k // k ≠ i ∧ k ≠ j} ⊕ Fin 2 ≃ ι,
      e (Sum.inr 0) = i ∧ e (Sum.inr 1) = j ∧ (∀ k, e (Sum.inl k) = k.1) ∧
      G.submatrix e e = twoExt (n := {k : ι // k ≠ i ∧ k ≠ j}) (G.submatrix Subtype.val Subtype.val)
        (fun k => G k.1 i) (fun k => G k.1 j) d (G i j) ∧
      G.det = (twoExt (n := {k : ι // k ≠ i ∧ k ≠ j}) (G.submatrix Subtype.val Subtype.val)
        (fun k => G k.1 i) (fun k => G k.1 j) d (G i j)).det := by
  have hsub : G.submatrix (reindexEquiv i j hij) (reindexEquiv i j hij) =
      twoExt (n := {k : ι // k ≠ i ∧ k ≠ j}) (G.submatrix Subtype.val Subtype.val)
        (fun k => G k.1 i) (fun k => G k.1 j) d (G i j) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · simp [twoExt, reindexEquiv]
    · fin_cases y <;> simp [twoExt, reindexEquiv]
    · fin_cases x
      · simp [twoExt, reindexEquiv, hG.apply]
      · simp [twoExt, reindexEquiv, hG.apply]
    · fin_cases x <;> fin_cases y
      · simp [twoExt, reindexEquiv, hi]
      · simp [twoExt, reindexEquiv]
      · simp [twoExt, reindexEquiv, hG.apply]
      · simp [twoExt, reindexEquiv, hj]
  refine ⟨reindexEquiv i j hij, rfl, rfl, fun _ => rfl, hsub, ?_⟩
  rw [← hsub, det_submatrix_equiv_self]

end ResearchMath.Det14

#print axioms ResearchMath.Det14.exists_twoExt_reindex
