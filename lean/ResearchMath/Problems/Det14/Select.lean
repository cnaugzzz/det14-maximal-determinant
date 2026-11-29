import ResearchMath.Problems.Det14.ClonePos
import ResearchMath.Problems.Det14.Reindex
import ResearchMath.Problems.Det14.DiagReduce
import ResearchMath.Problems.Det14.Block

/-!
# DET14: block predicate, pair selection and the strict-cloning capstone (`lem:clone`)

`IsBlock G`: `G` is permutation-similar to some `B(r)` (manuscript "block matrix").
The capstone is stated with the threshold hypothesis `12 det G_k̂ < det G` for every `k`;
the manuscript's `det G > 12 Δ_{m-1}` implies it because `G_k̂ ∈ 𝒢_{m-1}`.
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

/-- `G` is a block matrix: `G` reindexed by some bijection is `B(r)` for a partition `r`. -/
def IsBlock {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) : Prop :=
  ∃ (r : List ℕ) (_ : ∀ x ∈ r, 0 < x) (e : BIdx r ≃ ι), G.submatrix e e = blockMatrix r

/-- Enumerate the classes of a finite setoid, then enumerate the points of each class. -/
private lemma enumerateClasses {ι : Type*} [Fintype ι] (s : Setoid ι) :
    ∃ (r : List ℕ) (_ : ∀ x ∈ r, 0 < x) (e : BIdx r ≃ ι),
      ∀ p q, s.r (e p) (e q) ↔ p.1 = q.1 := by
  classical
  let Q := Quotient s
  let π : ι → Q := Quotient.mk s
  let _ : Fintype Q := Fintype.ofFinite _
  let c := (Fintype.equivFin Q).symm
  let fiber (a : Q) := {x : ι // π x = a}
  let size (i : Fin (Fintype.card Q)) := Fintype.card (fiber (c i))
  let r := List.ofFn size
  let b : Fin r.length ≃ Q := (finCongr (List.length_ofFn (f := size))).trans c
  have hs (i : Fin r.length) : r.get i = Fintype.card (fiber (b i)) :=
    List.get_ofFn size i
  let f (i : Fin r.length) : Fin (r.get i) ≃ fiber (b i) :=
    (finCongr (hs i)).trans (Fintype.equivFin _).symm
  let e : BIdx r ≃ ι := (Equiv.sigmaCongr (β₂ := fiber) b f).trans (Equiv.sigmaFiberEquiv π)
  have he (p : BIdx r) : π (e p) = b p.1 := (f p.1 p.2).property
  refine ⟨r, ?_, e, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨(c i).out, Quotient.out_eq _⟩⟩
  · intro p q
    calc s.r (e p) (e q) ↔ π (e p) = π (e q) := ⟨Quotient.sound, Quotient.exact⟩
         _ ↔ p.1 = q.1 := by rw [he, he, b.injective.eq_iff]

/-- Manuscript `lem:clone`, "Choice of a pair": a non-block class member has an entry of
modulus `> 2`, or an entry `2` whose two rows differ at a third index. -/
theorem exists_selected_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hG : InClass G) (hnb : ¬ IsBlock G) :
    ∃ i j : ι, i ≠ j ∧
      (2 < ‖G i j‖ ∨ (G i j = 2 ∧ ∃ w : ι, w ≠ i ∧ w ≠ j ∧ G w i ≠ G w j)) := by
  classical
  by_contra hn
  apply hnb
  have small {i j : ι} (hij : i ≠ j) : G i j = -1 ∨ G i j = 2 :=
    (hG.offDiag i j hij).eq_neg_one_or_two (le_of_not_gt fun h => hn ⟨i, j, hij, Or.inl h⟩)
  have agree {i j w : ι} (hij : i ≠ j) (ht : G i j = 2) (hi : w ≠ i) (hj : w ≠ j) :
      G w i = G w j := by
    by_contra h
    exact hn ⟨i, j, hij, Or.inr ⟨ht, w, hi, hj, h⟩⟩
  have flipTwo {i j : ι} (h : G i j = 2) : G j i = 2 := by
    rw [← hG.posDef.isHermitian.apply j i, h]
    norm_num
  let s : Setoid ι := {
    r := fun i j => i = j ∨ G i j = 2
    iseqv := {
      refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr (flipTwo h'))
      trans := by
        intro i j k hij hjk
        rcases hij with rfl | hij
        · exact hjk
        rcases hjk with rfl | hjk
        · exact Or.inr hij
        by_cases hik : i = k
        · exact Or.inl hik
        by_cases h₁ : i = j
        · exact Or.inr (h₁ ▸ hjk)
        by_cases h₂ : k = j
        · exact Or.inr (h₂.symm ▸ hij)
        exact Or.inr (flipTwo ((agree h₁ hij (Ne.symm hik) h₂).trans (flipTwo hjk))) } }
  obtain ⟨r, hr, e, he⟩ := enumerateClasses s
  refine ⟨r, hr, e, ?_⟩
  ext p q
  simp only [submatrix_apply, blockMatrix, of_apply]
  by_cases hpq : p = q
  · subst q
    simpa using hG.diag (e p)
  rw [ite_eq_right hpq]
  have hne := e.injective.ne hpq
  by_cases hb : p.1 = q.1
  · rw [ite_eq_left hb]
    exact ((he p q).mpr hb : e p = e q ∨ G (e p) (e q) = 2).resolve_left hne
  · rw [ite_eq_right hb]
    exact (small hne).resolve_right fun h => hb ((he p q).mp (Or.inr h))

end ResearchMath.Det14

#print axioms ResearchMath.Det14.exists_selected_pair
