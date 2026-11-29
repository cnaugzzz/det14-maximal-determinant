import ResearchMath.Problems.Det14.Principal
import ResearchMath.Problems.Det14.Capstone
import ResearchMath.Problems.Det14.C3Matrix

/-!
# DET14: reduction to one-row extensions (manuscript Proposition `prop:reduction`)

If some non-block `G ∈ 𝒢_14` has `det G > L`, then for one of the ten shapes `r` of Table
`tab:ext` there is `v ∈ R^13` with `G̃ = [[B(r), v], [v*, 14]] ∈ 𝒢_14` non-block and
`det G̃ > L`. Shape normal form (permuting the parts of `B(r)`, deleting one index) is part
of this packet.
-/

namespace ResearchMath.Det14

open Matrix
open ResearchMath.Det14.C3Matrix
open scoped ComplexOrder

private lemma card_get_fiber (r : List ℕ) (a : ℕ) :
    Fintype.card {i : Fin r.length // r.get i = a} = r.count a := by
  rw [Fintype.card_subtype]
  simpa only [List.ofFn_get] using (List.count_ofFn r.get a).symm

private lemma block_relabel {r s : List ℕ} (e : BIdx s ≃ BIdx r)
    (he : ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1) :
    (blockMatrix r).submatrix e e = blockMatrix s := by
  ext p q
  simp only [submatrix_apply, blockMatrix, of_apply, e.injective.eq_iff, he]

/-- Permuting the parts gives a permutation-similar block matrix. -/
theorem exists_blockMatrix_perm {r s : List ℕ} (h : r.Perm s) :
    ∃ e : BIdx s ≃ BIdx r, (blockMatrix r).submatrix e e = blockMatrix s := by
  classical
  let f (a : ℕ) : {i : Fin s.length // s.get i = a} ≃ {i : Fin r.length // r.get i = a} :=
    Fintype.equivOfCardEq (by rw [card_get_fiber, card_get_fiber, h.count_eq a])
  let b := Equiv.ofFiberEquiv f
  let e : BIdx s ≃ BIdx r := Equiv.sigmaCongr b (fun i => finCongr (Equiv.ofFiberEquiv_map f i).symm)
  exact ⟨e, block_relabel e (fun p q => b.injective.eq_iff)⟩

private lemma drop_zeros (r : List ℕ) :
    ∃ e : BIdx (r.filter (· != 0)) ≃ BIdx r,
      (blockMatrix r).submatrix e e = blockMatrix (r.filter (· != 0)) := by
  classical
  let s := r.filter (· != 0)
  obtain ⟨b, hb⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (p := (· != 0)) (l := r))
  let f : BIdx s ↪ BIdx r := b.toEmbedding.sigmaMap fun i => (finCongr (hb i)).toEmbedding
  have hs (t : List ℕ) : (t.filter (· != 0)).sum = t.sum := by
    induction t with
    | nil => rfl
    | cons a t ih => by_cases h : a = 0 <;> simp [h, ih]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f.injective, by simpa only [BlockAux.card_BIdx] using hs r⟩)
  exact ⟨e, block_relabel e (fun p q => b.injective.eq_iff)⟩

private lemma set_mem_decrease (r : List ℕ) (i : Fin r.length) :
    r.set i (r.get i - 1) ∈ C2.decreaseOne r := by
  induction r with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rcases i with ⟨_ | n, hn⟩
    · simp [C2.decreaseOne]
    · have hn' : n < t.length := by simpa using hn
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ih ⟨n, hn'⟩, rfl⟩)

private def sigmaExcept {α : Type*} {β : α → Type*} (k : Sigma β) :
    (Σ i, {v : β i // (⟨i,v⟩ : Sigma β) ≠ k}) ≃ {x : Sigma β // x ≠ k} where
  toFun x := ⟨⟨x.1,x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma raw_delete (r : List ℕ) (k : BIdx r) :
    ∃ s ∈ C2.decreaseOne r, ∃ e : BIdx s ≃ {x : BIdx r // x ≠ k},
      ∀ p q, blockMatrix r (e p).1 (e q).1 = blockMatrix s p q := by
  classical
  let s := r.set k.1 (r.get k.1 - 1)
  let b : Fin s.length ≃ Fin r.length := finCongr (List.length_set ..)
  let F (i : Fin r.length) := {v : Fin (r.get i) // (⟨i,v⟩ : BIdx r) ≠ k}
  have fiber_card (j : Fin r.length) (w : Fin (r.get j)) (u : Fin r.length) :
      Fintype.card {v : Fin (r.get u) // (⟨u,v⟩ : BIdx r) ≠ ⟨j,w⟩} =
        if u = j then r.get j - 1 else r.get u := by
    by_cases h : u = j
    · subst u
      simp [Fintype.card_subtype_compl]
    · have he (v : Fin (r.get u)) : (⟨u,v⟩ : BIdx r) ≠ ⟨j,w⟩ :=
        fun hh => h (congrArg Sigma.fst hh)
      simp [h, he]
  have hc (i : Fin s.length) : s.get i = Fintype.card (F (b i)) := by
    change (r.set k.1 (r.get k.1 - 1))[i.val] = Fintype.card {v : Fin (r.get (b i)) //
      (⟨b i,v⟩ : BIdx r) ≠ ⟨k.1,k.2⟩}
    rw [fiber_card, List.getElem_set]
    by_cases h : b i = k.1
    · have hh : k.1.val = i.val := (congrArg Fin.val h).symm
      simp [h, hh]
    · have hh : k.1.val ≠ i.val := fun z => h (Fin.ext z.symm)
      rw [ite_eq_right hh, ite_eq_right h]
      rfl
  let f (i : Fin s.length) : Fin (s.get i) ≃ F (b i) :=
    (finCongr (hc i)).trans (Fintype.equivFin _).symm
  let e : BIdx s ≃ {x : BIdx r // x ≠ k} := (Equiv.sigmaCongr (β₂ := F) b f).trans (sigmaExcept k)
  refine ⟨s, set_mem_decrease r k.1, e, fun p q => ?_⟩
  have h₁ : (e p).val = (e q).val ↔ p = q := Subtype.val_injective.eq_iff.trans e.injective.eq_iff
  have h₂ : (e p).val.1 = (e q).val.1 ↔ p.1 = q.1 := b.injective.eq_iff
  simp only [blockMatrix, of_apply, h₁, h₂]

private abbrev normalizeDel (s : List ℕ) :=
  (s.filter (· != 0)).mergeSort (fun a b => decide (b ≤ a))

private lemma normal_delete {ι : Type*} (G : Matrix ι ι ℂ) {r : List ℕ}
    (e : BIdx r ≃ ι) (he : G.submatrix e e = blockMatrix r) (k : ι) :
    ∃ s ∈ C2.decreaseOne r, ∃ d : BIdx (normalizeDel s) ≃ {x : ι // x ≠ k},
      ∀ p q, G (d p).1 (d q).1 = blockMatrix (normalizeDel s) p q := by
  classical
  obtain ⟨s, hs, a, ha⟩ := raw_delete r (e.symm k)
  obtain ⟨b, hb⟩ := drop_zeros s
  obtain ⟨c, hc⟩ := exists_blockMatrix_perm
    (List.mergeSort_perm (s.filter (· != 0)) (fun a b => decide (b ≤ a))).symm
  let f : {x : BIdx r // x ≠ e.symm k} ≃ {x : ι // x ≠ k} :=
    e.subtypeEquiv fun x => not_congr e.eq_symm_apply
  refine ⟨s, hs, ((c.trans b).trans a).trans f, fun p q => ?_⟩
  exact (congrFun (congrFun he (a (b (c p))).1) (a (b (c q))).1).trans <|
    (ha _ _).trans <| (congrFun (congrFun hb (c p)) (c q)).trans (congrFun (congrFun hc p) q)

/-- Deleting one index of a block matrix leaves a block matrix (the part containing it
decreases by one; a zero part is discarded). -/
theorem isBlock_submatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hb : IsBlock G) (k : ι) :
    IsBlock (G.submatrix (Subtype.val : {x : ι // x ≠ k} → ι) Subtype.val) := by
  obtain ⟨r, _, e, he⟩ := hb
  obtain ⟨s, _, d, hd⟩ := normal_delete G e he k
  refine ⟨normalizeDel s, ?_, d, Matrix.ext hd⟩
  intro x hx
  have h := (List.mergeSort_perm (s.filter (· != 0)) _).mem_iff.mp hx
  exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp h).2)

private def lastPoint {ι : Type*} [DecidableEq ι] (k : ι) : {x : ι // x ≠ k} ⊕ Unit ≃ ι where
  toFun := Sum.elim Subtype.val (fun _ => k)
  invFun x := if h : x = k then .inr () else .inl ⟨x, h⟩
  left_inv := by
    rintro (x | ⟨⟩)
    · simp [x.property]
    · simp
  right_inv x := by by_cases h : x = k <;> simp [h]

private lemma finite_class_any {ι : Type*} [Fintype ι] [DecidableEq ι] :
    {A : Matrix ι ι ℂ | InClass A}.Finite := by
  classical
  let e := Fintype.equivFin ι
  apply ((finite_inClass _).image (fun A => A.submatrix e e)).subset
  intro A hA
  exact ⟨A.submatrix e.symm e.symm, InClass.submatrix hA e.symm e.symm.injective,
    Matrix.ext fun i j => by simp⟩

theorem reduction {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : Fintype.card ι = 14)
    (G : Matrix ι ι ℂ) (hG : InClass G) (hnb : ¬ IsBlock G)
    (hdet : (C2.L : ℝ) < G.det.re) :
    ∃ r ∈ C2.extensionShapes, ∃ v : BIdx r → ℂ, (∀ y, InR (v y)) ∧
      InClass (extMatrix r v) ∧ ¬ IsBlock (extMatrix r v) ∧
      (C2.L : ℝ) < (extMatrix r v).det.re := by
  classical
  -- Take a largest non-block determinant. The chosen matrix is still above L.
  let S : Set (Matrix ι ι ℂ) := {A | InClass A ∧ ¬ IsBlock A}
  have hS : S.Finite := finite_class_any.subset fun _ h => h.1
  obtain ⟨A, hA, hmax⟩ := S.exists_max_image (fun M => M.det.re) hS ⟨G, hG, hnb⟩
  obtain ⟨hAc, hAn⟩ := hA
  have hAL : (C2.L : ℝ) < A.det.re := hdet.trans_le (hmax G ⟨hG, hnb⟩)
  obtain ⟨k, B, hBc, hagree, hAB⟩ := exists_strict_clone A hAc hAn fun k =>
    (twelve_mul_det_lt_L (by simp [Fintype.card_subtype_compl, hm]) _
      (hAc.submatrix (Subtype.val : {x : ι // x ≠ k} → ι) Subtype.val_injective)).trans hAL
  have hBb : IsBlock B := by
    by_contra hn
    exact hAB.not_ge (hmax B ⟨hBc, hn⟩)
  -- Sort the clone's shape before applying the high-shape table.
  obtain ⟨u, hu, a, ha⟩ := hBb
  let t := (u : Multiset ℕ).sort (· ≥ ·)
  have hp : t.Perm u := by rw [← Multiset.coe_eq_coe]; exact Multiset.sort_eq _ _
  obtain ⟨b, hb⟩ := exists_blockMatrix_perm hp.symm
  let c := b.trans a
  have hc : B.submatrix c c = blockMatrix t := Matrix.ext fun p q =>
    (congrFun (congrFun ha (b p)) (b q)).trans (congrFun (congrFun hb p) q)
  have htpos : ∀ x ∈ t, 0 < x := fun x hx => hu x (hp.mem_iff.mp hx)
  have hsum : t.sum = 14 := by simpa only [BlockAux.card_BIdx, hm] using Fintype.card_congr c
  have hBL := hAL.trans hAB
  rw [← det_submatrix_equiv_self c B, hc, det_blockMatrix t htpos, Complex.intCast_re] at hBL
  have ht : t ∈ C2.highShapes := (C2.mem_high_shapes _).2
    ⟨Multiset.pairwise_sort _ _, htpos, hsum, by exact_mod_cast hBL⟩
  -- The common minor is exactly the normalized deletion of that shape.
  obtain ⟨s, hs, d, hd⟩ := normal_delete B c hc k
  let r := normalizeDel s
  have hr : r ∈ C2.extensionShapes := by
    apply List.mem_toFinset.mp
    rw [← C2.deletion_shapes, List.mem_toFinset, C2.deletions, List.mem_flatMap]
    exact ⟨t, ht, List.mem_map.mpr ⟨s, hs, rfl⟩⟩
  let v (p : BIdx r) := A (d p).val k
  let f : BIdx r ⊕ Unit ≃ ι := (d.sumCongr (Equiv.refl Unit)).trans (lastPoint k)
  have hf : A.submatrix f f = extMatrix r v := by
    ext x y
    rcases x with p | ⟨⟩ <;> rcases y with q | ⟨⟩
    · exact (hagree _ _ (d p).2 (d q).2).symm.trans (hd p q)
    · rfl
    · exact (hAc.posDef.isHermitian.apply k (d q).1).symm
    · exact hAc.diag k
  refine ⟨r, hr, v, fun p => hAc.offDiag _ _ (d p).2, hf ▸ hAc.submatrix f f.injective, ?_, ?_⟩
  · rintro ⟨z, hz, g, hg⟩
    apply hAn
    exact ⟨z, hz, g.trans f, by rw [← hf] at hg; exact hg⟩
  · rwa [← hf, det_submatrix_equiv_self]

end ResearchMath.Det14

#print axioms ResearchMath.Det14.exists_blockMatrix_perm
#print axioms ResearchMath.Det14.isBlock_submatrix_ne
#print axioms ResearchMath.Det14.reduction
