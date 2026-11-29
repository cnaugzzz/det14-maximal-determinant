import ResearchMath.Problems.Det14.Reduction
import ResearchMath.Problems.Det14.C3All

/-!
# DET14: Theorem `thm:aboveblock`

Every `G ∈ 𝒢_14` with `det G > L` is a block matrix whose shape is one of the eight
partitions of Table `tab:high`.
-/

namespace ResearchMath.Det14

open Matrix ResearchMath.Det14.C3Matrix ResearchMath.Det14.C3Shape4333
open scoped ComplexOrder

/-! ## `thm:aboveblock` and its last bridges (manuscript `lem:orbit`, `prop:coverage`) -/

/-- Enumerate the nonempty label fibers and the points within each fiber. -/
private lemma orbit_isBlock_of_labels {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (G : Matrix ι ι ℂ) (label : ι → α)
    (hG : ∀ p q, G p q = if p = q then 14 else if label p = label q then 2 else -1) :
    IsBlock G := by
  classical
  let Q := Set.range label
  let π : ι → Q := fun p => ⟨label p, p, rfl⟩
  let _ : Fintype Q := (Set.finite_range label).fintype
  let c := (Fintype.equivFin Q).symm
  let fiber (a : Q) := {x : ι // π x = a}
  let size (i : Fin (Fintype.card Q)) := Fintype.card (fiber (c i))
  let r := List.ofFn size
  let b : Fin r.length ≃ Q := (finCongr (List.length_ofFn (f := size))).trans c
  have hs (i : Fin r.length) : r.get i = Fintype.card (fiber (b i)) := List.get_ofFn size i
  let f (i : Fin r.length) : Fin (r.get i) ≃ fiber (b i) :=
    (finCongr (hs i)).trans (Fintype.equivFin _).symm
  let e : BIdx r ≃ ι := (Equiv.sigmaCongr (β₂ := fiber) b f).trans (Equiv.sigmaFiberEquiv π)
  have he (p : BIdx r) : π (e p) = b p.1 := (f p.1 p.2).property
  refine ⟨r, ?_, e, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨p, hp⟩ := (c i).property
    exact Fintype.card_pos_iff.mpr ⟨⟨p, Subtype.ext hp⟩⟩
  · ext p q
    have hlabel : label (e p) = label (e q) ↔ p.1 = q.1 := calc
      _ ↔ π (e p) = π (e q) := Subtype.ext_iff.symm
      _ ↔ _ := by rw [he, he, b.injective.eq_iff]
    simp only [submatrix_apply, hG, blockMatrix, of_apply, e.injective.eq_iff, hlabel]

private lemma orbit_tab {α : Type*} (xs : List α) (d : α) {n : ℕ} (h : xs.length = n) :
    List.ofFn (fun i : Fin n => xs.getD i.val d) = xs := by
  subst n
  apply List.ext_getElem <;> simp [List.getD_eq_getElem?_getD, *]

private lemma orbit_getD_mem {α : Type*} (xs : List α) (d : α) {i : ℕ} (h : i < xs.length) :
    xs.getD i d ∈ xs := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private lemma orbit_lengths {x : Column} {r : List ℕ}
    (hx : List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r) (i : Fin r.length) :
    (x.getD i.val []).length = r.get i := by
  have hi : i.val < x.length := hx.length_eq.symm ▸ i.isLt
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.get_eq_getElem] using
    hx.get hi i.isLt

/-- `lem:orbit` (2), direction used: a column passing `blockCriterion` gives a block `G̃`. -/
theorem isBlock_extMatrix_of_blockCriterion (r : List ℕ) (hr : ∀ n ∈ r, 0 < n)
    (x : Column) (hx : List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r)
    (hc : blockCriterion x = true) : IsBlock (extMatrix r (colVec r x)) := by
  classical
  let B (i : Fin r.length) := x.getD i.val []
  have htab : List.ofFn B = x := orbit_tab x [] hx.length_eq
  simp only [blockCriterion, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hc
  have hcard : (Finset.univ.filter fun i : Fin r.length => twoBlock (B i) = true).card ≤ 1 := by
    simpa only [← List.countP_ofFn, htab, List.countP_eq_length_filter] using hc.2
  have uniq {i j : Fin r.length} (hi : twoBlock (B i) = true) (hj : twoBlock (B j) = true) :
      i = j := Finset.card_le_one_iff.mp hcard (by simpa using hi) (by simpa using hj)
  let old (i : Fin r.length) : Option (Fin r.length) := if twoBlock (B i) then none else some i
  have hinj : Function.Injective old := by
    intro i j h
    by_cases hi : twoBlock (B i) = true <;> by_cases hj : twoBlock (B j) = true
    · exact uniq hi hj
    all_goals simp [old, hi, hj] at h
    exact h
  have hcol (p : BIdx r) : colVec r x p = if twoBlock (B p.1) then 2 else -1 := by
    have hem : (B p.1).getD p.2.val (0,0) ∈ B p.1 :=
      orbit_getD_mem _ _ (by rw [show (B p.1).length = _ from orbit_lengths hx p.1]; exact p.2.isLt)
    have hm : B p.1 ∈ x := orbit_getD_mem _ _ (hx.length_eq.symm ▸ p.1.isLt)
    change C3Bridge.toC ((B p.1).getD p.2.val (0,0)) = _
    by_cases h : twoBlock (B p.1) = true
    · have hlen : 0 < (B p.1).length := (orbit_lengths hx p.1).symm ▸ hr _ (List.get_mem r p.1)
      have hn : (B p.1).isEmpty = false := by
        cases he : B p.1 <;> simp_all only [List.length_nil, Nat.lt_irrefl, List.isEmpty_cons]
      have ht : (B p.1).all (· == (2,0)) = true := by simpa [twoBlock, hn] using h
      have hv := List.all_eq_true.mp ht _ hem
      rw [ite_eq_left h, (beq_iff_eq.mp hv), C3Bridge.toC_two]
    · have ht := (hc.1 _ hm).resolve_right h
      have hv := List.all_eq_true.mp ht _ hem
      rw [ite_eq_right h, (beq_iff_eq.mp hv), C3Bridge.toC_neg_one]
  let label : BIdx r ⊕ Unit → Option (Fin r.length) := Sum.elim (fun p => old p.1) (fun _ => none)
  apply orbit_isBlock_of_labels _ label
  rintro (p | ⟨⟩) (q | ⟨⟩)
  · simp [label, extMatrix, blockMatrix, hinj.eq_iff]
  · by_cases h : twoBlock (B p.1) = true <;> simp [label, old, extMatrix, hcol, h]
  · by_cases h : twoBlock (B q.1) = true <;> simp [label, old, extMatrix, hcol, h]
    exact map_natCast (starRingEnd ℂ) 2
  · simp [extMatrix]

/-- Match positions of equal entries by comparing each value's multiplicity. -/
private lemma orbit_perm_slots {α : Type*} [DecidableEq α] {n : ℕ} (f g : Fin n → α)
    (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g (σ i) = f i := by
  classical
  let a (v : α) : {i // f i = v} ≃ {i // g i = v} := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_subtype, ← List.count_ofFn] using h.count_eq v)
  exact ⟨Equiv.ofFiberEquiv a, Equiv.ofFiberEquiv_map a⟩

/-- Permuting entries inside blocks gives a permutation-similar `G̃` (part of `lem:orbit` (1)). -/
theorem isBlock_extMatrix_of_perm (r : List ℕ) (x y : Column)
    (hx : List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r)
    (hxy : List.Forall₂ (fun (b c : Block) => b.Perm c) x y)
    (hb : IsBlock (extMatrix r (colVec r y))) : IsBlock (extMatrix r (colVec r x)) := by
  classical
  have hperm (i : Fin r.length) : (x.getD i.val []).Perm (y.getD i.val []) := by
    have hi : i.val < x.length := hx.length_eq.symm ▸ i.isLt
    have hj : i.val < y.length := hxy.length_eq ▸ hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
      hxy.get hi hj
  have hslots (i : Fin r.length) : ∃ s : Equiv.Perm (Fin (r.get i)), ∀ k,
      (y.getD i.val []).getD (s k).val (0,0) = (x.getD i.val []).getD k.val (0,0) := by
    apply orbit_perm_slots (n := r.get i) (fun k => (x.getD i.val []).getD k.val (0,0))
      (fun k => (y.getD i.val []).getD k.val (0,0))
    rw [orbit_tab _ _ (orbit_lengths hx i), orbit_tab _ _ ((hperm i).length_eq.symm.trans (orbit_lengths hx i))]
    exact hperm i
  choose s hs using hslots
  let d : BIdx r ≃ BIdx r := Equiv.sigmaCongrRight s
  have hd (p : BIdx r) : colVec r y (d p) = colVec r x p := congrArg C3Bridge.toC (hs p.1 p.2)
  let e := Equiv.sumCongr d (Equiv.refl Unit)
  have he (p q : BIdx r ⊕ Unit) : extMatrix r (colVec r y) (e p) (e q) = extMatrix r (colVec r x) p q := by
    rcases p with p | ⟨⟩ <;> rcases q with q | ⟨⟩
    · change blockMatrix r (d p) (d q) = blockMatrix r p q
      simp only [blockMatrix, of_apply, d.injective.eq_iff]; rfl
    · exact hd p
    · exact congrArg star (hd q)
    · rfl
  obtain ⟨t, ht, a, ha⟩ := hb
  refine ⟨t, ht, a.trans e.symm, Matrix.ext fun p q => ?_⟩
  have h := he (e.symm (a p)) (e.symm (a q))
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  exact h.symm.trans (congrFun (congrFun ha p) q)

/-- Manuscript Theorem `thm:aboveblock`. -/
theorem aboveBlock {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : Fintype.card ι = 14)
    (G : Matrix ι ι ℂ) (hG : InClass G) (hdet : (C2.L : ℝ) < G.det.re) :
    ∃ r ∈ C2.highShapes, ∃ e : BIdx r ≃ ι, G.submatrix e e = blockMatrix r := by
  classical
  have hb : IsBlock G := by
    by_contra hn
    obtain ⟨r, hr, v, hv, _, hnb, hL⟩ := reduction hm G hG hn hdet
    have basic : ∀ s ∈ C2.extensionShapes, s.sum = 13 ∧ ∀ n ∈ s, 0 < n := by decide
    obtain ⟨hsum, hpos⟩ := basic r hr
    -- Use the certified C3 rows, without recomputing the representative lists.
    have row {s : List ℕ} {c : ℤ} {a b : ℕ} (h : 13 ≤ c)
        (t : normCap s = c ∧ (representatives s).length = a ∧
          (passing s).length = b ∧ (passing s).all blockCriterion = true) :
        13 ≤ normCap s ∧ (passing s).all blockCriterion = true :=
      ⟨t.1.symm ▸ h, t.2.2.2⟩
    have tab : 13 ≤ normCap r ∧ (passing r).all blockCriterion = true := by
      obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀⟩ := C3.extension_table
      simp only [C2.extensionShapes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact row (by decide) t₁
      · exact row (by decide) t₂
      · exact row (by decide) t₃
      · exact row (by decide) t₄
      · exact row (by decide) t₅
      · exact row (by decide) t₆
      · exact row (by decide) t₇
      · exact row (by decide) t₈
      · exact row (by decide) t₉
      · exact row (by decide) t₁₀
    obtain ⟨x, hx, hxR, rfl⟩ := exists_column_of_inR r v hv
    obtain ⟨y, hy, hxy⟩ := exists_mem_representatives_perm r hsum tab.1 x hx hxR
      (vectorNorm_le_normCap r hpos hsum x hx hL)
    have hpass : y ∈ passing r := List.mem_filter.mpr ⟨hy,
      (C3Bridge.exactTest_perm r hxy).symm.trans ((exactTest_iff r hpos hsum x hx).mpr hL)⟩
    have hys := ((mem_representatives r hsum tab.1 y).mp hy).1
    exact hnb (isBlock_extMatrix_of_perm r x y hx hxy
      (isBlock_extMatrix_of_blockCriterion r hpos y hys (List.all_eq_true.mp tab.2 y hpass)))
  -- Sort the block parts and identify the shape in the C2 high-determinant table.
  obtain ⟨u, hu, a, ha⟩ := hb
  let t := (u : Multiset ℕ).sort (· ≥ ·)
  have hp : t.Perm u := by rw [← Multiset.coe_eq_coe]; exact Multiset.sort_eq _ _
  obtain ⟨b, hb⟩ := exists_blockMatrix_perm hp.symm
  let c := b.trans a
  have hc : G.submatrix c c = blockMatrix t := Matrix.ext fun p q =>
    (congrFun (congrFun ha (b p)) (b q)).trans (congrFun (congrFun hb p) q)
  have htpos : ∀ x ∈ t, 0 < x := fun x hx => hu x (hp.mem_iff.mp hx)
  have hsum : t.sum = 14 := by simpa only [BlockAux.card_BIdx, hm] using Fintype.card_congr c
  rw [← det_submatrix_equiv_self c G, hc, det_blockMatrix t htpos, Complex.intCast_re] at hdet
  exact ⟨t, (C2.mem_high_shapes _).2
    ⟨Multiset.pairwise_sort _ _, htpos, hsum, by exact_mod_cast hdet⟩, c, hc⟩

end ResearchMath.Det14

#print axioms ResearchMath.Det14.aboveBlock
