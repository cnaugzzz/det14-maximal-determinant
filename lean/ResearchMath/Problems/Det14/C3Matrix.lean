import ResearchMath.Problems.Det14.C3Bridge
import ResearchMath.Problems.Det14.C3All

/-!
# DET14: C3 at matrix level — `exactTest ⇔ det G̃ > L` and the norm cap (`lem:cap` (2))

`G̃ = [[B(r), x], [x*, 14]]` indexed by `BIdx r ⊕ Unit` (manuscript eq. `ext`).
`colVec r x` reads an integer-pair column `x : Column` as a vector on `BIdx r` via `toC`.
-/

namespace ResearchMath.Det14.C3Matrix

open Matrix ResearchMath.Det14 ResearchMath.Det14.C3Shape4333 ResearchMath.Det14.C3Bridge
open scoped ComplexOrder

/-- The column `x` as a vector on `BIdx r` (entry `k` of block `i`). -/
noncomputable def colVec (r : List ℕ) (x : Column) : BIdx r → ℂ :=
  fun y => toC ((x.getD y.1 []).getD y.2 (0, 0))

/-- `G̃` of manuscript eq. `ext`. -/
noncomputable def extMatrix (r : List ℕ) (v : BIdx r → ℂ) :
    Matrix (BIdx r ⊕ Unit) (BIdx r ⊕ Unit) ℂ :=
  Matrix.fromBlocks (blockMatrix r) (Matrix.of fun y (_ : Unit) => v y)
    (Matrix.of fun (_ : Unit) y => star (v y)) (Matrix.of fun _ _ => 14)

private abbrev shapeOK (x : Column) (r : List ℕ) :=
  List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r

private lemma tab_getD {α : Type*} (xs : List α) (d : α) {n : ℕ} (h : xs.length = n) :
    List.ofFn (fun i : Fin n => xs.getD i.val d) = xs := by
  subst n
  apply List.ext_getElem <;> simp [List.getD_eq_getElem?_getD, *]

private lemma zip_tabs {α β : Type*} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i,g i)) := by
  apply List.ext_getElem <;> simp [List.getElem_zip]

private abbrev blk (x : Column) {r : List ℕ} (i : Fin r.length) := x.getD i.val []

private lemma blk_length {r : List ℕ} {x : Column} (hx : shapeOK x r) (i : Fin r.length) :
    (blk x i).length = r.get i := by
  have hi : i.val < x.length := hx.length_eq.symm ▸ i.isLt
  simpa [blk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.get_eq_getElem] using
    hx.get hi i.isLt

private lemma fold_toC {α : Type*} (f : α → Entry) (l : List α) (s : Entry) :
    toC (l.foldl (fun a z => eadd a (f z)) s) = toC s + (l.map (toC ∘ f)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons z zs ih => simp [ih, toC_eadd, add_assoc]

private lemma sumC_blk {r : List ℕ} {x : Column} (hx : shapeOK x r) (i : Fin r.length) :
    blockSumC r (colVec r x) i = toC (blockSum (blk x i)) := by
  have h := fold_toC id (blk x i) (0,0)
  have ht := tab_getD (blk x i) (0,0) (blk_length hx i)
  change (∑ k : Fin (r.get i), toC ((blk x i).getD k.val (0,0))) = _
  simp only [blockSum, id_eq, Function.comp_id, show toC (0,0) = 0 by simp [toC], zero_add] at h ⊢
  rw [h, ← ht]; simp [List.map_ofFn, List.sum_ofFn, List.getD_eq_getElem?_getD]

private lemma normC_col {r : List ℕ} {x : Column} (hx : shapeOK x r) :
    (∑ y, star (colVec r x y) * colVec r x y) = (vectorNorm x : ℂ) := by
  rw [Fintype.sum_sigma]
  unfold vectorNorm
  conv_rhs => rw [← tab_getD x [] hx.length_eq, List.map_ofFn, List.sum_ofFn]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Fin (r.get i), star (toC ((blk x i).getD j.val (0,0))) *
    toC ((blk x i).getD j.val (0,0))) = _
  simp_rw [star_toC_mul_self]
  change _ = ((((blk x i).map C3Shape4333.enorm).sum : ℤ) : ℂ)
  conv_rhs => rw [← tab_getD (blk x i) (0,0) (blk_length hx i), List.map_ofFn, List.sum_ofFn]
  push_cast
  rfl

private abbrev Pval (r : List ℕ) := (r.map blockD).foldl Nat.lcm 1
private abbrev coeff (r : List ℕ) (i : Fin r.length) := Pval r / blockD (r.get i)
private abbrev csList (r : List ℕ) := (r.map blockD).map fun d => ((Pval r / d : ℕ) : ℤ)
private abbrev Hval (r : List ℕ) : ℤ := Pval r - ((r.zip (csList r)).map fun (n,c) => (n : ℤ)*c).sum

private lemma cs_tab (r : List ℕ) : csList r = List.ofFn (fun i => (coeff r i : ℤ)) := by
  apply List.ext_getElem <;> simp [csList, coeff, List.get_eq_getElem]

private lemma h_fin (r : List ℕ) : Hval r = (Pval r : ℤ) - ∑ i, (r.get i : ℤ) * coeff r i := by
  unfold Hval
  rw [cs_tab]
  conv_lhs => enter [2,1,2,1]; rw [← List.ofFn_get r]
  rw [zip_tabs, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma p_pos (r : List ℕ) : 0 < Pval r := by
  apply foldl_lcm_pos _ _ (by decide)
  simp [blockD]

private lemma coeff_mul (r : List ℕ) (i : Fin r.length) : coeff r i * blockD (r.get i) = Pval r := by
  apply Nat.div_mul_cancel
  exact (dvd_foldl_lcm _ _).2 _ (List.mem_map.mpr ⟨_, List.get_mem r i, rfl⟩)

private lemma h_pos (r : List ℕ) (hr : ∀ n ∈ r, 0 < n) (hsum : r.sum = 13) : 0 < Hval r := by
  have hk (i : Fin r.length) : 15 * (coeff r i : ℤ) ≤ Pval r := by
    have hn := hr _ (List.get_mem r i)
    have hd : 15 ≤ blockD (r.get i) := by unfold blockD; omega
    exact_mod_cast calc 15 * coeff r i ≤ blockD (r.get i) * coeff r i := Nat.mul_le_mul_right _ hd
                        _ = Pval r := by rw [Nat.mul_comm, coeff_mul]
  have ht : 15 * (∑ i, (r.get i : ℤ) * coeff r i) ≤ (13 : ℤ) * Pval r := by
    have hs : (∑ i : Fin r.length, (r.get i : ℤ)) = 13 := by
      exact_mod_cast (show ∑ i : Fin r.length, r.get i = 13 by simpa using hsum)
    rw [← hs, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc _ = (r.get i : ℤ) * (15 * coeff r i) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hk i) (by positivity)
  have hp : (0 : ℤ) < Pval r := by exact_mod_cast p_pos r
  rw [h_fin]; omega

private lemma form_num {r : List ℕ} (hr : ∀ n ∈ r, 0 < n) (hsum : r.sum = 13)
    {x : Column} (hx : shapeOK x r) : form (blockMatrix r) (colVec r x) (colVec r x) =
      (numerator (Pval r) (Hval r) (csList r) x : ℂ) / ((12 * (Pval r : ℤ) * Hval r : ℤ) : ℂ) := by
  let s (i : Fin r.length) := blockSum (blk x i)
  let c (i : Fin r.length) : ℤ := coeff r i
  let pairs := (csList r).zip (x.map blockSum)
  have hzip : pairs = List.ofFn (fun i => (c i,s i)) := by
    unfold pairs
    rw [cs_tab]
    conv_lhs => enter [2,2]; rw [← tab_getD x [] hx.length_eq]
    rw [List.map_ofFn, zip_tabs]
    rfl
  let ws : Entry := pairs.foldl (fun a p => eadd a (escale p.1 p.2)) (0,0)
  have hws : toC ws = ∑ i, (c i : ℂ) * toC (s i) := by
    have h := fold_toC (fun p : ℤ × Entry => escale p.1 p.2) pairs (0,0)
    change toC ws = _ at h
    rw [h, hzip, List.map_ofFn, List.sum_ofFn]
    simp [Function.comp_def, toC_escale, show toC (0,0) = 0 by simp [toC]]
  have hnorm : (((pairs.map (fun p => p.1 * C3Shape4333.enorm p.2)).sum : ℤ) : ℂ) =
      ∑ i, (c i : ℂ) * (star (toC (s i)) * toC (s i)) := by
    rw [hzip, List.map_ofFn, List.sum_ofFn]
    simp_rw [star_toC_mul_self]
    simp
  have hn : (numerator (Pval r) (Hval r) (csList r) x : ℂ) =
      (Pval r : ℂ) * (Hval r : ℂ) * (vectorNorm x : ℂ) -
      3 * (Hval r : ℂ) * ∑ i, (c i : ℂ) * (star (toC (s i)) * toC (s i)) +
      12 * (star (∑ i, (c i : ℂ) * toC (s i)) * (∑ i, (c i : ℂ) * toC (s i))) := by
    change (((Pval r : ℤ) * Hval r * vectorNorm x - 3 * Hval r *
      (pairs.map (fun p => p.1 * C3Shape4333.enorm p.2)).sum + 12 * C3Shape4333.enorm ws : ℤ) : ℂ) = _
    rw [← hnorm, ← hws, star_toC_mul_self]
    push_cast; rfl
  have hH : (Hval r : ℂ) = (Pval r : ℂ) - ∑ i, (r.get i : ℂ) * (c i : ℂ) := by
    rw [h_fin]; push_cast; rfl
  have hd (i : Fin r.length) : (12 + 3 * r.get i) ∣ Pval r :=
    (dvd_foldl_lcm _ _).2 _ (List.mem_map.mpr ⟨_, List.get_mem r i, rfl⟩)
  rw [form, quadForm_inv_blockMatrix_num r hr (by omega) _ hd (p_pos r), hn]
  dsimp only
  simp_rw [normC_col hx, sumC_blk hx]
  have hDen : ((12 * (Pval r : ℤ) * Hval r : ℤ) : ℂ) = 12 * (Pval r : ℂ) * (Hval r : ℂ) := by norm_cast
  rw [hDen, hH]
  simp only [c, Int.cast_natCast]
  rfl

private lemma det_re {r : List ℕ} (hr : ∀ n ∈ r, 0 < n) (hsum : r.sum = 13) (v : BIdx r → ℂ) :
    (extMatrix r v).det.re = (C1.blockDet r : ℝ) * (14 - (form (blockMatrix r) v v).re) := by
  rw [extMatrix, det_oneExt _ (posDef_blockMatrix r hr (by omega)) v 14, det_blockMatrix r hr]
  simp [Complex.mul_re]

/-- The integer test of C3 decides `det G̃ > L` exactly (manuscript `prop:coverage`, last
sentence). -/
theorem exactTest_iff (r : List ℕ) (hr : ∀ n ∈ r, 0 < n) (hsum : r.sum = 13) (x : Column)
    (hx : List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r) :
    exactTest r x = true ↔ (L : ℝ) < (extMatrix r (colVec r x)).det.re := by
  let D : ℤ := 12 * (Pval r : ℤ) * Hval r
  let N := numerator (Pval r) (Hval r) (csList r) x
  have hD : (0 : ℝ) < (D : ℝ) := by
    have hp : (0 : ℤ) < Pval r := by exact_mod_cast p_pos r
    have hh := h_pos r hr hsum
    exact_mod_cast (show 0 < D by dsimp only [D]; positivity)
  have hq : (form (blockMatrix r) (colVec r x) (colVec r x)).re = (N : ℝ) / D := by
    rw [form_num hr hsum hx]
    change ((N : ℂ) / (D : ℂ)).re = _
    norm_cast
  change decide (L * D < C1.blockDet r * (14 * D - N)) = true ↔ _
  rw [decide_eq_true_eq, det_re hr hsum, hq]
  have he : (C1.blockDet r : ℝ) * (14 - (N : ℝ) / D) =
      ((C1.blockDet r : ℝ) * (14 * D - N)) / D := by field_simp [hD.ne']
  rw [he, lt_div_iff₀ hD]
  norm_cast

/-- Every vector with entries in `R` and `det G̃ > L` is the image of an integer-pair column
of the right shape (so the C3 enumeration applies to it). -/
theorem exists_column_of_inR (r : List ℕ) (v : BIdx r → ℂ) (hv : ∀ y, InR (v y)) :
    ∃ x : Column, List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r ∧
      (∀ b ∈ x, ∀ z ∈ b, inR z = true) ∧ colVec r x = v := by
  classical
  choose f hf he using fun y => (inR_iff _).mp (hv y)
  let B (i : Fin r.length) := List.ofFn fun k : Fin (r.get i) => f ⟨i,k⟩
  refine ⟨List.ofFn B, List.forall₂_iff_get.mpr ⟨by simp, ?_⟩, ?_, ?_⟩
  · intro i hi hj
    simp [List.get_eq_getElem, B]
  · intro b hb z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
    exact hf _
  · funext ⟨i,k⟩
    simpa [colVec, B, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem] using he ⟨i,k⟩

private abbrev capT (r : List ℕ) := (r.map blockD).foldl max 0

private lemma le_foldMax (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a ∧ ∀ z ∈ l, z ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h,h'⟩ := ih (max a b)
    exact ⟨(le_max_left ..).trans h, fun z hz => (List.mem_cons.mp hz).elim
      (fun e => by subst z; exact (le_max_right a b).trans h) (h' z)⟩

private lemma foldMax_cast (l : List ℕ) (a : ℕ) :
    (l.map (fun n : ℕ => (n : ℤ))).foldl max (a : ℤ) = ((l.foldl max a : ℕ) : ℤ) := by
  induction l generalizing a with
  | nil => rfl
  | cons n l ih => simp only [List.map_cons, List.foldl_cons, ← Nat.cast_max, ih]

private lemma norm_le_t_form {r : List ℕ} (hr : ∀ n ∈ r, 0 < n) (hsum : r.sum = 13)
    (v : BIdx r → ℂ) (ht : 0 < capT r) :
    (∑ y, ‖v y‖ ^ 2) ≤ (capT r : ℝ) * (form (blockMatrix r) v v).re := by
  let t : ℝ := capT r
  let d (i : Fin r.length) : ℝ := blockD (r.get i)
  let b (i : Fin r.length) := ∑ j : Fin (r.get i), ‖v ⟨i,j⟩‖ ^ 2
  let S := blockSumC r v
  let Z := ∑ i, S i / blockDC r i
  let G := ∑ i : Fin r.length, (r.get i : ℝ) / d i
  have hd (i : Fin r.length) : d i = 12 + 3 * (r.get i : ℝ) := by simp [d, blockD]
  have hd15 (i : Fin r.length) : 15 ≤ d i := by
    have h := hr _ (List.get_mem r i)
    have : 15 ≤ blockD (r.get i) := by unfold blockD; omega
    dsimp only [d]; exact_mod_cast this
  have hdt (i : Fin r.length) : d i ≤ t := by
    dsimp only [d,t]
    exact_mod_cast (le_foldMax (r.map blockD) 0).2 _ (List.mem_map.mpr ⟨_, List.get_mem r i,rfl⟩)
  have htc : 0 < t := by dsimp only [t]; exact_mod_cast ht
  have hDC (i : Fin r.length) : blockDC r i = (d i : ℂ) := by simp [hd, blockDC]
  have hb (i : Fin r.length) : 0 ≤ b i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS (i : Fin r.length) : ‖S i‖ ^ 2 ≤ r.get i * b i := by
    have h1 : ‖S i‖ ≤ ∑ j, ‖v ⟨i,j⟩‖ := norm_sum_le _ _
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin (r.get i) => ‖v ⟨i,j⟩‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hG : G ≤ 13/15 := by
    calc G ≤ ∑ i : Fin r.length, (r.get i : ℝ) / 15 := by
          exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (hd15 i)
         _ = 13/15 := by
          rw [← Finset.sum_div]
          congr 1
          exact_mod_cast (show ∑ i : Fin r.length, r.get i = 13 by simpa using hsum)
  have hX : (∑ y, ‖v y‖ ^ 2) = ∑ i, b i := Fintype.sum_sigma _
  have hq : (form (blockMatrix r) v v).re =
      (∑ i, b i) / 12 - (∑ i, ‖S i‖ ^ 2 / (4 * d i)) + ‖Z‖ ^ 2 / (1 - G) := by
    have hh : form (blockMatrix r) v v =
        (((∑ i, b i) / 12 - (∑ i, ‖S i‖ ^ 2 / (4 * d i)) + ‖Z‖ ^ 2 / (1 - G) : ℝ) : ℂ) := by
      rw [form, quadForm_inv_blockMatrix r hr (by omega)]
      change (∑ y, star (v y) * v y) / 12 - (∑ i, star (S i) * S i / (4 * blockDC r i)) +
        star Z * Z / (1 - ∑ i : Fin r.length, (r.get i : ℂ) / blockDC r i) = _
      rw [← hX]
      simp only [BlockAux.star_mul_self', hDC, G, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [hh, Complex.ofReal_re]
  have hblock (i : Fin r.length) : b i / t ≤ b i / 12 - ‖S i‖ ^ 2 / (4 * d i) := by
    have hd0 : 0 < d i := by linarith [hd15 i]
    calc b i / t ≤ b i / d i := div_le_div_of_nonneg_left (hb i) hd0 (hdt i)
         _ ≤ _ := by
          apply (le_sub_iff_add_le).mpr
          field_simp [hd0]
          nlinarith [hS i, congrArg (fun z : ℝ => b i * z) (hd i)]
  rw [hX, hq]
  change _ ≤ t * _
  rw [mul_comm t, ← div_le_iff₀ htc]
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hblock i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div] at hf
  linarith [div_nonneg (sq_nonneg ‖Z‖) (by linarith : 0 ≤ 1-G)]

/-- Manuscript `lem:cap` (2): `det G̃ > L` forces `‖x‖² ≤ C(r)`. -/
theorem vectorNorm_le_normCap (r : List ℕ) (hr : ∀ n ∈ r, 0 < n) (hsum : r.sum = 13)
    (x : Column) (hx : List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r)
    (hdet : (L : ℝ) < (extMatrix r (colVec r x)).det.re) :
    vectorNorm x ≤ normCap r := by
  have hp := (posDef_blockMatrix r hr (by omega)).det_pos
  rw [det_blockMatrix r hr] at hp
  have hB : (0 : ℝ) < C1.blockDet r := by simpa using (Complex.pos_iff.mp hp).1
  have hBz : 0 < C1.blockDet r := by exact_mod_cast hB
  have ht : 0 < capT r := by
    obtain ⟨a,ha⟩ : ∃ a, a ∈ r := by cases r <;> simp_all
    exact lt_of_lt_of_le (by simp [blockD] : 0 < blockD a)
      ((le_foldMax _ 0).2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have htR : (0 : ℝ) < capT r := by exact_mod_cast ht
  let v := colVec r x
  have hN : (∑ y, ‖v y‖ ^ 2) = (vectorNorm x : ℝ) := by
    have h := normC_col hx
    change (∑ y, star (v y) * v y) = _ at h
    simp only [BlockAux.star_mul_self', ← Complex.ofReal_sum] at h
    exact_mod_cast h
  have hn := norm_le_t_form hr hsum v ht
  rw [hN] at hn
  rw [det_re hr hsum] at hdet
  change (L : ℝ) < (C1.blockDet r : ℝ) * (14 - (form (blockMatrix r) v v).re) at hdet
  apply (lt_iff_le_floor _ _ _ hBz).mp
  simp only [bind_pure_comp, List.map_eq_map]
  have hmax : List.foldl max (0 : ℤ) (List.map (Nat.cast : ℕ → ℤ) (r.map blockD)) = (capT r : ℤ) :=
    foldMax_cast (r.map blockD) 0
  rw [hmax]
  change vectorNorm x * C1.blockDet r < (capT r : ℤ) * (14 * C1.blockDet r - L)
  have h := mul_lt_mul_of_pos_left hdet htR
  have h' := mul_le_mul_of_nonneg_right hn hB.le
  exact_mod_cast (show (vectorNorm x : ℝ) * C1.blockDet r < (capT r : ℝ) * (14 * C1.blockDet r - L) by
    linarith only [h,h'])

end ResearchMath.Det14.C3Matrix

#print axioms ResearchMath.Det14.C3Matrix.exactTest_iff
#print axioms ResearchMath.Det14.C3Matrix.exists_column_of_inR
#print axioms ResearchMath.Det14.C3Matrix.vectorNorm_le_normCap
