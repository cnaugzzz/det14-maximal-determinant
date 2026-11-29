import ResearchMath.Problems.Det14.ClonePos
import ResearchMath.Problems.Det14.Reindex
import ResearchMath.Problems.Det14.DiagReduce
import ResearchMath.Problems.Det14.Block

/-!
# DET14: strict one-row cloning from a selected pair (manuscript `lem:clone`, after "Choice of a pair")

Threshold form: `12 det G_k̂ < det G` for every `k` (implied by `det G > 12 Δ_{m-1}`).
-/

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder

private def capKeep {n : Type*} : n ⊕ Unit → n ⊕ Fin 2 :=
  Sum.elim Sum.inl (fun _ => Sum.inr 1)

private theorem capKeep_ne {n : Type*} (z : n ⊕ Unit) : capKeep z ≠ Sum.inr 0 := by
  cases z <;> simp [capKeep]

private noncomputable def capMinorEquiv {n ι : Type*} (e : n ⊕ Fin 2 ≃ ι) :
    n ⊕ Unit ≃ {x // x ≠ e (Sum.inr 0)} :=
  Equiv.ofBijective (fun z => ⟨e (capKeep z), e.injective.ne (capKeep_ne z)⟩) (by
    constructor
    · intro z w h
      have h' : capKeep z = capKeep w := e.injective (congrArg Subtype.val h)
      cases z <;> cases w <;> simp_all [capKeep]
    · rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := e.surjective x
      rcases z with k | f
      · exact ⟨Sum.inl k, rfl⟩
      · fin_cases f
        · exact (hx rfl).elim
        · exact ⟨Sum.inr (), rfl⟩)

/-- Clone the first distinguished index in any presentation in which its form is larger. -/
private theorem capOrdered {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (G : Matrix ι ι ℂ) (hG : InClass G) (A : Matrix n n ℂ) (a b : n → ℂ) (α : ℂ)
    (e : n ⊕ Fin 2 ≃ ι) (he : G.submatrix e e = twoExt A a b 14 α)
    (hthr : ∀ k : ι,
      12 * (G.submatrix (Subtype.val : {x : ι // x ≠ k} → ι) Subtype.val).det.re < G.det.re)
    (hpq : (form A b b).re ≤ (form A a a).re)
    (hsel : 2 < ‖α‖ ∨ (α = 2 ∧ a ≠ b)) :
    ∃ (k : ι) (G' : Matrix ι ι ℂ), InClass G' ∧
      (∀ x y : ι, x ≠ k → y ≠ k → G' x y = G x y) ∧ G.det.re < G'.det.re := by
  have hC := hG.submatrix e e.injective
  rw [he] at hC
  have hA : A.PosDef := hC.posDef.submatrix (e := (Sum.inl : n → n ⊕ Fin 2)) Sum.inl_injective
  let B := Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
    (Matrix.of fun (_ : Unit) j => star (b j)) (Matrix.of fun _ _ => (14 : ℂ))
  let v : {x // x ≠ e (Sum.inr 0)} → ι := Subtype.val
  let M := G.submatrix v v
  let d := capMinorEquiv e
  have hMB : M.submatrix d d = B := by
    ext x y
    change (G.submatrix e e) (capKeep x) (capKeep y) = B x y
    rw [he]
    cases x <;> cases y <;> rfl
  have hB : B.PosDef := by
    rw [← hMB]
    exact (hG.posDef.submatrix Subtype.val_injective).submatrix d.injective
  have hq14 : (form A b b).re < 14 := form_re_lt_of_posDef A hA b 14 (by simpa [B] using hB)
  have hM : M.det = A.det * (14 - form A b b) := by
    calc M.det = (M.submatrix d d).det := (det_submatrix_equiv_self d M).symm
         _ = B.det := congrArg Matrix.det hMB
         _ = _ := det_oneExt A hA b 14
  have hdet : G.det = (twoExt A a b 14 α).det := by rw [← he, det_submatrix_equiv_self]
  have hT : 12 * M.det.re < G.det.re := hthr _
  rw [hM, hdet] at hT
  have hp2 := form_lt_two_of_det_gt A hA a b α hq14 hT
  have hclone := InClass.clone A a b α hC (by linarith only [hpq, hp2])
  have hgain := clone_gain_pos A hA a b α hpq hp2 (hsel.imp_right And.left)
    (Or.inr (hsel.imp_right And.right))
  refine ⟨e (Sum.inr 0), (twoExt A b b 14 2).submatrix e.symm e.symm,
    hclone.submatrix e.symm e.symm.injective, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    change (twoExt A b b 14 2) (e.symm (e u)) (e.symm (e v)) = (G.submatrix e e) u v
    rw [e.symm_apply_apply, e.symm_apply_apply, he]
    rcases u with u | u <;> rcases v with v | v
    · rfl
    · fin_cases v <;> first | exact (hy rfl).elim | rfl
    · fin_cases u <;> first | exact (hx rfl).elim | rfl
    · fin_cases u <;> fin_cases v <;> first | exact (hx rfl).elim | exact (hy rfl).elim | rfl
  · rw [det_submatrix_equiv_self, hdet]
    exact sub_pos.mp (by simpa only [Complex.sub_re] using hgain)

theorem exists_strict_clone_of_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hG : InClass G)
    (hthr : ∀ k : ι,
      12 * (G.submatrix (Subtype.val : {x : ι // x ≠ k} → ι) Subtype.val).det.re < G.det.re)
    (i j : ι) (hij : i ≠ j)
    (hsel : 2 < ‖G i j‖ ∨ (G i j = 2 ∧ ∃ w : ι, w ≠ i ∧ w ≠ j ∧ G w i ≠ G w j)) :
    ∃ (k : ι) (G' : Matrix ι ι ℂ), InClass G' ∧
      (∀ x y : ι, x ≠ k → y ≠ k → G' x y = G x y) ∧ G.det.re < G'.det.re := by
  let N := {x : ι // x ≠ i ∧ x ≠ j}
  let A : Matrix N N ℂ := G.submatrix Subtype.val Subtype.val
  let a : N → ℂ := fun x => G x.1 i
  let b : N → ℂ := fun x => G x.1 j
  obtain ⟨e, _, _, _, he, _⟩ := exists_twoExt_reindex G hG.posDef.isHermitian i j hij 14
    (hG.diag i) (hG.diag j)
  change G.submatrix e e = twoExt A a b 14 (G i j) at he
  have hs : 2 < ‖G i j‖ ∨ (G i j = 2 ∧ a ≠ b) := by
    rcases hsel with h | ⟨h, w, hwi, hwj, hw⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, fun hab => hw (congrFun hab (⟨w, hwi, hwj⟩ : N))⟩
  rcases le_total (form A b b).re (form A a a).re with h | h
  · exact capOrdered G hG A a b (G i j) e he hthr h hs
  · let s := Equiv.sumCongr (Equiv.refl N) (Equiv.swap (0 : Fin 2) 1)
    have he' : G.submatrix (s.trans e) (s.trans e) = twoExt A b a 14 (star (G i j)) := by
      change (G.submatrix e e).submatrix s s = _
      rw [he]
      ext x y
      rcases x with x | x <;> rcases y with y | y
      · rfl
      · fin_cases y <;> rfl
      · fin_cases x <;> rfl
      · fin_cases x <;> fin_cases y <;> first | rfl | simp [s, twoExt]
    apply capOrdered G hG A b a (star (G i j)) (s.trans e) he' hthr h
    rcases hs with hnorm | ⟨hα, hab⟩
    · exact Or.inl (by simpa using hnorm)
    · exact Or.inr ⟨by simp [hα], Ne.symm hab⟩

end ResearchMath.Det14

#print axioms ResearchMath.Det14.exists_strict_clone_of_pair
