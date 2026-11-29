import Mathlib
import ResearchMath.Problems.Det14.C3Coverage
import ResearchMath.Problems.Det14.BlockInv
import ResearchMath.Problems.Det14.C2
import ResearchMath.Problems.Det14.DiagReduce

/-! DET14 C3 bridge lemmas: integer pairs ↔ ℂ (`a + bω`), permutation invariance of the C3 tests. Proofs written by the Fable bridge reviewer (scratch probe, AIP-261128-1442-C) and adopted with the namespace renamed. -/
namespace ResearchMath.Det14.C3Bridge
open ResearchMath.Det14 ResearchMath.Det14.C3Shape4333

/-- The semantic map `(a,b) ↦ a + bω`. -/
noncomputable def toC (z : Entry) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * ω

theorem toC_eadd (z w : Entry) : toC (eadd z w) = toC z + toC w := by
  simp only [toC, eadd]; push_cast; ring

theorem toC_escale (k : ℤ) (z : Entry) : toC (escale k z) = (k : ℂ) * toC z := by
  simp only [toC, escale]; push_cast; ring

theorem toC_emul (z w : Entry) : toC (emul z w) = toC z * toC w := by
  simp only [toC, emul]; push_cast
  linear_combination (-((z.2 : ℂ) * w.2)) * omega_sq_add_omega_add_one

theorem toC_econj (z : Entry) : toC (econj z) = star (toC z) := by
  simp only [toC, econj, star_add, star_mul, star_intCast, star_omega]; push_cast
  linear_combination (-(z.2 : ℂ)) * omega_sq_add_omega_add_one

theorem star_toC_mul_self (z : Entry) : star (toC z) * toC z = ((C3Shape4333.enorm z : ℤ) : ℂ) := by
  simp only [toC, C3Shape4333.enorm, star_add, star_mul, star_intCast, star_omega]; push_cast
  linear_combination (((z.1 : ℂ) * z.2) + (z.2 : ℂ) ^ 2 * (ω - 1)) * omega_sq_add_omega_add_one

theorem normSq_toC (z : Entry) : Complex.normSq (toC z) = ((C3Shape4333.enorm z : ℤ) : ℝ) := by
  have h := star_toC_mul_self z
  rw [Complex.star_def, mul_comm, Complex.mul_conj] at h
  exact_mod_cast h

theorem enorm_eq_zero {z : Entry} (h : C3Shape4333.enorm z = 0) : z = (0, 0) := by
  rcases z with ⟨a, b⟩
  have h' : a * a - a * b + b * b = 0 := h
  have ha : a = 0 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b, sq_nonneg (a - 2*b), sq_nonneg (2*a - b)]
  subst ha
  have hb : b = 0 := by nlinarith [sq_nonneg b]
  subst hb; rfl

theorem toC_injective : Function.Injective toC := by
  intro z w h
  have hd : toC (eadd z (escale (-1) w)) = 0 := by rw [toC_eadd, toC_escale, h]; push_cast; ring
  have hn := star_toC_mul_self (eadd z (escale (-1) w))
  rw [hd, mul_zero] at hn
  have hz := enorm_eq_zero (by exact_mod_cast hn.symm : C3Shape4333.enorm (eadd z (escale (-1) w)) = 0)
  rcases z with ⟨a, b⟩; rcases w with ⟨c, d⟩
  simp only [eadd, escale, Prod.mk.injEq] at hz ⊢
  omega

/-- `InR` (complex) is exactly the image of the Boolean `inR` (integer pairs). -/
theorem inR_iff (w : ℂ) : InR w ↔ ∃ z : Entry, inR z = true ∧ toC z = w := by
  constructor
  · rintro ⟨a, b, rfl, ha, hb⟩
    exact ⟨(a, b), by simp [inR, ha, hb], rfl⟩
  · rintro ⟨⟨a, b⟩, hz, rfl⟩
    simp only [inR, Bool.and_eq_true, beq_iff_eq] at hz
    exact ⟨a, b, rfl, hz.1, hz.2⟩

theorem toC_neg_one : toC (-1, 0) = -1 := by simp [toC]
theorem toC_two : toC (2, 0) = 2 := by simp [toC]

/-- Integer floor step of `lem:cap`(2): for `B > 0`, `N < A/B ↔ N ≤ ⌊(A-1)/B⌋`. -/
theorem lt_iff_le_floor (N A B : ℤ) (hB : 0 < B) : N * B < A ↔ N ≤ (A - 1) / B := by
  rw [Int.le_ediv_iff_mul_le hB]; omega

/-- `foldl lcm` is a common multiple (hypothesis `hP` of `quadForm_inv_blockMatrix_num`). -/
theorem dvd_foldl_lcm (l : List ℕ) (a : ℕ) :
    a ∣ l.foldl Nat.lcm a ∧ ∀ d ∈ l, d ∣ l.foldl Nat.lcm a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.lcm a x)
    refine ⟨(Nat.dvd_lcm_left a x).trans h1, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (Nat.dvd_lcm_right a d).trans h1
    · exact h2 d hd

theorem foldl_lcm_pos (l : List ℕ) (a : ℕ) (ha : 0 < a) (hl : ∀ d ∈ l, 0 < d) :
    0 < l.foldl Nat.lcm a := by
  induction l generalizing a with
  | nil => simpa
  | cons x xs ih =>
    exact ih _ (Nat.lcm_pos ha (hl x (by simp))) (fun d hd => hl d (by simp [hd]))

/-! ### Perm-invariance of the two Boolean tests: replaces `lem:orbit`(1) at matrix level -/

theorem blockSum_perm {b c : Block} (h : b.Perm c) : blockSum b = blockSum c := by
  have key : ∀ (l : Block) (s : Entry), l.foldl eadd s = eadd s (l.foldl eadd (0,0)) := by
    intro l
    induction l with
    | nil => intro s; simp [eadd]
    | cons z l ih =>
      intro s
      simp only [List.foldl_cons]
      rw [ih (eadd s z), ih (eadd (0,0) z)]
      simp only [eadd, Prod.mk.injEq]; constructor <;> ring
  unfold blockSum
  induction h with
  | nil => rfl
  | cons z _ ih =>
    simp only [List.foldl_cons]; rw [key _ (eadd (0,0) z), key _ (eadd (0,0) z), ih]
  | swap z w l =>
    simp only [List.foldl_cons]
    congr 1
    simp only [eadd, Prod.mk.injEq]; constructor <;> ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem map_blockSum_perm {x y : Column} (h : List.Forall₂ (fun b c : Block => b.Perm c) x y) :
    x.map blockSum = y.map blockSum := by
  induction h with
  | nil => rfl
  | cons hbc _ ih => simp [blockSum_perm hbc, ih]

theorem vectorNorm_perm {x y : Column} (h : List.Forall₂ (fun b c : Block => b.Perm c) x y) :
    vectorNorm x = vectorNorm y := by
  unfold vectorNorm
  induction h with
  | nil => rfl
  | cons hbc _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, (hbc.map C3Shape4333.enorm).sum_eq]

theorem numerator_perm (P h : ℤ) (cs : List ℤ) {x y : Column}
    (hp : List.Forall₂ (fun b c : Block => b.Perm c) x y) :
    numerator P h cs x = numerator P h cs y := by
  unfold numerator
  rw [map_blockSum_perm hp, vectorNorm_perm hp]

theorem exactTest_perm (r : List ℕ) {x y : Column}
    (h : List.Forall₂ (fun b c : Block => b.Perm c) x y) : exactTest r x = exactTest r y := by
  unfold exactTest
  simp only [numerator_perm _ _ _ h]

theorem minusOneBlock_perm {b c : Block} (h : b.Perm c) : minusOneBlock b = minusOneBlock c := by
  unfold minusOneBlock
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
  exact ⟨fun H z hz => H z (h.mem_iff.mpr hz), fun H z hz => H z (h.mem_iff.mp hz)⟩

theorem twoBlock_perm {b c : Block} (h : b.Perm c) : twoBlock b = twoBlock c := by
  unfold twoBlock
  have h1 : b.isEmpty = c.isEmpty := by
    rw [Bool.eq_iff_iff]; simp only [List.isEmpty_iff]
    exact ⟨fun e => by subst e; exact h.symm.eq_nil, fun e => by subst e; exact h.eq_nil⟩
  have h2 : b.all (· == ((2:ℤ),(0:ℤ))) = c.all (· == ((2:ℤ),(0:ℤ))) := by
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact ⟨fun H z hz => H z (h.mem_iff.mpr hz), fun H z hz => H z (h.mem_iff.mp hz)⟩
  rw [h1, h2]

theorem all_block_perm {x y : Column}
    (h : List.Forall₂ (fun b c : Block => b.Perm c) x y) :
    x.all (fun b => minusOneBlock b || twoBlock b) =
      y.all (fun b => minusOneBlock b || twoBlock b) := by
  induction h with
  | nil => rfl
  | cons hbc _ ih => simp only [List.all_cons, ih, minusOneBlock_perm hbc, twoBlock_perm hbc]

theorem filter_twoBlock_perm {x y : Column}
    (h : List.Forall₂ (fun b c : Block => b.Perm c) x y) :
    (x.filter twoBlock).length = (y.filter twoBlock).length := by
  induction h with
  | nil => rfl
  | cons hbc _ ih =>
    rename_i b c l₁ l₂ _
    simp only [List.filter_cons, twoBlock_perm hbc]
    by_cases hc : twoBlock c = true
    · simp only [hc, ite_true, List.length_cons, ih]
    · simp only [hc, ite_false, ih, Bool.false_eq_true]

theorem blockCriterion_perm {x y : Column}
    (h : List.Forall₂ (fun b c : Block => b.Perm c) x y) : blockCriterion x = blockCriterion y := by
  unfold blockCriterion
  rw [all_block_perm h, filter_twoBlock_perm h]

/-- List-level composite of C3 + coverage for `[4,3,3,3]`: any column of the right shape over
`R` with norm within the cap that passes the exact test satisfies the block criterion.
(No matrix content; shows the compiled pieces compose without `lem:orbit`(1).) -/
theorem c3_list_level_4333 (x : Column)
    (hshape : List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x shape)
    (hR : ∀ b ∈ x, ∀ z ∈ b, inR z = true) (hnorm : vectorNorm x ≤ normCap shape)
    (htest : exactTest shape x = true) : blockCriterion x = true := by
  have hcap : 13 ≤ normCap shape := by rw [cap_eq]; decide
  obtain ⟨y, hy, hperm⟩ := exists_mem_representatives_perm shape (by decide) hcap x hshape hR hnorm
  have hpass : y ∈ passing shape := by
    unfold passing
    exact List.mem_filter.mpr ⟨hy, by rw [← exactTest_perm shape hperm]; exact htest⟩
  have := List.all_eq_true.mp passing_are_block y hpass
  rw [blockCriterion_perm hperm]; exact this

end ResearchMath.Det14.C3Bridge

#print axioms ResearchMath.Det14.C3Bridge.toC_emul
#print axioms ResearchMath.Det14.C3Bridge.toC_econj
#print axioms ResearchMath.Det14.C3Bridge.normSq_toC
#print axioms ResearchMath.Det14.C3Bridge.toC_injective
#print axioms ResearchMath.Det14.C3Bridge.inR_iff
#print axioms ResearchMath.Det14.C3Bridge.lt_iff_le_floor
#print axioms ResearchMath.Det14.C3Bridge.dvd_foldl_lcm
#print axioms ResearchMath.Det14.C3Bridge.exactTest_perm
#print axioms ResearchMath.Det14.C3Bridge.blockCriterion_perm
#print axioms ResearchMath.Det14.C3Bridge.c3_list_level_4333
