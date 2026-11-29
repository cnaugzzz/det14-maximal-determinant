import Mathlib
import ResearchMath.Problems.Det14.C1Defs

/-!
# DET14 Computation C1: enumeration coverage

General correctness of `parts` (for every `m`, not only `m ≤ 13`):
* `mem_parts`  : `l ∈ parts m ↔ l` is nonincreasing, has positive entries and sums to `m`;
* `parts_nodup`: each such list occurs exactly once;
* `partsEquiv` / `parts_length_eq_card`: bijection with mathlib's `Nat.Partition m`;
* `blockDet_le_bmax`, `bmax_mem`: `bmax m` is the maximum of `blockDet` over `parts m`.
-/

namespace ResearchMath.Det14.C1

/-- The specification of `partsAux fuel k m`. -/
def PartSpec (k m : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ (∀ x ∈ l, x ≤ k) ∧ l.sum = m

lemma eq_nil_of_sum_zero {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hs : l.sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have := hpos x (by simp)
    simp at hs
    omega

lemma mem_partsAux_zero_target (fuel k : ℕ) (l : List ℕ) :
    l ∈ partsAux fuel k 0 ↔ PartSpec k 0 l := by
  have h : partsAux fuel k 0 = [[]] := by cases fuel <;> simp [partsAux]
  rw [h, List.mem_singleton]
  constructor
  · rintro rfl; simp [PartSpec]
  · rintro ⟨-, hpos, -, hs⟩; exact eq_nil_of_sum_zero hpos hs

theorem mem_partsAux (fuel : ℕ) :
    ∀ (k m : ℕ) (l : List ℕ), m ≤ fuel → (l ∈ partsAux fuel k m ↔ PartSpec k m l) := by
  induction fuel with
  | zero =>
    intro k m l hm
    obtain rfl : m = 0 := by omega
    exact mem_partsAux_zero_target 0 k l
  | succ fuel ih =>
    intro k m l hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact mem_partsAux_zero_target (fuel + 1) k l
    have hm0' : m ≠ 0 := by omega
    simp only [partsAux, hm0', ite_false, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, t, ht, rfl⟩
      have hak : a ≤ k := by omega
      have ham : a ≤ m := by omega
      obtain ⟨hpw, hpos, hle, hsum⟩ := (ih a (m - a) t (by omega)).mp ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact List.pairwise_cons.mpr ⟨fun x hx => hle x hx, hpw⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hpos x hx
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hak
        · exact (hle x hx).trans hak
      · simp [hsum]; omega
    · rintro ⟨hpw, hpos, hle, hsum⟩
      cases l with
      | nil => simp at hsum; omega
      | cons a t =>
        have ha0 : 0 < a := hpos a (by simp)
        have hak : a ≤ k := hle a (by simp)
        simp only [List.sum_cons] at hsum
        have ham : a ≤ m := by omega
        obtain ⟨hat, hpwt⟩ := List.pairwise_cons.mp hpw
        refine ⟨a, ⟨ha0, by omega⟩, t, ?_, rfl⟩
        refine (ih a (m - a) t (by omega)).mpr ⟨hpwt, ?_, ?_, by omega⟩
        · exact fun x hx => hpos x (List.mem_cons_of_mem a hx)
        · exact fun x hx => hat x hx

/-- **Coverage.** `parts m` consists exactly of the nonincreasing lists of
positive naturals with sum `m`. -/
theorem mem_parts (m : ℕ) (l : List ℕ) :
    l ∈ parts m ↔ (l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = m) := by
  rw [parts, mem_partsAux m m m l le_rfl]
  constructor
  · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨h1, h2, fun x hx => h4 ▸ List.le_sum_of_mem hx, h4⟩

theorem partsAux_nodup (fuel : ℕ) : ∀ (k m : ℕ), (partsAux fuel k m).Nodup := by
  induction fuel with
  | zero =>
    intro k m
    unfold partsAux
    split_ifs <;> simp
  | succ fuel ih =>
    intro k m
    unfold partsAux
    split_ifs
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun a _ => (ih a (m - a)).map List.cons_injective, ?_⟩
      refine (List.nodup_range' (s := 1) (n := min k m)).imp ?_
      intro a b hab x hxa hxb
      simp only [List.mem_map] at hxa hxb
      obtain ⟨t, -, rfl⟩ := hxa
      obtain ⟨u, -, hu⟩ := hxb
      exact hab (List.cons.inj hu).1.symm

/-- **Uniqueness.** Each partition occurs exactly once in `parts m`. -/
theorem parts_nodup (m : ℕ) : (parts m).Nodup := partsAux_nodup m m m

/-! ### Relation with mathlib's `Nat.Partition` -/

/-- A list in `parts m` gives a `Nat.Partition m`. -/
def toPartition {m : ℕ} (l : {l // l ∈ parts m}) : Nat.Partition m where
  parts := (l.1 : Multiset ℕ)
  parts_pos := fun {i} hi => ((mem_parts m l.1).mp l.2).2.1 i (by simpa using hi)
  parts_sum := by simpa using ((mem_parts m l.1).mp l.2).2.2

/-- A `Nat.Partition m`, sorted nonincreasingly, lies in `parts m`. -/
def ofPartition {m : ℕ} (p : Nat.Partition m) : {l // l ∈ parts m} :=
  ⟨p.parts.sort (· ≥ ·), by
    refine (mem_parts m _).mpr ⟨Multiset.pairwise_sort _ _, ?_, ?_⟩
    · intro x hx
      exact p.parts_pos ((Multiset.mem_sort _).mp hx)
    · rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]⟩

/-- `parts m` is in bijection with `Nat.Partition m`. -/
def partsEquiv (m : ℕ) : {l // l ∈ parts m} ≃ Nat.Partition m where
  toFun := toPartition
  invFun := ofPartition
  left_inv := by
    rintro ⟨l, hl⟩
    apply Subtype.ext
    simp only [ofPartition, toPartition]
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ _)
      ((mem_parts m l).mp hl).1
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  right_inv := by
    intro p
    apply Nat.Partition.ext
    simp [ofPartition, toPartition, Multiset.sort_eq]

/-- The number of lists in `parts m` is the number of partitions of `m`. -/
theorem parts_length_eq_card (m : ℕ) :
    (parts m).length = Fintype.card (Nat.Partition m) := by
  rw [← Fintype.card_congr (partsEquiv m),
    Fintype.card_of_subtype (parts m).toFinset (fun _ => List.mem_toFinset),
    List.toFinset_card_of_nodup (parts_nodup m)]

/-! ### `bmax` is the maximum over `parts m` -/

theorem parts_ne_nil (m : ℕ) : parts m ≠ [] := by
  have : (List.replicate m 1) ∈ parts m := by
    rw [mem_parts]
    refine ⟨?_, ?_, by simp⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x hx; rw [(List.eq_of_mem_replicate hx)]; exact Nat.one_pos
  intro h; rw [h] at this; simp at this

lemma foldl_max_ge (xs : List ℤ) (x : ℤ) : x ≤ xs.foldl max x ∧ ∀ y ∈ xs, y ≤ xs.foldl max x := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max x z)
    exact ⟨(le_max_left x z).trans h1, (le_max_right x z).trans h1, h2⟩

lemma foldl_max_mem (xs : List ℤ) (x : ℤ) : xs.foldl max x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp (ih (max x z)) with h | h
    · rw [h]; rcases max_choice x z with h' | h' <;> simp [h']
    · simp [h]

/-- `bmax m` is an upper bound of `blockDet` on `parts m`. -/
theorem blockDet_le_bmax (m : ℕ) : ∀ r ∈ parts m, blockDet r ≤ bmax m := by
  intro r hr
  have hmem : blockDet r ∈ (parts m).map blockDet := List.mem_map_of_mem hr
  unfold bmax
  revert hmem
  generalize (parts m).map blockDet = ys
  cases ys with
  | nil => simp
  | cons x xs =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact (foldl_max_ge xs x).1
    · exact (foldl_max_ge xs x).2 _ h

/-- `bmax m` is attained by some partition of `m`. -/
theorem bmax_mem (m : ℕ) : ∃ r ∈ parts m, blockDet r = bmax m := by
  have hne : (parts m).map blockDet ≠ [] := by simpa using parts_ne_nil m
  have key : bmax m ∈ (parts m).map blockDet := by
    unfold bmax
    revert hne
    generalize (parts m).map blockDet = ys
    cases ys with
    | nil => simp
    | cons x xs => intro _; exact foldl_max_mem xs x
  simpa using key

end ResearchMath.Det14.C1

#print axioms ResearchMath.Det14.C1.mem_partsAux
#print axioms ResearchMath.Det14.C1.mem_parts
#print axioms ResearchMath.Det14.C1.parts_nodup
#print axioms ResearchMath.Det14.C1.partsEquiv
#print axioms ResearchMath.Det14.C1.parts_length_eq_card
#print axioms ResearchMath.Det14.C1.parts_ne_nil
#print axioms ResearchMath.Det14.C1.blockDet_le_bmax
#print axioms ResearchMath.Det14.C1.bmax_mem
