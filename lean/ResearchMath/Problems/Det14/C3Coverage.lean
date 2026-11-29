import Mathlib
import ResearchMath.Problems.Det14.C3Shape4333

/-!
# DET14 C3: generator membership and pruning soundness (manuscript `prop:coverage`)

Statements about the executable C3 definitions in `C3Shape4333.lean`, for every shape `r`
with 13 entries (not only `[4,3,3,3]`). `idx z` is the position of `z` in the scan order.
-/

namespace ResearchMath.Det14.C3Shape4333

private def scanInterval (d : ℕ) : List ℤ :=
  (List.range (2 * d + 1)).map (fun n => (n : ℤ) - (d : ℤ))

private lemma scanInterval_eq (d : ℕ) : scanInterval d =
    (List.range (2*d+1)).map (fun (n : ℕ) => (n : ℤ) - (d : ℤ)) := by
  unfold scanInterval
  generalize List.range (2*d+1) = l
  induction l with
  | nil => rfl
  | cons n l ih => change ((n : ℤ) - d) :: _ = _ :: _; exact congrArg _ ih

private lemma mem_scanInterval {d : ℕ} {a : ℤ} (h : a.natAbs ≤ d) :
    a ∈ scanInterval d := by
  have ha := Int.natAbs_eq a
  rw [scanInterval_eq]
  apply List.mem_map.mpr
  refine ⟨(a + d).toNat, ?_, ?_⟩
  · apply List.mem_range.mpr; omega
  · omega

private lemma coord_bound {v k : ℤ} (h : v * v ≤ 2 * k) :
    v.natAbs ≤ Nat.sqrt (2 * k).toNat := by
  apply Nat.le_sqrt.mpr
  have hsq : (v.natAbs : ℤ) * (v.natAbs : ℤ) = v * v := by
    rw [Int.natCast_natAbs, ← abs_mul, abs_of_nonneg (mul_self_nonneg v)]
  exact_mod_cast (show (v.natAbs : ℤ) * (v.natAbs : ℤ) ≤ ((2*k).toNat : ℤ) by omega)

/-- Scan correctness: the candidate list is exactly the elements of `R` of norm `≤ k`. -/
theorem mem_candidateEntries (k : ℤ) (z : Entry) :
    z ∈ candidateEntries k ↔ inR z = true ∧ enorm z ≤ k := by
  rcases z with ⟨a,b⟩
  let s := scanInterval (Nat.sqrt (2*k).toNat)
  change (a,b) ∈ (s.flatMap fun u => s.map fun v => (u,v)).filter _ ↔ _
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hn : a*a-a*b+b*b ≤ k := h.2
  refine List.mem_flatMap.mpr ⟨a, mem_scanInterval (coord_bound ?_),
    List.mem_map.mpr ⟨b, mem_scanInterval (coord_bound ?_), rfl⟩⟩
  all_goals nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]

theorem candidateEntries_nodup (k : ℤ) : (candidateEntries k).Nodup := by
  let d := Nat.sqrt (2*k).toNat
  have hs : (scanInterval d).Nodup := by
    rw [scanInterval_eq]
    apply List.Nodup.map _ List.nodup_range
    intro i j e
    dsimp at e
    omega
  exact (hs.product hs).filter _

/-- A column for shape `r` whose entries lie in `alphabet`, nondecreasing within each block
in the alphabet's order, with total norm at most `cap`. -/
def Admissible (alphabet : List Entry) (r : List ℕ) (cap : ℤ) (x : Column) : Prop :=
  List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r ∧
  (∀ b ∈ x, ∀ z ∈ b, z ∈ alphabet) ∧
  (∀ b ∈ x, b.Pairwise (fun z w => alphabet.idxOf z ≤ alphabet.idxOf w)) ∧
  vectorNorm x ≤ cap

private def weight (z : Entry) : ℕ := (enorm z).toNat - 1
private def blockCost (b : Block) : ℕ := (b.map weight).sum
private def colCost (x : Column) : ℕ := (x.map blockCost).sum

private lemma weighted_drop {A : List Entry} (hA : A.Nodup) (lo : ℕ)
    (z : Entry) (w i : ℕ) :
    ((z,w),i) ∈ (weightedEntries A).drop lo ↔
      z ∈ A ∧ w = weight z ∧ i = A.idxOf z ∧ lo ≤ i := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, e⟩
    simp only [weightedEntries, List.length_zipIdx, List.length_map] at hj
    have hj' : lo+j < A.length := by omega
    have he : ((A[lo+j], weight A[lo+j]), lo+j) = ((z,w),i) := by
      simpa [weightedEntries, weight] using e
    rcases he with ⟨⟩
    exact ⟨List.getElem_mem hj', rfl, (hA.idxOf_getElem _ hj').symm, by omega⟩
  · rintro ⟨hz, rfl, rfl, hlo⟩
    have hi := List.idxOf_lt_length_iff.mpr hz
    refine ⟨A.idxOf z - lo, by simp [weightedEntries]; omega, ?_⟩
    have he : lo + (A.idxOf z - lo) = A.idxOf z := by omega
    simp [weightedEntries, weight, he, List.getElem_idxOf hi]

/-- The inductive invariant maintains the lower index for the next entry. -/
private def OrderedFrom (A : List Entry) (lo : ℕ) : Block → Prop
  | [] => True
  | z :: b => z ∈ A ∧ lo ≤ A.idxOf z ∧ OrderedFrom A (A.idxOf z) b

private lemma orderedFrom_iff (A : List Entry) (lo : ℕ) (b : Block) :
    OrderedFrom A lo b ↔ (∀ z ∈ b, z ∈ A) ∧
      b.Pairwise (fun z w => A.idxOf z ≤ A.idxOf w) ∧ (∀ z ∈ b, lo ≤ A.idxOf z) := by
  induction b generalizing lo with
  | nil => simp [OrderedFrom]
  | cons z b ih =>
    simp only [OrderedFrom, ih, List.forall_mem_cons, List.pairwise_cons]
    constructor
    · rintro ⟨hz, hl, hA, hs, hb⟩
      exact ⟨⟨hz,hA⟩, ⟨hb,hs⟩, hl, fun w hw => hl.trans (hb w hw)⟩
    · rintro ⟨⟨hz,hA⟩, ⟨hb,hs⟩, hl, _⟩
      exact ⟨hz,hl,hA,hs,hb⟩

private lemma block_spec {A : List Entry} (hA : A.Nodup) (n budget lo : ℕ)
    (b : Block) (cost : ℕ) :
    (b,cost) ∈ blockChoices (weightedEntries A) n budget lo ↔
      b.length = n ∧ OrderedFrom A lo b ∧ cost = blockCost b ∧ cost ≤ budget := by
  induction n generalizing budget lo b cost with
  | zero => cases b <;> simp [blockChoices, OrderedFrom, blockCost]; omega
  | succ n ih =>
    rw [blockChoices, List.mem_flatMap]
    constructor
    · rintro ⟨⟨⟨z,w⟩,i⟩, hm, ht⟩
      obtain ⟨hz,rfl,rfl,hlo⟩ := (weighted_drop hA lo z w i).mp hm
      dsimp only at ht
      split at ht
      next hw =>
        obtain ⟨⟨t,c⟩, hrec, he⟩ := List.mem_map.mp ht
        cases he
        obtain ⟨hn,ho,rfl,hc⟩ := (ih _ _ _ _).mp hrec
        exact ⟨by simp [hn], ⟨hz,hlo,ho⟩, by simp [blockCost], by omega⟩
      next => simp at ht
    · rintro ⟨hn,ho,rfl,hc⟩
      cases b with
      | nil => simp at hn
      | cons z b =>
        obtain ⟨hz,hlo,ht⟩ := ho
        have he : blockCost (z::b) = weight z + blockCost b := by simp [blockCost]
        rw [he] at hc
        have hw : weight z ≤ budget := by omega
        refine ⟨((z,weight z),A.idxOf z), (weighted_drop hA _ _ _ _).mpr ⟨hz,rfl,rfl,hlo⟩, ?_⟩
        simp only [hw, ↓reduceIte]
        refine List.mem_map.mpr ⟨(b,blockCost b), (ih _ _ _ _).mpr ?_, ?_⟩
        · exact ⟨by simpa using hn, ht, rfl, by omega⟩
        · simp [he]

private lemma combine_spec {A : List Entry} (hA : A.Nodup) (r : List ℕ)
    (full left : ℕ) (hl : left ≤ full) (x : Column) :
    x ∈ combineBlocks (r.map fun n => blockChoices (weightedEntries A) n full 0) left ↔
      List.Forall₂ (fun (b : Block) n => b.length = n) x r ∧
      (∀ b ∈ x, OrderedFrom A 0 b) ∧ colCost x ≤ left := by
  induction r generalizing left x with
  | nil => cases x <;> simp [combineBlocks, colCost]
  | cons n r ih =>
    rw [List.map_cons, combineBlocks, List.mem_flatMap]
    constructor
    · rintro ⟨⟨b,c⟩, hchoice, hm⟩
      obtain ⟨hn,ho,rfl,_⟩ := (block_spec hA _ _ _ _ _).mp hchoice
      dsimp only at hm
      split at hm
      next hc =>
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hs,hor,hct⟩ := (ih _ (by omega) _).mp ht
        exact ⟨.cons hn hs, List.forall_mem_cons.mpr ⟨ho,hor⟩,
          by change blockCost b + colCost t ≤ left; omega⟩
      next => simp at hm
    · rintro ⟨hs,ho,hc⟩
      cases hs with
      | cons hn htail =>
        rename_i b t
        obtain ⟨hob,hot⟩ := List.forall_mem_cons.mp ho
        change blockCost b + colCost t ≤ left at hc
        have hb : blockCost b ≤ left := by omega
        refine ⟨(b,blockCost b), (block_spec hA _ _ _ _ _).mpr ⟨hn,hob,rfl,hb.trans hl⟩, ?_⟩
        simp only [hb, ↓reduceIte]
        exact List.mem_map.mpr ⟨t, (ih _ (by omega) _).mpr ⟨htail,hot,by omega⟩, rfl⟩

private lemma weight_eq {z : Entry} (h : inR z = true) :
    (weight z : ℤ) + 1 = enorm z := by
  rcases z with ⟨a,b⟩
  have ha : a % 3 = 2 := (show a % 3 = 2 ∧ b % 3 = 0 by simpa [inR] using h).1
  have hn : 1 ≤ enorm (a,b) := by
    change 1 ≤ a*a-a*b+b*b
    have hsq : 0 < a*a := mul_self_pos.mpr (by omega)
    nlinarith [sq_nonneg (a-b), sq_nonneg b]
  unfold weight
  omega

private lemma block_norm_eq (b : Block) (h : ∀ z ∈ b, inR z = true) :
    (b.map enorm).sum = (b.length : ℤ) + blockCost b := by
  induction b with
  | nil => simp [blockCost]
  | cons z b ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp h
    have he := weight_eq hz
    have hb := ih ht
    change enorm z + (b.map enorm).sum = ((b.length + 1 : ℕ) : ℤ) + ((weight z + blockCost b : ℕ) : ℤ)
    omega

private lemma col_norm_eq {r : List ℕ} {x : Column}
    (hs : List.Forall₂ (fun (b : Block) n => b.length = n) x r)
    (h : ∀ b ∈ x, ∀ z ∈ b, inR z = true) : vectorNorm x = (r.sum : ℤ) + colCost x := by
  induction hs with
  | nil => simp [vectorNorm, colCost]
  | @cons b n t r hb _ ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp h
    have he := block_norm_eq b hz
    have hf := ih ht
    change (b.map enorm).sum + vectorNorm t = ((n + r.sum : ℕ) : ℤ) + ((blockCost b + colCost t : ℕ) : ℤ)
    omega

/-- Generator membership and pruning soundness: `representatives r` lists exactly the
admissible columns (no admissible column is pruned, and nothing else is produced). -/
theorem mem_representatives (r : List ℕ) (hr : r.sum = 13) (hcap : 13 ≤ normCap r)
    (x : Column) :
    x ∈ representatives r ↔
      Admissible (candidateEntries (normCap r - 12)) r (normCap r) x := by
  let A := candidateEntries (normCap r - 12)
  let budget := (normCap r - 13).toNat
  change x ∈ combineBlocks (r.map fun n => blockChoices (weightedEntries A) n budget 0) budget ↔ _
  rw [combine_spec (candidateEntries_nodup _) _ _ _ (le_refl _)]
  have norm_iff (hs : List.Forall₂ (fun (b : Block) n => b.length = n) x r)
      (ha : ∀ b ∈ x, ∀ z ∈ b, z ∈ A) : colCost x ≤ budget ↔ vectorNorm x ≤ normCap r := by
    have he := col_norm_eq hs (fun b hb z hz => ((mem_candidateEntries _ _).mp (ha b hb z hz)).1)
    dsimp only [budget]
    omega
  constructor
  · rintro ⟨hs,ho,hc⟩
    have he b hb := (orderedFrom_iff A 0 b).mp (ho b hb)
    have ha b hb := (he b hb).1
    exact ⟨hs,ha,fun b hb => (he b hb).2.1,(norm_iff hs ha).mp hc⟩
  · rintro ⟨hs,ha,ho,hn⟩
    exact ⟨hs,fun b hb => (orderedFrom_iff A 0 b).mpr ⟨ha b hb,ho b hb,fun _ _ => Nat.zero_le _⟩,
      (norm_iff hs ha).mpr hn⟩

/-- Orbit representatives exist: sorting inside each block. Every column of the right shape
with entries in `R`, norm `≤ normCap r`, has a block-wise permutation in `representatives r`. -/
theorem exists_mem_representatives_perm (r : List ℕ) (hr : r.sum = 13)
    (hcap : 13 ≤ normCap r) (x : Column)
    (hshape : List.Forall₂ (fun (b : Block) (n : ℕ) => b.length = n) x r)
    (hR : ∀ b ∈ x, ∀ z ∈ b, inR z = true) (hnorm : vectorNorm x ≤ normCap r) :
    ∃ y ∈ representatives r, List.Forall₂ (fun (b c : Block) => b.Perm c) x y := by
  let A := candidateEntries (normCap r - 12)
  let cmp (z w : Entry) := decide (A.idxOf z ≤ A.idxOf w)
  let sortB (b : Block) := b.mergeSort cmp
  have hp (b : Block) : (sortB b).Perm b := List.mergeSort_perm b cmp
  have he := col_norm_eq hshape hR
  have ha (b) (hb : b ∈ x) (z) (hz : z ∈ b) : z ∈ A := by
    apply (mem_candidateEntries _ _).mpr
    refine ⟨hR b hb z hz, ?_⟩
    have h1 : weight z ≤ blockCost b := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem hz)
    have h2 : blockCost b ≤ colCost x := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem hb)
    have h3 := weight_eq (hR b hb z hz)
    omega
  refine ⟨x.map sortB, (mem_representatives r hr hcap _).mpr ?_, ?_⟩
  · refine ⟨List.forall₂_map_left_iff.mpr (hshape.imp fun b n hn => (hp b).length_eq.trans hn), ?_, ?_, ?_⟩
    · intro b hb z hz
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact ha c hc z ((hp c).mem_iff.mp hz)
    · intro b hb
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      have ht (z w v : Entry) : cmp z w = true → cmp w v = true → cmp z v = true := by
        simp only [cmp, decide_eq_true_eq]; exact Nat.le_trans
      have htot (z w : Entry) : (cmp z w || cmp w z) = true := by simp [cmp, le_total]
      simpa [sortB,cmp] using List.pairwise_mergeSort ht htot c
    · suffices vectorNorm (x.map sortB) = vectorNorm x by omega
      unfold vectorNorm
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun b _ => ((hp b).map enorm).sum_eq))
  · exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun b _ => (hp b).symm)

end ResearchMath.Det14.C3Shape4333

#print axioms ResearchMath.Det14.C3Shape4333.mem_candidateEntries
#print axioms ResearchMath.Det14.C3Shape4333.candidateEntries_nodup
#print axioms ResearchMath.Det14.C3Shape4333.mem_representatives
#print axioms ResearchMath.Det14.C3Shape4333.exists_mem_representatives_perm
