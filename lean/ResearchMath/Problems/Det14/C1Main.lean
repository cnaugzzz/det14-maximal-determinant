import ResearchMath.Problems.Det14.C1Eval
import ResearchMath.Problems.Det14.C1Coverage

/-!
# DET14 Computation C1: statement over all partitions of 13

Combines the finite evaluation (`C1Eval`) with enumeration coverage
(`C1Coverage`): the bound and its unique maximiser hold for every
nonincreasing list of positive naturals summing to 13, i.e. for every
partition of 13 (also phrased with mathlib's `Nat.Partition 13`).
-/

namespace ResearchMath.Det14.C1

theorem c1_order13 (r : List ℕ) (hs : r.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ r, 0 < x)
    (hsum : r.sum = 13) :
    blockDet r ≤ 464194479587328 ∧ (blockDet r = 464194479587328 → r = [4, 3, 3, 3]) := by
  have hr : r ∈ parts 13 := (mem_parts 13 r).mpr ⟨hs, hpos, hsum⟩
  exact ⟨blockDet_le_parts13 r hr, blockDet_eq_parts13 r hr⟩

/-- The same, for mathlib partitions: `blockDet` of the nonincreasingly sorted parts. -/
theorem c1_order13_partition (p : Nat.Partition 13) :
    blockDet (p.parts.sort (· ≥ ·)) ≤ 464194479587328 ∧
      (blockDet (p.parts.sort (· ≥ ·)) = 464194479587328 → p.parts = {4, 3, 3, 3}) := by
  have hr := (ofPartition p).2
  refine ⟨blockDet_le_parts13 _ hr, fun h => ?_⟩
  have h' := blockDet_eq_parts13 _ hr h
  rw [← Multiset.sort_eq p.parts (· ≥ ·)]
  simp only [ofPartition] at h'
  rw [h']
  rfl

/-- There are exactly 101 partitions of 13 (mathlib count). -/
theorem card_partition_13 : Fintype.card (Nat.Partition 13) = 101 := by
  rw [← parts_length_eq_card]; exact parts13_length

end ResearchMath.Det14.C1

#print axioms ResearchMath.Det14.C1.c1_order13
#print axioms ResearchMath.Det14.C1.c1_order13_partition
#print axioms ResearchMath.Det14.C1.card_partition_13
