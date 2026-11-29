import ResearchMath.Problems.Det14.C1Defs

/-!
# DET14 Computation C1: finite evaluation (kernel-checked, no compiler-trusted evaluation)

Every statement here is about the concrete lists `parts m`, `m ≤ 13`, and is
closed by `decide_cbv` (call-by-value normalisation of `decide p` to `true`;
standard axioms only). That `parts m` really is the set of all partitions of
`m` is proved separately in `C1Coverage.lean`.
-/

namespace ResearchMath.Det14.C1

/-- (a) There are 101 partitions of 13. -/
theorem parts13_length : (parts 13).length = 101 := by decide_cbv

/-- (b) `[4,3,3,3]` is a partition of 13 ... -/
theorem mem_parts13_4333 : [4, 3, 3, 3] ∈ parts 13 := by decide_cbv

/-- (b) ... and `d(4,3,3,3) = 464194479587328`. -/
theorem blockDet_4333 : blockDet [4, 3, 3, 3] = 464194479587328 := by decide_cbv

/-! For (c) and the second half of (d), `decide_cbv` on the `∀ x ∈ l, …` form
times out (200000 heartbeats, in `whnf` while unfolding the `List.decidableBAll`
instance). It succeeds on the equivalent `List.all … = true` form; the
propositional statement is then recovered with `List.all_eq_true`. -/

theorem blockDet_le_parts13_bool :
    (parts 13).all (fun r => decide (blockDet r ≤ 464194479587328)) = true := by
  decide_cbv

/-- (c) Every partition of 13 has `d(r) ≤ 464194479587328`. -/
theorem blockDet_le_parts13 :
    ∀ r ∈ parts 13, blockDet r ≤ 464194479587328 := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp blockDet_le_parts13_bool r hr)

theorem blockDet_eq_parts13_bool :
    (parts 13).all
      (fun r => decide (blockDet r = 464194479587328 → r = [4, 3, 3, 3])) = true := by
  decide_cbv

/-- (c) The maximum is attained only at `[4,3,3,3]`. -/
theorem blockDet_eq_parts13 :
    ∀ r ∈ parts 13, blockDet r = 464194479587328 → r = [4, 3, 3, 3] := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp blockDet_eq_parts13_bool r hr)

/-- (d) The values `b_0, …, b_13` (with `b_0 = 1`). -/
theorem bmax_values :
    (List.range 14).map bmax =
      [1, 14, 195, 2700, 37125, 506250, 6834375, 91125000, 1209323520, 15963070464,
        209938563072, 2749517955072, 35838544379904, 464194479587328] := by decide_cbv

/-- (d) `b_m > 12 b_{m-1}` for `1 ≤ m ≤ 13`. -/
theorem bmax_gt_twelve_mul_bool :
    (List.range' 1 13).all (fun m => decide (12 * bmax (m - 1) < bmax m)) = true := by
  decide_cbv

theorem bmax_gt_twelve_mul (m : ℕ) (h1 : 1 ≤ m) (h13 : m ≤ 13) :
    12 * bmax (m - 1) < bmax m :=
  of_decide_eq_true (List.all_eq_true.mp bmax_gt_twelve_mul_bool m
    (List.mem_range'_1.mpr ⟨h1, by omega⟩))

/-- (d) Pointwise form of the values: `bmax m = b_m` for `1 ≤ m ≤ 13`, where
`b` is the manuscript list `b_1, …, b_13` (0-indexed, so `b_m = bList[m-1]`). -/
def bList : List ℤ :=
  [14, 195, 2700, 37125, 506250, 6834375, 91125000, 1209323520, 15963070464,
    209938563072, 2749517955072, 35838544379904, 464194479587328]

theorem bmax_eq_bList : (List.range' 1 13).map bmax = bList := by decide_cbv

theorem bmax_zero : bmax 0 = 1 := by decide_cbv

theorem bmax_thirteen : bmax 13 = 464194479587328 := by decide_cbv

end ResearchMath.Det14.C1

#print axioms ResearchMath.Det14.C1.parts13_length
#print axioms ResearchMath.Det14.C1.mem_parts13_4333
#print axioms ResearchMath.Det14.C1.blockDet_4333
#print axioms ResearchMath.Det14.C1.blockDet_le_parts13_bool
#print axioms ResearchMath.Det14.C1.blockDet_le_parts13
#print axioms ResearchMath.Det14.C1.blockDet_eq_parts13_bool
#print axioms ResearchMath.Det14.C1.blockDet_eq_parts13
#print axioms ResearchMath.Det14.C1.bmax_values
#print axioms ResearchMath.Det14.C1.bmax_gt_twelve_mul_bool
#print axioms ResearchMath.Det14.C1.bmax_gt_twelve_mul
#print axioms ResearchMath.Det14.C1.bmax_eq_bList
#print axioms ResearchMath.Det14.C1.bmax_zero
#print axioms ResearchMath.Det14.C1.bmax_thirteen
