import Mathlib.Data.Int.Init

/-!
# DET14 Computation C1: computable definitions

Manuscript `det14-1133881d.tex`, formula (eq:detB) and Computation C1.

For a partition `r = (r_1, …, r_s)` of `m`, put `d_i = 12 + 3 r_i`. Then
`d(r) = det B(r) = 12^(m-s) * (∏ d_i - ∑_i r_i * ∏_{j ≠ i} d_j)`.

`blockDet` computes this integer by a single right fold carrying the pair
`(P, S) = (∏ d_i, ∑_i r_i ∏_{j≠i} d_j)`: prepending a part `x` with `d = 12 + 3x`
sends `(P, S)` to `(P * d, S * d + x * P)`.

`parts m` lists every nonincreasing list of positive naturals with sum `m`,
each exactly once (proved in `C1Coverage.lean`).

`bmax m` is the maximum of `blockDet` over `parts m`. Since `parts 0 = [[]]`,
`bmax 0 = blockDet [] = 12^0 * (1 - 0) = 1`: the empty product is `1`, the
empty sum is `0`, matching the manuscript's convention `b_0 = 1 = det` of the
empty (0×0) matrix. No separate case is needed.
-/

namespace ResearchMath.Det14.C1

/-- The pair `(∏ d_i, ∑_i r_i ∏_{j≠i} d_j)` with `d_i = 12 + 3 r_i`. -/
def blockPS : List ℕ → ℤ × ℤ
  | [] => (1, 0)
  | x :: xs =>
    let ps := blockPS xs
    (ps.1 * (12 + 3 * (x : ℤ)), ps.2 * (12 + 3 * (x : ℤ)) + (x : ℤ) * ps.1)

/-- Integer form of (eq:detB):
`d(r) = 12^(m-s) * (∏ d_i - ∑_i r_i ∏_{j≠i} d_j)` with `m = r.sum`, `s = r.length`. -/
def blockDet (r : List ℕ) : ℤ :=
  12 ^ (r.sum - r.length) * ((blockPS r).1 - (blockPS r).2)

/-- `partsAux fuel k m`: all nonincreasing lists of positive naturals, every
entry `≤ k`, with sum `m` (correct whenever `m ≤ fuel`). The first entry `a`
runs over `1, …, min k m`; the tail is a partition of `m - a` with parts `≤ a`. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, m => if m = 0 then [[]] else []
  | fuel + 1, k, m =>
    if m = 0 then [[]]
    else (List.range' 1 (min k m)).flatMap
      (fun a => (partsAux fuel a (m - a)).map (a :: ·))

/-- All partitions of `m`, as nonincreasing lists of positive parts. -/
def parts (m : ℕ) : List (List ℕ) := partsAux m m m

/-- `b_m`: the maximum of `blockDet` over `parts m`. (`parts m` is never empty;
the `[]` branch is unreachable and only makes the function total.) -/
def bmax (m : ℕ) : ℤ :=
  match (parts m).map blockDet with
  | [] => 1
  | x :: xs => xs.foldl max x

end ResearchMath.Det14.C1
