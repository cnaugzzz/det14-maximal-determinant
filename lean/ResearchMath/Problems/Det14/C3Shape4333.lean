import ResearchMath.Problems.Det14.C1Coverage

/-!
DET14 Computation C3: finite evaluation for `r = [4,3,3,3]` only.
This file does not prove enumeration coverage or the matrix-to-integer formula.
-/

namespace ResearchMath.Det14.C3Shape4333

/-- `(a,b)` stands for `a + bω`, where `ω² + ω + 1 = 0`. -/
abbrev Entry := ℤ × ℤ
abbrev Block := List Entry
abbrev Column := List Block

def enorm (z : Entry) : ℤ := z.1 * z.1 - z.1 * z.2 + z.2 * z.2
def inR (z : Entry) : Bool := z.1 % 3 == 2 && z.2 % 3 == 0
def econj (z : Entry) : Entry := (z.1 - z.2, -z.2)
def emul (z w : Entry) : Entry :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def eadd (z w : Entry) : Entry := (z.1 + w.1, z.2 + w.2)
def escale (k : ℤ) (z : Entry) : Entry := (k * z.1, k * z.2)

def shape : List ℕ := [4,3,3,3]
def L : ℤ := 223 * (2 ^ 24 * 3 ^ 13)
def blockD (r : ℕ) : ℕ := 12 + 3 * r

def normCap (r : List ℕ) : ℤ :=
  let t : ℤ := (r.map blockD).foldl max 0
  let detH := C1.blockDet r
  (t * (14 * detH - L) - 1) / detH

/-- The scan order is lexicographic, with both coordinates increasing. -/
def candidateEntries (entryCap : ℤ) : List Entry :=
  let bnd := Nat.sqrt (2 * entryCap).toNat
  let interval := (List.range (2 * bnd + 1)).map (fun n => (n : ℤ) - (bnd : ℤ))
  (interval.flatMap fun a => interval.map fun b => (a,b)).filter
    (fun z => inR z && decide (enorm z ≤ entryCap))

/-- Cache each entry's norm cost beyond the mandatory unit norm. The list index
implements the fixed order of `candidateEntries`. -/
def weightedEntries (a : List Entry) : List ((Entry × ℕ) × ℕ) :=
  (a.map fun z => (z, (enorm z).toNat - 1)).zipIdx

/-- Build a sorted block without exceeding the excess-norm budget. `lo` is the
least permitted entry index; carrying it forward allows repeated entries. -/
def blockChoices (alphabet : List ((Entry × ℕ) × ℕ)) :
    ℕ → ℕ → ℕ → List (Block × ℕ)
  | 0, _, _ => [([], 0)]
  | n+1, budget, lo => (alphabet.drop lo).flatMap fun ((z, w), i) =>
      if w ≤ budget then
        (blockChoices alphabet n (budget - w) i).map fun (b, cost) => (z :: b, w + cost)
      else []

/-- Combine the precomputed blocks under a shared excess-norm budget. -/
def combineBlocks : List (List (Block × ℕ)) → ℕ → List Column
  | [], _ => [[]]
  | choices :: rest, budget => choices.flatMap fun (block, cost) =>
      if cost ≤ budget then
        (combineBlocks rest (budget - cost)).map (block :: ·)
      else []

/-- Shape of size thirteen, with `C-13` excess norm and `C-12` entry cap. -/
def representatives (r : List ℕ) : List Column :=
  let cap := normCap r
  let budget := (cap - 13).toNat
  let alphabet := weightedEntries (candidateEntries (cap - 12))
  combineBlocks (r.map fun n => blockChoices alphabet n budget 0) budget

def vectorNorm (x : Column) : ℤ :=
  ((x.map fun b => (b.map enorm).sum)).sum

def blockSum (b : Block) : Entry := b.foldl eadd (0,0)

/-- Integer numerator in Section 1, equation (2) of the candidate proof. -/
def numerator (P h : ℤ) (cs : List ℤ) (x : Column) : ℤ :=
  let sums := cs.zip (x.map blockSum)
  let normSum := (sums.map fun (c, s) => c * enorm s).sum
  let weightedSum := sums.foldl (fun acc (c, s) => eadd acc (escale c s)) (0,0)
  P * h * vectorNorm x - 3 * h * normSum + 12 * enorm weightedSum

/-- Strict determinant test, cleared of denominators as in `eq:exacttest`. -/
def exactTest (r : List ℕ) : Column → Bool :=
  let ds := r.map blockD
  let pₙ := ds.foldl Nat.lcm 1
  let P : ℤ := pₙ
  let cs := ds.map fun d => ((pₙ / d : ℕ) : ℤ)
  let h := P - ((r.zip cs).map fun (n, c) => (n : ℤ) * c).sum
  let detH := C1.blockDet r
  let denom := 12 * P * h
  fun x => decide (L * denom < detH * (14 * denom - numerator P h cs x))

def passing (r : List ℕ) : List Column := (representatives r).filter (exactTest r)

def minusOneBlock (b : Block) : Bool := b.all (· == (-1,0))
def twoBlock (b : Block) : Bool := !b.isEmpty && b.all (· == (2,0))

/-- All entries are `-1`, or one whole block is `2` and all other entries are `-1`. -/
def blockCriterion (x : Column) : Bool :=
  x.all (fun b => minusOneBlock b || twoBlock b) && decide ((x.filter twoBlock).length ≤ 1)

theorem cap_eq : normCap shape = 27 := by decide_cbv

theorem entries_eq : candidateEntries (normCap shape - 12) =
    [(-4,-3), (-1,-3), (-1,0), (-1,3), (2,0), (2,3)] := by decide_cbv

theorem representatives_length : (representatives shape).length = 231 := by decide_cbv

theorem passing_length : (passing shape).length = 4 := by decide_cbv

theorem passing_are_block : (passing shape).all blockCriterion = true := by decide_cbv

end ResearchMath.Det14.C3Shape4333

#print axioms ResearchMath.Det14.C3Shape4333.cap_eq
#print axioms ResearchMath.Det14.C3Shape4333.entries_eq
#print axioms ResearchMath.Det14.C3Shape4333.representatives_length
#print axioms ResearchMath.Det14.C3Shape4333.passing_length
#print axioms ResearchMath.Det14.C3Shape4333.passing_are_block
