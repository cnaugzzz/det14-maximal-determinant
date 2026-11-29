import ResearchMath.Problems.Det14.C3Shape4333

/-! Split the finite evaluation into chunks without changing the evaluator or list order. -/

namespace ResearchMath.Det14.C3

open C3Shape4333

private theorem combineBlocks_as_chunks (head next : List (Block × ℕ))
    (tail : List (List (Block × ℕ))) (budget : ℕ) :
    combineBlocks (head :: next :: tail) budget =
      head.flatMap (fun h => next.flatMap (fun m => combineBlocks ([h] :: [m] :: tail) budget)) := by
  simp only [combineBlocks, List.flatMap_singleton]
  congr 1
  funext h
  split
  · simp only [List.map_flatMap]
  · simp

/-- Group the existing representative list by its first two block choices, in list order. -/
theorem representatives_as_chunks (first second : ℕ) (rest : List ℕ) :
    let r := first :: second :: rest
    let cap := normCap r
    let budget := (cap - 13).toNat
    let choices := fun n => blockChoices (weightedEntries (candidateEntries (cap - 12))) n budget 0
    representatives r =
      (choices first).flatMap (fun h => (choices second).flatMap (fun m =>
        combineBlocks ([h] :: [m] :: rest.map choices) budget)) := by
  exact combineBlocks_as_chunks _ _ _ _

/-- Count nested chunks without flattening the unfiltered lists. -/
theorem length_two_flatMaps {α β γ : Type*} (xs : List α) (ys : List β)
    (f : α → β → List γ) :
    (xs.flatMap (fun x => ys.flatMap (f x))).length =
      (xs.map (fun x => (ys.map (fun y => (f x y).length)).sum)).sum := by
  simp only [List.length_flatMap]

/-- Filter nested chunks before flattening, preserving the passing-list order. -/
theorem filter_two_flatMaps {α β γ : Type*} (xs : List α) (ys : List β)
    (f : α → β → List γ) (p : γ → Bool) :
    (xs.flatMap (fun x => ys.flatMap (f x))).filter p =
      xs.flatMap (fun x => ys.flatMap (fun y => (f x y).filter p)) := by
  simp only [List.filter_flatMap]

/-- Keep only the prefix when the suffix contributes no output. -/
theorem flatMap_take_of_empty_drop {α β : Type*} {xs : List α} {f : α → List β}
    (n : ℕ) (h : (xs.drop n).flatMap f = []) :
    xs.flatMap f = (xs.take n).flatMap f := by
  calc
    xs.flatMap f = (xs.take n ++ xs.drop n).flatMap f := by rw [List.take_append_drop]
    _ = (xs.take n).flatMap f := by rw [List.flatMap_append, h, List.append_nil]

end ResearchMath.Det14.C3

#print axioms ResearchMath.Det14.C3.representatives_as_chunks
#print axioms ResearchMath.Det14.C3.length_two_flatMaps
#print axioms ResearchMath.Det14.C3.filter_two_flatMaps
#print axioms ResearchMath.Det14.C3.flatMap_take_of_empty_drop
