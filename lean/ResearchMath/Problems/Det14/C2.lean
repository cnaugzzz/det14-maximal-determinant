import ResearchMath.Problems.Det14.C1Coverage

/-! DET14 Computation C2 (`det14-1133881d.tex`, Tables `tab:high` and `tab:ext`). -/

namespace ResearchMath.Det14.C2

/-- The determinant unit in Table `tab:high`. -/
def U : ℤ := 2 ^ 24 * 3 ^ 13

/-- The witness determinant. -/
def L : ℤ := 223 * U

/-- Table `tab:high`, in the order of `C1.parts 14`. -/
def highShapes : List (List ℕ) :=
  [[4,4,3,3], [4,4,4,2], [5,3,3,3], [5,4,3,2], [5,4,4,1], [5,5,3,1], [5,5,4], [6,4,4]]

/-- The raw lists obtained by decreasing exactly one position. -/
def decreaseOne : List ℕ → List (List ℕ)
  | [] => []
  | p :: ps => ((p - 1) :: ps) :: (decreaseOne ps).map (p :: ·)

/-- Deletion shapes, with zeros removed and the surviving parts sorted nonincreasingly. -/
def deletions (rs : List (List ℕ)) : List (List ℕ) :=
  rs.flatMap fun r => (decreaseOne r).map fun s =>
    (s.filter (· != 0)).mergeSort (fun a b => decide (b ≤ a))

/-- The ten rows of Table `tab:ext`. -/
def extensionShapes : List (List ℕ) :=
  [[4,3,3,3], [4,4,3,2], [4,4,4,1], [5,3,3,2], [5,4,2,2],
   [5,4,3,1], [5,4,4], [5,5,2,1], [5,5,3], [6,4,3]]

theorem parts14_length : (C1.parts 14).length = 135 := by decide_cbv

theorem high_shapes : (C1.parts 14).filter (fun r => decide (L < C1.blockDet r)) = highShapes := by
  decide_cbv

theorem mem_high_shapes (r : List ℕ) : r ∈ highShapes ↔
    r.Pairwise (· ≥ ·) ∧ (∀ x ∈ r, 0 < x) ∧ r.sum = 14 ∧ L < C1.blockDet r := by
  rw [← high_shapes, List.mem_filter, C1.mem_parts, decide_eq_true_eq]
  tauto

theorem witness_det : C1.blockDet [6,5,3] = L := by decide_cbv

theorem scaled_det554 : C1.blockDet [5,5,4] * 1 = 225 * U := by decide_cbv
theorem scaled_det644 : C1.blockDet [6,4,4] * 1 = 224 * U := by decide_cbv
theorem scaled_det5441 : C1.blockDet [5,4,4,1] * 1 = 224 * U := by decide_cbv
theorem scaled_det4442 : C1.blockDet [4,4,4,2] * 1 = 224 * U := by decide_cbv
theorem scaled_det4433 : C1.blockDet [4,4,3,3] * 1 = 224 * U := by decide_cbv
theorem scaled_det5333 : C1.blockDet [5,3,3,3] * 16 = 3577 * U := by decide_cbv
theorem scaled_det5432 : C1.blockDet [5,4,3,2] * 2 = 447 * U := by decide_cbv
theorem scaled_det5531 : C1.blockDet [5,5,3,1] * 16 = 3573 * U := by decide_cbv

theorem deletions_in_table : (deletions highShapes).all extensionShapes.contains = true := by
  decide_cbv

theorem table_in_deletions : extensionShapes.all (deletions highShapes).contains = true := by
  decide_cbv

theorem deletion_shapes : (deletions highShapes).toFinset = extensionShapes.toFinset := by
  have h₁ := deletions_in_table
  have h₂ := table_in_deletions
  simp only [List.all_eq_true, List.contains_iff_mem] at h₁ h₂
  ext r
  simp only [List.mem_toFinset]
  exact ⟨h₁ r, h₂ r⟩

end ResearchMath.Det14.C2

#print axioms ResearchMath.Det14.C2.parts14_length
#print axioms ResearchMath.Det14.C2.high_shapes
#print axioms ResearchMath.Det14.C2.mem_high_shapes
#print axioms ResearchMath.Det14.C2.witness_det
#print axioms ResearchMath.Det14.C2.scaled_det554
#print axioms ResearchMath.Det14.C2.scaled_det644
#print axioms ResearchMath.Det14.C2.scaled_det5441
#print axioms ResearchMath.Det14.C2.scaled_det4442
#print axioms ResearchMath.Det14.C2.scaled_det4433
#print axioms ResearchMath.Det14.C2.scaled_det5333
#print axioms ResearchMath.Det14.C2.scaled_det5432
#print axioms ResearchMath.Det14.C2.scaled_det5531
#print axioms ResearchMath.Det14.C2.deletions_in_table
#print axioms ResearchMath.Det14.C2.table_in_deletions
#print axioms ResearchMath.Det14.C2.deletion_shapes
