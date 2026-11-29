import Det14IndependentTarget
import ResearchMath.Problems.Det14.Main

namespace OrderFourteenAudit

private theorem entry (z : ℂ) : z ∈ ({1, rho, rho ^ 2} : Set ℂ) ↔ z ^ 3 = 1 := by
  have prim : IsPrimitiveRoot rho 3 := by
    simpa [rho] using Complex.isPrimitiveRoot_exp 3 (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · simp
    · exact prim.pow_eq_one
    · rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, prim.pow_eq_one, one_pow]
  · intro hz
    obtain ⟨k, hk, he⟩ := prim.eq_pow_of_pow_eq_one hz
    interval_cases k <;> simp_all

theorem matchesPrintedMaximum : Claim := by
  have magnitude : (223 * 2 ^ 24 * 3 ^ 13 : ℝ) = 5964871199883264 := by norm_num
  constructor
  · obtain ⟨M, legal, exactValue⟩ := ResearchMath.Det14.det14_attained
    refine ⟨M, fun i j => (entry _).2 (legal i j), ?_⟩
    rw [← Complex.normSq_eq_norm_sq, exactValue, magnitude]
  · rintro x ⟨M, legal, rfl⟩
    rw [← Complex.normSq_eq_norm_sq, ← magnitude]
    exact ResearchMath.Det14.det14_upper M (fun i j => (entry _).1 (legal i j))

#print axioms matchesPrintedMaximum
end OrderFourteenAudit