import ResearchMath.Problems.Det14.AboveBlock
import ResearchMath.Problems.Det14.BlockInv
import ResearchMath.Problems.Det14.C3Bridge
import ResearchMath.Problems.Det14.C2

namespace ResearchMath.Det14

open Matrix
open scoped ComplexOrder
open C3Shape4333 C3Bridge

/-- The image of the Eisenstein integer pairs is a subring of the complex numbers. -/
private noncomputable def parityRing : Subring ℂ where
  carrier := Set.range toC
  zero_mem' := ⟨(0, 0), by simp [toC]⟩
  one_mem' := ⟨(1, 0), by simp [toC]⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨eadd u v, toC_eadd u v⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨emul u v, toC_emul u v⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨escale (-1) u, by simp [toC_escale]⟩

private theorem cubeRoot_mem_parityRing (z : ℂ) (hz : z ^ 3 = 1) : z ∈ parityRing := by
  have hf : (z - 1) * (z - ω) * (z + 1 + ω) = 0 := by
    linear_combination hz - (z - 1) * omega_sq_add_omega_add_one
  have hw : ω ∈ parityRing := ⟨(0, 1), by simp [toC]⟩
  rcases mul_eq_zero.mp hf with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact (sub_eq_zero.mp h) ▸ parityRing.one_mem
    · exact (sub_eq_zero.mp h) ▸ hw
  · have he : z = -1 - ω := by linear_combination h
    rw [he]
    exact parityRing.sub_mem (parityRing.neg_mem parityRing.one_mem) hw

private theorem det_mem_parityRing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j ^ 3 = 1) : M.det ∈ parityRing := by
  rw [Matrix.det_apply']
  apply parityRing.sum_mem
  intro σ _
  apply parityRing.mul_mem (intCast_mem parityRing _)
  exact parityRing.prod_mem (fun i _ => cubeRoot_mem_parityRing _ (hM (σ i) i))

/-- If the norm is even, both coordinates are even and the norm divides down by four. -/
private theorem halve_even_norm (a b t : ℤ) (h : a*a - a*b + b*b = 2*t) :
    ∃ u v : ℤ, a*a - a*b + b*b = 4*(u*u - u*v + v*v) := by
  obtain ⟨u, hu | hu⟩ := Int.even_or_odd' a <;>
    obtain ⟨v, hv | hv⟩ := Int.even_or_odd' b <;> subst a <;> subst b
  · exact ⟨u, v, by ring⟩
  all_goals ring_nf at h; omega

/-- A norm cannot have an odd, finite 2-adic valuation. -/
private theorem norm_ne_odd_v₂ (n : ℕ) (a b k : ℤ) :
    a*a - a*b + b*b ≠ 4^n * (4*k + 2) := by
  induction n generalizing a b with
  | zero =>
    intro h
    simp only [pow_zero, one_mul] at h
    obtain ⟨u,v,hh⟩ := halve_even_norm a b (2*k + 1) (by rw [h]; ring)
    omega
  | succ n ih =>
    intro h
    obtain ⟨u,v,hh⟩ := halve_even_norm a b (4^(n+1) * (2*k+1)) (by rw [h]; ring)
    apply ih u v
    rw [pow_succ] at h
    nlinarith only [h, hh]

/-- `thm:exclusion`, parity half: the five high shapes with odd `v₂(d(r))` (29, 29, 23, 29, 29). -/
theorem exclusion_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j ^ 3 = 1)
    (r : List ℕ) (hr : r ∈ [[4,4,3,3], [4,4,4,2], [5,4,3,2], [5,4,4,1], [6,4,4]])
    (e : BIdx r ≃ ι) (hG : (M * Mᴴ).submatrix e e = blockMatrix r) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hpos : ∀ x ∈ r, 0 < x := by
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp
  have hval : C1.blockDet r = 4^14 * (4*5580130+2) ∨
      C1.blockDet r = 4^11 * (4*356331190+2) := by
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
  obtain ⟨z, hz⟩ : ∃ z, toC z = M.det := det_mem_parityRing M hM
  have hdet := congrArg Matrix.det hG
  rw [det_submatrix_equiv_self, det_mul, det_conjTranspose, det_blockMatrix r hpos,
    mul_comm, ← hz, star_toC_mul_self] at hdet
  have hnorm : z.1*z.1 - z.1*z.2 + z.2*z.2 = C1.blockDet r := by
    change C3Shape4333.enorm z = C1.blockDet r
    exact_mod_cast hdet
  rcases hval with h | h
  · exact norm_ne_odd_v₂ 14 _ _ 5580130 (hnorm.trans h)
  · exact norm_ne_odd_v₂ 11 _ _ 356331190 (hnorm.trans h)

end ResearchMath.Det14

#print axioms ResearchMath.Det14.exclusion_parity
