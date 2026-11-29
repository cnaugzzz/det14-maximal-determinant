import ResearchMath.Problems.Det14.AboveBlock
import ResearchMath.Problems.Det14.BlockInv
import ResearchMath.Problems.Det14.C3Bridge
import ResearchMath.Problems.Det14.C2

namespace ResearchMath.Det14
open Matrix C3Shape4333 C3Bridge
open scoped ComplexOrder

/-- Integer pairs representing the three cube roots of unity. -/
private def c4Roots : List Entry := [(1,0),(0,1),(-1,-1)]

private def c4Sums : ℕ → List Entry
  | 0 => [(0,0)]
  | n+1 => ((c4Sums n).flatMap fun s => c4Roots.map fun z => eadd z s).eraseDups

private lemma c4_root {z : ℂ} (hz : z^3 = 1) : ∃ a ∈ c4Roots, toC a = z := by
  have h : (z-1)*(z-ω)*(z-(-1-ω)) = 0 := by
    linear_combination hz + (1-z)*omega_sq_add_omega_add_one
  rcases mul_eq_zero.mp h with hab | hc
  · rcases mul_eq_zero.mp hab with ha | hb
    · exact ⟨(1,0), by decide, by simp [toC, sub_eq_zero.mp ha]⟩
    · exact ⟨(0,1), by decide, by simp [toC, sub_eq_zero.mp hb]⟩
  · exact ⟨(-1,-1), by decide, by rw [sub_eq_zero.mp hc]; simp [toC]; ring⟩

private lemma c4_sum_cover (n : ℕ) (x : Fin n → ℂ) (hx : ∀ i, x i ^ 3 = 1) :
    ∃ s ∈ c4Sums n, toC s = ∑ i, x i := by
  induction n with
  | zero => exact ⟨(0,0), by simp [c4Sums], by simp [toC]⟩
  | succ n ih =>
    obtain ⟨a,ha,ea⟩ := c4_root (hx 0)
    obtain ⟨s,hs,es⟩ := ih (fun i => x i.succ) (fun i => hx i.succ)
    refine ⟨eadd a s, ?_, ?_⟩
    · simpa only [c4Sums, List.mem_eraseDups] using
        (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨a,ha,rfl⟩⟩ :
          eadd a s ∈ (c4Sums n).flatMap fun s => c4Roots.map fun z => eadd z s)
    · rw [Fin.sum_univ_succ, toC_eadd, ea, es]

private lemma c4_star_self {z : ℂ} (hz : z^3 = 1) : star z * z = 1 := by
  obtain ⟨a,ha,rfl⟩ := c4_root hz
  rw [star_toC_mul_self]
  simp only [c4Roots, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num [C3Shape4333.enorm]

private lemma c4_diag {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (h : A*Aᴴ = B) (hp : B.PosDef) (j : n) :
    star (fun i => A i j) ⬝ᵥ (B⁻¹ *ᵥ (fun i => A i j)) = 1 := by
  have hd := hp.det_pos.ne'
  rw [← h, det_mul] at hd
  have ha := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd)
  have hb := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd)
  have hh : Aᴴ * (B⁻¹ * A) = 1 := by
    rw [← h, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ha,
      Matrix.mul_one, Matrix.mul_nonsing_inv _ hb]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply] using
    congrArg (fun T : Matrix n n ℂ => T j j) hh

private lemma c4_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (r : List ℕ) (e : BIdx r ≃ ι)
    (hG : (M * Mᴴ).submatrix e e = blockMatrix r) :
    (M.submatrix e e) * (M.submatrix e e)ᴴ = blockMatrix r := by
  rw [← hG]; ext p q
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
    e.sum_comp (fun k => M (e p) k * star (M (e q) k))

private lemma c4_energy {r : List ℕ} (A : Matrix (BIdx r) (BIdx r) ℂ)
    (hG : A*Aᴴ = blockMatrix r) (i : Fin r.length) (hi : r.get i = 5) :
    (∑ j, Complex.normSq (blockSumC r (fun p => A p j) i)) = 110 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ j, (∑ a : Fin (r.get i), A ⟨i,a⟩ j) * star (∑ b : Fin (r.get i), A ⟨i,b⟩ j) := by
      apply Finset.sum_congr rfl; intro j _; exact (Complex.mul_conj _).symm
    _ = ∑ a : Fin (r.get i), ∑ b : Fin (r.get i), (A*Aᴴ) ⟨i,a⟩ ⟨i,b⟩ := by
      simp only [star_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1; funext a; rw [Finset.sum_comm]
    _ = 110 := by
      rw [hG]; simp only [blockMatrix, Matrix.of_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_true]
      simp_rw [show ∀ a b : Fin (r.get i), (if a = b then (14 : ℂ) else 2) =
        (if a = b then 12 else 0) + 2 by intro a b; split_ifs <;> norm_num]
      simp [Finset.sum_add_distrib]
      change (r.get i : ℂ)*12 + (r.get i : ℂ)*((r.get i : ℂ)*2) = 110
      rw [hi]; norm_num

private lemma c4_integer {r : List ℕ} (hr : ∀ k ∈ r, 0 < k) (hm : r.sum = 14)
    (P : ℕ) (hP : 0 < P) (hD : ∀ i : Fin r.length, (12+3*r.get i) ∣ P)
    (c : Fin r.length → ℤ) (hc : ∀ i, ((P / (12+3*r.get i) : ℕ) : ℤ) = c i)
    (h : ℤ) (hh : h = (P : ℤ) - ∑ i, (r.get i : ℤ) * c i) (hp : 0 < h)
    (x : BIdx r → ℂ) (hx : ∀ i, x i ^ 3 = 1)
    (hq : star x ⬝ᵥ ((blockMatrix r)⁻¹ *ᵥ x) = 1)
    (s : Fin r.length → Entry) (hs : ∀ i, toC (s i) = blockSumC r x i) :
    2*(P : ℤ)*h - 3*h*(∑ i, c i * C3Shape4333.enorm (s i)) +
      12*C3Shape4333.enorm (∑ i, c i * (s i).1, ∑ i, c i * (s i).2) = 0 := by
  have hn : (∑ i, star (x i) * x i) = 14 := by
    simp_rw [fun i => c4_star_self (hx i)]
    simp only [Finset.sum_const, Finset.card_univ, BlockAux.card_BIdx, hm]; norm_num
  have hc' (i) : ((P / (12+3*r.get i) : ℕ) : ℂ) = (c i : ℂ) := by rw [← hc i]; norm_cast
  have hh' : (h : ℂ) = (P : ℂ) - ∑ i, (r.get i : ℂ) * (c i : ℂ) := by exact_mod_cast hh
  have hs' : toC (∑ i, c i * (s i).1, ∑ i, c i * (s i).2) = ∑ i, (c i : ℂ) * toC (s i) := by
    simp only [toC]; push_cast; simp [Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
  have he := quadForm_inv_blockMatrix_num r hr (by omega) P hD hP x
  dsimp only at he
  simp_rw [hc', ← hh', ← hs, ← hs', star_toC_mul_self] at he
  rw [hn, hq] at he
  have hd : 12*(P : ℂ)*(h : ℂ) ≠ 0 := by exact_mod_cast (show (12:ℤ)*P*h ≠ 0 by positivity)
  have h0 := (eq_div_iff hd).mp he
  have h1 : 2*(P : ℂ)*(h : ℂ) - 3*(h : ℂ)*(∑ i, (c i : ℂ) * (C3Shape4333.enorm (s i) : ℂ)) +
      12*(C3Shape4333.enorm (∑ i, c i * (s i).1, ∑ i, c i * (s i).2) : ℂ) = 0 := by
    linear_combination -h0
  exact_mod_cast h1

private lemma c4_impossible {r : List ℕ} (hr : ∀ k ∈ r, 0 < k) (hm : r.sum = 14)
    (i : Fin r.length) (hi : r.get i = 5) (A : Matrix (BIdx r) (BIdx r) ℂ)
    (ha : ∀ p j, A p j ^ 3 = 1) (hg : A*Aᴴ = blockMatrix r)
    (bound : ∀ x : BIdx r → ℂ, (∀ p, x p^3 = 1) →
      star x ⬝ᵥ ((blockMatrix r)⁻¹ *ᵥ x) = 1 → Complex.normSq (blockSumC r x i) ≤ 7) : False := by
  have hj (j) := bound (fun p => A p j) (fun p => ha p j)
    (c4_diag _ _ hg (posDef_blockMatrix r hr (by omega)) j)
  have hS := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rw [c4_energy A hg i hi] at hS
  simp only [Finset.sum_const, Finset.card_univ, BlockAux.card_BIdx, hm] at hS
  norm_num at hS

/-- Scan all tail blocks, accumulating their weighted norms and weighted sum. -/
private def c4scan (P h : ℤ) : List (ℕ × ℤ) → ℤ → Entry → Bool
  | [], t, v => decide (2*P*h - 3*h*t + 12*C3Shape4333.enorm v ≠ 0)
  | (k,c)::xs, t, v => (c4Sums k).all fun s =>
      c4scan P h xs (t+c*C3Shape4333.enorm s) (eadd v (escale c s))

private def c4check (P h c : ℤ) (xs : List (ℕ × ℤ)) (noCol : Bool) : Bool :=
  (c4Sums 5).all fun a => (!noCol && decide (C3Shape4333.enorm a ≤ 7)) ||
    c4scan P h xs (c*C3Shape4333.enorm a) (escale c a)

private lemma c4_start {P h c : ℤ} {xs} {f} {a} (hc : c4check P h c xs f = true)
    (ha : a ∈ c4Sums 5) (hbad : ¬ C3Shape4333.enorm a ≤ 7) :
    c4scan P h xs (c*C3Shape4333.enorm a) (escale c a) = true := by
  have hh := List.all_eq_true.mp hc a ha
  simpa [hbad] using hh

private lemma c4_step {P h c t : ℤ} {v : Entry} {xs k s}
    (hc : c4scan P h ((k,c)::xs) t v = true) (hs : s ∈ c4Sums k) :
    c4scan P h xs (t+c*C3Shape4333.enorm s) (eadd v (escale c s)) = true :=
  List.all_eq_true.mp hc s hs

private lemma c4_bound554 (hcheck : c4check 216 100 8 [(5,8),(4,9)] false = true)
    (x : BIdx [5,5,4] → ℂ) (hx : ∀ p, x p ^ 3 = 1)
    (hq : star x ⬝ᵥ ((blockMatrix [5,5,4])⁻¹ *ᵥ x) = 1) :
    Complex.normSq (blockSumC [5,5,4] x 0) ≤ 7 := by
  choose s hmem hs using fun i : Fin ([5,5,4] : List ℕ).length =>
    c4_sum_cover (([5,5,4] : List ℕ).get i) (fun j => x ⟨i,j⟩) (fun j => hx ⟨i,j⟩)
  have he := c4_integer (r := [5,5,4]) (by intro k hk; simp at hk; omega) (by decide)
    216 (by decide) (by decide) (![8,8,9]) (by decide) 100 (by decide) (by decide) x hx hq s hs
  have he0 : toC (s 0) = blockSumC [5,5,4] x 0 := hs 0
  rw [← he0, normSq_toC]
  suffices h : C3Shape4333.enorm (s 0) ≤ 7 by exact_mod_cast h
  by_contra hbad
  have h0 := c4_start hcheck (hmem 0) hbad
  have h1 := c4_step h0 (hmem 1)
  have h2 := c4_step h1 (hmem 2)
  have hne := of_decide_eq_true h2
  apply hne
  have sm (f : Fin ([5,5,4] : List ℕ).length → ℤ) : (∑ i, f i) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  simp only [sm] at he
  simpa [eadd, escale, add_assoc, Fin.isValue] using he

private lemma c4_bound5333 (hcheck : c4check 189 73 7 [(3,9),(3,9),(3,9)] false = true)
    (x : BIdx [5,3,3,3] → ℂ) (hx : ∀ p, x p ^ 3 = 1)
    (hq : star x ⬝ᵥ ((blockMatrix [5,3,3,3])⁻¹ *ᵥ x) = 1) :
    Complex.normSq (blockSumC [5,3,3,3] x 0) ≤ 7 := by
  choose s hmem hs using fun i : Fin ([5,3,3,3] : List ℕ).length =>
    c4_sum_cover (([5,3,3,3] : List ℕ).get i) (fun j => x ⟨i,j⟩) (fun j => hx ⟨i,j⟩)
  have he := c4_integer (r := [5,3,3,3]) (by intro k hk; simp at hk; omega) (by decide)
    189 (by decide) (by decide) (![7,9,9,9]) (by decide) 73 (by decide) (by decide) x hx hq s hs
  have he0 : toC (s 0) = blockSumC [5,3,3,3] x 0 := hs 0
  rw [← he0, normSq_toC]
  suffices h : C3Shape4333.enorm (s 0) ≤ 7 by exact_mod_cast h
  by_contra hbad
  have h0 := c4_start hcheck (hmem 0) hbad
  have h1 := c4_step h0 (hmem 1)
  have h2 := c4_step h1 (hmem 2)
  have h3 := c4_step h2 (hmem 3)
  have hne := of_decide_eq_true h3
  apply hne
  have sm (f : Fin ([5,3,3,3] : List ℕ).length → ℤ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  simp only [sm] at he
  simpa [eadd, escale, add_assoc, Fin.isValue] using he

private lemma c4_bound5531 (hcheck : c4check 945 397 35 [(5,35),(3,45),(1,63)] true = true)
    (x : BIdx [5,5,3,1] → ℂ) (hx : ∀ p, x p ^ 3 = 1)
    (hq : star x ⬝ᵥ ((blockMatrix [5,5,3,1])⁻¹ *ᵥ x) = 1) :
    Complex.normSq (blockSumC [5,5,3,1] x 0) ≤ 7 := by
  choose s hmem hs using fun i : Fin ([5,5,3,1] : List ℕ).length =>
    c4_sum_cover (([5,5,3,1] : List ℕ).get i) (fun j => x ⟨i,j⟩) (fun j => hx ⟨i,j⟩)
  have he := c4_integer (r := [5,5,3,1]) (by intro k hk; simp at hk; omega) (by decide)
    945 (by decide) (by decide) (![35,35,45,63]) (by decide) 397 (by decide) (by decide) x hx hq s hs
  have he0 : toC (s 0) = blockSumC [5,5,3,1] x 0 := hs 0
  rw [← he0, normSq_toC]
  suffices h : C3Shape4333.enorm (s 0) ≤ 7 by exact_mod_cast h
  by_contra hbad
  have h0 := c4_start hcheck (hmem 0) hbad
  have h1 := c4_step h0 (hmem 1)
  have h2 := c4_step h1 (hmem 2)
  have h3 := c4_step h2 (hmem 3)
  have hne := of_decide_eq_true h3
  apply hne
  have sm (f : Fin ([5,5,3,1] : List ℕ).length → ℤ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  simp only [sm] at he
  simpa [eadd, escale, add_assoc, Fin.isValue] using he

private lemma c4_sums_five : c4Sums 5 = [(5,0),(4,1),(3,-1),(3,2),(2,0),(1,-2),(2,3),(1,1),(0,-1),(-1,-3),(1,4),(0,2),(-1,0),(-2,-2),(-3,-4),(0,5),(-1,3),(-2,1),(-3,-1),(-4,-3),(-5,-5)] := by decide_cbv

set_option maxHeartbeats 8000000 in
private theorem c4_554 : c4check 216 100 8 [(5,8),(4,9)] false = true := by decide_cbv

set_option maxHeartbeats 8000000 in
private theorem c4_5333 : c4check 189 73 7 [(3,9),(3,9),(3,9)] false = true := by
  unfold c4check
  rw [c4_sums_five]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide_cbv

set_option maxHeartbeats 8000000 in
private theorem c4_5531 : c4check 945 397 35 [(5,35),(3,45),(1,63)] true = true := by
  unfold c4check
  rw [c4_sums_five]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide_cbv

/-- `thm:exclusion`, column half: `lem:column`, `lem:energy` and C4 for the other three shapes. -/
theorem exclusion_column {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : ∀ i j, M i j ^ 3 = 1)
    (r : List ℕ) (hr : r ∈ [[5,5,4], [5,3,3,3], [5,5,3,1]])
    (e : BIdx r ≃ ι) (hG : (M * Mᴴ).submatrix e e = blockMatrix r) : False := by
  have hg := c4_transport M r e hG
  have ha (p j : BIdx r) : (M.submatrix e e) p j ^ 3 = 1 := hM (e p) (e j)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c4_impossible (by intro k hk; simp at hk; omega) (by decide) 0 rfl _ ha hg
      (c4_bound554 c4_554)
  · exact c4_impossible (by intro k hk; simp at hk; omega) (by decide) 0 rfl _ ha hg
      (c4_bound5333 c4_5333)
  · exact c4_impossible (by intro k hk; simp at hk; omega) (by decide) 0 rfl _ ha hg
      (c4_bound5531 c4_5531)

end ResearchMath.Det14

#print axioms ResearchMath.Det14.exclusion_column
