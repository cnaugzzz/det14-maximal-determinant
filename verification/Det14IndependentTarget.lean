import Mathlib

namespace OrderFourteenAudit

noncomputable def rho : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

def Claim : Prop := IsGreatest
  {x : ℝ | ∃ M : Matrix (Fin 14) (Fin 14) ℂ,
    (∀ i j, M i j ∈ ({1, rho, rho ^ 2} : Set ℂ)) ∧ ‖Matrix.det M‖ ^ 2 = x}
  5964871199883264

end OrderFourteenAudit