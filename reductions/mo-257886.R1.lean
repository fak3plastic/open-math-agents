import OMAStatements.S_mo_257886

-- Reduction mo-257886.R1 of Coefficients of the modular j-invariant modulo a prime
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_257886_R1

open OMA.S_mo_257886
open Filter PowerSeries

/-- For every prime `p`, the count of nonzero coefficients modulo `p` tends to infinity. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Tendsto (coefficientCount p) atTop atTop

/-- For `p = 2`, the count of nonzero coefficients grows at least linearly. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x ≤ (coefficientCount 2 x : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_257886.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_257886_R1
