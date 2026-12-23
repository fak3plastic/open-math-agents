import OMAStatements.S_oeis_a341687

-- Reduction oeis-a341687.R1 of A341687: Expansion of the 7-adic integer Sum_{k>=0} k!.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a341687_R1

open OMA.S_oeis_a341687
open Filter Topology

/-- The 7-adic sum of factorials is transcendental. -/
def H1 : Prop :=
  Transcendental ℤ c

/-- The base-7 digits of `c` are normal: every valid string occurs with the expected density. -/
def H2 : Prop :=
  ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
    Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341687.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a341687_R1
