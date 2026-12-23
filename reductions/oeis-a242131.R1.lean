import OMAStatements.S_oeis_a242131

-- Reduction oeis-a242131.R1 of A242131: Smallest k such that (2*k*3^n-1)*2*k*3^n+1 is prime, with k not divisible by 3.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242131_R1

open OMA.S_oeis_a242131

/-- The pointwise bound a n < 10 n. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n < 10 * n

/-- The Cesaro average of a n / n tends to 1. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / (n : ℝ)) / (N : ℝ))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242131.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a242131_R1
