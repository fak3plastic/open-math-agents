import OMAStatements.S_oeis_a076689

-- Reduction oeis-a076689.R1 of A076689: Smallest k such that k*prime(n)# + 1 is prime where prime(n)# is the n-th primorial number A002110(n).
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a076689_R1

open OMA.S_oeis_a076689

/-- The partial-sum ratio tends to 1/2. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / (∑ n ∈ Finset.Icc 1 N, (n : ℝ)))
    Filter.atTop
    (nhds (1 / 2 : ℝ))

/-- The pointwise bound a n < 4 n for n > 0. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → a n < 4 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076689.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a076689_R1
