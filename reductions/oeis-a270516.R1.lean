import OMAStatements.S_oeis_a270516

-- Reduction oeis-a270516.R1 of A270516: Number of ordered ways to write n = x^3*(x+1) + y*(y+1)/2 + z*(3z+2), where x and y are nonnegative integers, and z is an integer.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a270516_R1

open OMA.S_oeis_a270516

/-- Every n has at least one representation. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- The complete list of n > 1428 with exactly one representation. -/
def H2 : Prop :=
  {n : ℕ | 1428 < n ∧ a n = 1} =
    {2205, 2259, 3556, 4107, 4337, 5387, 9331, 16561, 22237, 27569, 63947, 78610}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270516.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a270516_R1
