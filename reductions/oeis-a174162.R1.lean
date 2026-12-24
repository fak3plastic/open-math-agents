import OMAStatements.S_oeis_a174162

-- Reduction oeis-a174162.R1 of A174162: a(1) = 2. Let k >= 1 be the minimal integer such that 2*k*a(n-1) + 1 has at least one prime divisor which is not already in the sequence, and let a(n) be the smallest such divisor.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a174162_R1

open OMA.S_oeis_a174162

/-- Every prime occurs exactly once in the sequence. -/
def H1 : Prop :=
  Set.BijOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime}

/-- The minimal multipliers `k n` attain every positive integer value. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ n : ℕ, 2 ≤ n ∧ k n = j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174162.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a174162_R1
