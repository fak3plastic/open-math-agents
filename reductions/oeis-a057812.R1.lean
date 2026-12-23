import OMAStatements.S_oeis_a057812

-- Reduction oeis-a057812.R1 of A057812: Numbers k such that pi(k) is odd.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a057812_R1

open OMA.S_oeis_a057812
open Filter

/-- The unconditional upper bound `a n ≤ (64 + ε) n` eventually. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (64 + ε) * n

/-- The conditional upper bound `a n ≤ (8 + ε) n` under the prime tuples conjecture. -/
def H2 : Prop :=
  primeTupleConjecture → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (8 + ε) * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057812.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a057812_R1
