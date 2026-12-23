import OMAStatements.S_oeis_a073673

-- Reduction oeis-a073673.R1 of A073673: Rearrangement of natural numbers such that every partial product + 1 is a prime.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a073673_R1

open OMA.S_oeis_a073673
open Filter Asymptotics

/-- The lower asymptotic bound `n / log n = O(a n)`. -/
def H1 : Prop :=
  (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (a n : ℝ))

/-- The upper asymptotic bound `a n = O(n log n)`. -/
def H2 : Prop :=
  (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n => (n : ℝ) * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073673.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a073673_R1
