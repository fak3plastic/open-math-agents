import OMAStatements.S_oeis_a195329

-- Reduction oeis-a195329.R1 of A195329: Records of A195325.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a195329_R1

open OMA.S_oeis_a195329

/-- Every record value is prime. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → a k < a m) → (a m).Prime

/-- Every record value plus two is prime. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → a k < a m) → (a m + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195329.main := by
  intro h1 h2 m hm hrec
  exact ⟨h1 m hm hrec, h2 m hm hrec⟩

end OMA.R_oeis_a195329_R1
