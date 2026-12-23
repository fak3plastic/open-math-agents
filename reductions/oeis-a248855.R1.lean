import OMAStatements.S_oeis_a248855

-- Reduction oeis-a248855.R1 of A248855: a(n) is the smallest positive integer m such that if k >= m then a(k+1,n)^(1/(k+1)) <= a(k,n)^(1/k), where a(k,n) is the k-th term of the sequence of primes p such that p+2n is prime.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a248855_R1

open OMA.S_oeis_a248855

/-- Every pair-start set is infinite. -/
def H1 : Prop :=
  ∀ d : ℕ, (pairStarts d).Infinite

/-- The eventual root-comparison inequality holds for every pair-start sequence. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, m ≤ k →
    pairPrime d (k + 1) ^ k ≤ pairPrime d k ^ (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248855.main := by
  intro h1 h2 d
  exact ⟨h1 d, h2 d⟩

end OMA.R_oeis_a248855_R1
