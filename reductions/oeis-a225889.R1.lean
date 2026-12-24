import OMAStatements.S_oeis_a225889

-- Reduction oeis-a225889.R1 of A225889: Least prime pm such that n = pm-p{m-1}+...+(-1)^(m-k)*pk for some 0<k<m, where p_j denotes the j-th prime.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a225889_R1

open OMA.S_oeis_a225889

/-- The unconditional bound `a n ≤ 2 n + 2.2 √n` for every `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ 2 * n + 2.2 * Real.sqrt n

/-- The sharper odd case: `a n ≤ n + 4.6 √n` for every odd `n ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd n →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ n + 4.6 * Real.sqrt n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225889.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun ho => h2 n hn ho⟩

end OMA.R_oeis_a225889_R1
