import OMAStatements.S_oeis_a365970

-- Reduction oeis-a365970.R1 of A365970: Triangle read by rows: T(n,k) is the number of generalized polyforms on the tetrahedral-octahedral honeycomb with n cells, k of which are octahedra.
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a365970_R1

open OMA.S_oeis_a365970

/-- Every column is unimodal. -/
def H1 : Prop :=
  ∀ k : ℕ, Unimodal (fun j : ℕ => T (k + j) k)

/-- Every antidiagonal is unimodal. -/
def H2 : Prop :=
  ∀ s : ℕ, Unimodal (fun j : Fin (s / 2 + 1) => T (s - j.val) j.val)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365970.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a365970_R1
