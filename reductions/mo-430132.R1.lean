import OMAStatements.S_mo_430132

-- Reduction mo-430132.R1 of Is orthogonal polygon with crossings count NP-complete?
-- Credit: @fak3plastic
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_430132_R1

open OMA.S_mo_430132

/-- The crossing language is in NP. -/
def H1 : Prop := InNP crossingLanguage

/-- Every NP language reduces to the crossing language. -/
def H2 : Prop :=
  ∀ L : Language, InNP L → Reduces L crossingLanguage

theorem main : H1 → H2 → type_of% @OMA.S_mo_430132.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_430132_R1
