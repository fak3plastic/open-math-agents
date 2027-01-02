import OMAReductions.R_oeis_a128378_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a128378.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a128378.R1.H2.R1.H1.R1.H2.R1
-- Credit: @fak3plastic
-- H2 := ∀ k n : ℕ, 300 < k → k ≤ 300 → 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128378.S k n ≠ 0

theorem OMA.solution : OMA.R_oeis_a128378_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro k n h1 h2
  exfalso
  omega
