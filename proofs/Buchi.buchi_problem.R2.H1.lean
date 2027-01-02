import OMAReductions.R_Buchi_buchi_problem_R2

-- Credit: @bigdegenenergy

private lemma root {s : ℤ} (h : IsSquare s) : ∃ y : ℤ, 0 ≤ y ∧ y ^ 2 = s := by
  obtain ⟨r, hr⟩ := h
  exact ⟨|r|, abs_nonneg r, by rw [sq_abs, sq]; exact hr.symm⟩

private lemma sqle {u v : ℤ} (hu : 0 ≤ u) (huv : u ≤ v) : u ^ 2 ≤ v ^ 2 := by
  nlinarith [mul_nonneg (show 0 ≤ v - u by omega) (show 0 ≤ v + u by omega)]

private lemma sqlt {u v : ℤ} (hu : 0 ≤ u) (huv : u < v) : u ^ 2 < v ^ 2 := by
  nlinarith [mul_pos (show 0 < v - u by omega) (show 0 < v + u by omega)]

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2.H1 := by
  intro t a ht hgap hs0 hs1
  obtain ⟨y, hy, hys⟩ := root hs0
  obtain ⟨z, hz, hzs⟩ := root hs1
  have hhalf : t ≤ 2 * y := by
    by_contra! h
    have := sqlt (show 0 ≤ 2 * y by omega) h
    nlinarith only [this, hys, hgap]
  have hd : z ^ 2 - y ^ 2 = 2 * t + 1 := by rw [hys, hzs]; ring
  have hyz : y < z := by
    by_contra! h
    have := sqle hz h
    omega
  have hst : z = y + 1 := by
    by_contra h
    have := sqle (show 0 ≤ y + 2 by omega) (show y + 2 ≤ z by omega)
    nlinarith only [this, hd, hhalf]
  rw [hst] at hd
  have hye : y = t := by nlinarith only [hd]
  rw [hye] at hys
  omega
