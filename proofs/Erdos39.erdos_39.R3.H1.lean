import OMAReductions.R_Erdos39_erdos_39_R3

-- Credit: @dogaozden

open Filter

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3.H1 := by
  rintro ⟨A, hA, hS, h⟩
  refine ⟨A, hA, hS, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1/ε)
  let k := m+3
  have hk : 2 < k := by omega
  have hk0 : (0:ℝ) < k := by positivity
  obtain ⟨C,N,hC⟩ := h k hk
  have hε' : (1:ℝ)/k ≤ ε := by
    rw [div_le_iff₀ hk0]
    have := (div_lt_iff₀ hε).mp hm
    dsimp [k] at this ⊢
    push_cast at this ⊢
    nlinarith
  refine Asymptotics.IsBigO.of_bound (C:ℝ) (eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right N 1 |>.trans hn)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1/2-ε ≤ 1/2-1/(k:ℝ))).trans ?_
  have hp : (0:ℝ) < ((2*k:ℕ):ℝ) := by positivity
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp).mp
  have he : (1/2-1/(k:ℝ))*((2*k:ℕ):ℝ) = ((k-2:ℕ):ℝ) := by
    push_cast [Nat.cast_sub (show 2 ≤ k by omega)]
    field_simp
  rw [← Real.rpow_mul (by positivity), he, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  exact_mod_cast hC n ((le_max_left N 1).trans hn)
