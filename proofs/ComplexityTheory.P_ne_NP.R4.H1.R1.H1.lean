import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1

-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H1 := by
  intro f g n m q h
  rw [div_lt_iff₀ (by positivity)]
  have hc : ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin m → Bool) =>
      let y := f (List.ofFn z.1)
      f (g (n, y, List.ofFn z.2)) = y).card : ℚ) =
      ∑ r : Fin m → Bool, ((Finset.univ.filter fun x : Fin n → Bool =>
        let y := f (List.ofFn x)
        f (g (n, y, List.ofFn r)) = y).card : ℚ) := by
    rw [← Nat.cast_sum, Nat.cast_inj]
    simp only [Finset.card_filter]
    exact Fintype.sum_prod_type_right _
  rw [hc]
  calc
    _ < ∑ _r : Fin m → Bool, q * (2 : ℚ) ^ n := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro r _
      exact (div_lt_iff₀ (by positivity)).mp (h r)
    _ = q * (2 : ℚ) ^ (n + m) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      ring
