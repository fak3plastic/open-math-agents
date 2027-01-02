import OMAReductions.R_Mahler32_mahler_conjecture_R1

open Filter

private noncomputable def f (x : ℝ) (n : ℕ) := Int.fract (x * (3/2 : ℝ)^n)

private lemma low (x : ℝ) : IsBoundedUnder (· ≥ ·) atTop (f x) :=
  isBoundedUnder_of ⟨0, fun _ => Int.fract_nonneg _⟩

private lemma up (x : ℝ) : IsBoundedUnder (· ≤ ·) atTop (f x) :=
  isBoundedUnder_of ⟨1, fun _ => (Int.fract_lt_one _).le⟩

theorem bound (x : ℝ) (hx : IsZNumber x) : Mahler32.Ω (3/2) ≤ 1/2 := by
  let T := {v : ℝ | ∃ y : ℝ, ∃ _ : 0 < y, limsup (f y) atTop - liminf (f y) atTop = v}
  have hT : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact sub_nonneg.mpr (liminf_le_limsup (up y) (low y))
  change sInf T ≤ _
  apply (csInf_le hT ⟨x,hx.1,rfl⟩).trans
  have hi : limsup (f x) atTop ≤ 1/2 :=
    limsup_le_of_le (low x).isCoboundedUnder_le
      ((eventually_ge_atTop 1).mono fun n hn => (hx.2 n hn).le)
  have lo : 0 ≤ liminf (f x) atTop :=
    le_liminf_of_le (up x).isCoboundedUnder_ge (Eventually.of_forall fun _ => Int.fract_nonneg _)
  exact (sub_le_self _ lo).trans hi

theorem OMA.solution : OMA.R_Mahler32_mahler_conjecture_R1.H2 := by
  intro h x hx
  exact h.not_ge (bound x hx)
