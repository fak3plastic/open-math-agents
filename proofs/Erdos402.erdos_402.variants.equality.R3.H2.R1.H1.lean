import OMAReductions.R_Erdos402_erdos_402_variants_equality_R3_H2_R1
import Mathlib

namespace Erdos402Proto

def Lof : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 12
  | 5 => 60
  | 6 => 60
  | 7 => 420
  | 8 => 840
  | 9 => 2520
  | 10 => 2520
  | _ => 0

def divsOf : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [1, 2, 3, 6]
  | 4 => [1, 2, 3, 4, 6, 12]
  | 5 => [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
  | 6 => [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
  | 7 => [1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420]
  | 8 => [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 20, 21, 24, 28, 30, 35, 40, 42, 56, 60, 70, 84, 105, 120, 140, 168, 210, 280, 420, 840]
  | 9 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 24, 28, 30, 35, 36, 40, 42, 45, 56, 60, 63, 70, 72, 84, 90, 105, 120, 126, 140, 168, 180, 210, 252, 280, 315, 360, 420, 504, 630, 840, 1260, 2520]
  | 10 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 18, 20, 21, 24, 28, 30, 35, 36, 40, 42, 45, 56, 60, 63, 70, 72, 84, 90, 105, 120, 126, 140, 168, 180, 210, 252, 280, 315, 360, 420, 504, 630, 840, 1260, 2520]
  | _ => []

def pairOK (c a b : ℕ) : Bool :=
  decide (Nat.lcm a b ≤ c * a ∧ Nat.lcm a b ≤ c * b)

def validList (_c L : ℕ) (chosen : List ℕ) : Bool :=
  decide (chosen.toFinset.lcm id = L) &&
    chosen.all fun d => chosen.any fun e => decide (Nat.lcm d e ≠ L)

def allowedList (c : ℕ) (chosen : List ℕ) : Bool :=
  decide (chosen.toFinset = Finset.Icc 1 c) ||
    (decide (c = 4) && decide (chosen.toFinset = ({2, 3, 4, 6} : Finset ℕ)))

def dfs (fuel c L : ℕ) (cand chosen : List ℕ) : Bool :=
  match fuel with
  | 0 => if chosen.length = c then (!validList c L chosen || allowedList c chosen) else true
  | f + 1 =>
      match cand with
      | [] => if chosen.length = c then (!validList c L chosen || allowedList c chosen) else true
      | a :: rest =>
          if chosen.length = c then (!validList c L chosen || allowedList c chosen)
          else
            (dfs f c L rest chosen &&
              dfs f c L (rest.filter fun b => pairOK c a b) (chosen ++ [a]))

def check (c : ℕ) : Bool := dfs (divsOf c).length c (Lof c) (divsOf c) []

private lemma lcmUpto_eq_Lof {c : ℕ} (h1 : 1 ≤ c) (h10 : c ≤ 10) :
    Nat.lcmUpto c = Lof c := by
  interval_cases c <;> decide +kernel

private lemma divsOf_toFinset {c : ℕ} (h1 : 1 ≤ c) (h10 : c ≤ 10) :
    (divsOf c).toFinset = Nat.divisors (Lof c) := by
  interval_cases c <;> decide +kernel

private lemma mem_divsOf_iff {c d : ℕ} (h1 : 1 ≤ c) (h10 : c ≤ 10) :
    d ∈ divsOf c ↔ d ∣ Lof c := by
  have hL0 : Lof c ≠ 0 := by
    interval_cases c <;> decide
  rw [← List.mem_toFinset, divsOf_toFinset h1 h10, Nat.mem_divisors]
  simp [hL0]

private lemma divsOf_nodup {c : ℕ} (h1 : 1 ≤ c) (h10 : c ≤ 10) :
    (divsOf c).Nodup := by
  interval_cases c <;> decide +kernel

private lemma div_div_eq_of_dvd {L a : ℕ} (hL : 0 < L) (ha : a ∣ L) (ha0 : a ≠ 0) :
    L / (L / a) = a := by
  have hqpos : 0 < L / a := Nat.div_pos (Nat.le_of_dvd hL ha) (Nat.pos_of_ne_zero ha0)
  have h1 : (L / a) * a = L := Nat.div_mul_cancel ha
  have h2 : (L / a) * (L / (L / a)) = L := by
    exact Nat.mul_div_cancel' ⟨a, h1.symm⟩
  exact (Nat.mul_left_cancel hqpos (h1.trans h2.symm)).symm

private lemma rat_le_to_nat {A : Finset ℕ} (hA : A.Nonempty)
    {a b : ℕ} (h : (a : ℚ) / (A.card : ℚ) ≤ (Nat.gcd a b : ℚ)) :
    a ≤ A.card * Nat.gcd a b := by
  have hcpos : 0 < A.card := Finset.card_pos.mpr hA
  have hcQ : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast hcpos
  have hmul : (A.card : ℚ) * ((a : ℚ) / (A.card : ℚ)) ≤ (A.card : ℚ) * (Nat.gcd a b : ℚ) :=
    mul_le_mul_of_nonneg_left h hcQ.le
  have hleft : (A.card : ℚ) * ((a : ℚ) / (A.card : ℚ)) = (a : ℚ) := by
    field_simp [hcQ.ne']
  rw [hleft] at hmul
  exact_mod_cast hmul

private lemma divides_lcmUpto_of_gcd_eq_one
    (A : Finset ℕ) (hA0 : 0 ∉ A) (hAne : A.Nonempty) (hgcd : A.gcd id = 1)
    (hcond : ∀ a ∈ A, ∀ b ∈ A,
      (a : ℚ) / (A.card : ℚ) ≤ (Nat.gcd a b : ℚ))
    {a : ℕ} (ha : a ∈ A) : a ∣ Nat.lcmUpto A.card := by
  have hcpos : 0 < A.card := Finset.card_pos.mpr hAne
  have ha0 : a ≠ 0 := by
    intro h0
    apply hA0
    rw [← h0]
    exact ha
  have hL0 : Nat.lcmUpto A.card ≠ 0 := Nat.lcmUpto_ne_zero A.card
  rw [← Nat.factorization_le_iff_dvd ha0 hL0]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto _ hp]
    set e := a.factorization p with he
    have hpe_le : p ^ e ≤ A.card := by
      by_cases he0 : e = 0
      · rw [he0, pow_zero]
        exact Nat.succ_le_of_lt hcpos
      · have hpdvd : p ∣ a := Nat.dvd_of_factorization_pos he0
        have hex : ∃ b ∈ A, ¬ p ∣ b := by
          by_contra! h
          have hpgcd : p ∣ A.gcd id := (Finset.dvd_gcd_iff).2 (fun b hb => h b hb)
          rw [hgcd] at hpgcd
          exact hp.not_dvd_one hpgcd
        obtain ⟨b, hb, hpb⟩ := hex
        have hna : a ≤ A.card * Nat.gcd a b := rat_le_to_nat hAne (hcond a ha b hb)
        have hg_dvd_a : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
        have hp_not_dvd_g : ¬ p ∣ Nat.gcd a b := by
          intro h
          exact hpb (dvd_trans h (Nat.gcd_dvd_right a b))
        have hcop : Nat.Coprime (Nat.gcd a b) (p ^ e) := by
          exact ((hp.coprime_iff_not_dvd).2 hp_not_dvd_g).symm.pow_right e
        have hpe_dvd_a : p ^ e ∣ a := by
          rw [he]
          exact (hp.pow_dvd_iff_le_factorization ha0).2 le_rfl
        have ha_eq : p ^ e * (a / p ^ e) = a := Nat.mul_div_cancel' hpe_dvd_a
        have hapos : 0 < a := Nat.pos_of_ne_zero ha0
        have hqpos : 0 < a / p ^ e :=
          Nat.div_pos (Nat.le_of_dvd hapos hpe_dvd_a) (pow_pos hp.pos e)
        have hdiv : Nat.gcd a b ∣ a / p ^ e := by
          have htmp : Nat.gcd a b ∣ p ^ e * (a / p ^ e) := by
            rw [ha_eq]
            exact hg_dvd_a
          exact hcop.dvd_of_dvd_mul_left htmp
        have hg_le_q : Nat.gcd a b ≤ a / p ^ e := Nat.le_of_dvd hqpos hdiv
        have hle : p ^ e * (a / p ^ e) ≤ A.card * (a / p ^ e) := by
          rw [ha_eq]
          exact le_trans hna (Nat.mul_le_mul_left A.card hg_le_q)
        exact Nat.le_of_mul_le_mul_right hle hqpos
    exact Nat.le_log_of_pow_le hp.one_lt hpe_le
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
      Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma image_div_card {L : ℕ} {A : Finset ℕ} (hL : 0 < L)
    (hdiv : ∀ a ∈ A, a ∣ L) :
    (A.image (fun a => L / a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos (hdiv a ha) hL
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos (hdiv b hb) hL
  have hqpos : 0 < L / a := Nat.div_pos (Nat.le_of_dvd hL (hdiv a ha)) hapos
  have h1 : (L / a) * a = L := Nat.div_mul_cancel (hdiv a ha)
  change L / a = L / b at hab
  have h2 : (L / a) * b = L := by
    rw [hab]
    exact Nat.div_mul_cancel (hdiv b hb)
  exact Nat.mul_left_cancel hqpos (h1.trans h2.symm)

private lemma lcm_div_le_iff (c : ℕ) {L a d g l : ℕ}
    (ha0 : 0 < a) (hL0 : 0 < L)
    (had : a * d = L) (hgl : g * l = L) :
    l ≤ c * d ↔ a ≤ c * g := by
  constructor
  · intro h
    have h1 : (a * g) * l ≤ (a * g) * (c * d) := Nat.mul_le_mul_left (a * g) h
    have hleft : (a * g) * l = a * L := by
      rw [mul_assoc, hgl]
    have hright : (a * g) * (c * d) = (c * g) * L := by
      calc
        (a * g) * (c * d) = c * (g * (a * d)) := by ring
        _ = c * (g * L) := by rw [had]
        _ = (c * g) * L := by ring
    rw [hleft, hright] at h1
    exact Nat.le_of_mul_le_mul_right h1 hL0
  · intro h
    have h1 : a * l ≤ a * (c * d) := by
      calc
        a * l = l * a := by ring
        _ ≤ l * (c * g) := Nat.mul_le_mul_left l h
        _ = (c * g) * l := by ring
        _ = c * (g * l) := by ring
        _ = c * (a * d) := by rw [hgl, had]
        _ = a * (c * d) := by ring
    have h2 : l * a ≤ (c * d) * a := by
      rw [mul_comm l a, mul_comm (c * d) a]
      exact h1
    exact Nat.le_of_mul_le_mul_right h2 ha0

private lemma pair_lcm_iff (c : ℕ) {L a b : ℕ} (hL : 0 < L)
    (ha : a ∣ L) (hb : b ∣ L) :
    (a ≤ c * Nat.gcd a b ∧ b ≤ c * Nat.gcd a b) ↔
      (Nat.lcm (L / a) (L / b) ≤ c * (L / a) ∧
       Nat.lcm (L / a) (L / b) ≤ c * (L / b)) := by
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha hL
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hb hL
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b hapos
  have hgL : Nat.gcd a b ∣ L := dvd_trans (Nat.gcd_dvd_left a b) ha
  have hgl : Nat.gcd a b * Nat.lcm (L / a) (L / b) = L := by
    rw [Nat.div_lcm_eq_div_gcd ha hb]
    exact Nat.mul_div_cancel' hgL
  have h1 := lcm_div_le_iff c (L := L) (a := a) (d := L / a)
    (g := Nat.gcd a b) (l := Nat.lcm (L / a) (L / b))
    hapos hL (Nat.mul_div_cancel' ha) hgl
  have h2 := lcm_div_le_iff c (L := L) (a := b) (d := L / b)
    (g := Nat.gcd a b) (l := Nat.lcm (L / a) (L / b))
    hbpos hL (Nat.mul_div_cancel' hb) hgl
  constructor
  · rintro ⟨ha', hb'⟩
    exact ⟨h1.mpr ha', h2.mpr hb'⟩
  · rintro ⟨ha', hb'⟩
    exact ⟨h1.mp ha', h2.mp hb'⟩


private lemma image_div_lcm_eq_lcmUpto
    (A : Finset ℕ) (hA0 : 0 ∉ A)
    (hdiv : ∀ a ∈ A, a ∣ Nat.lcmUpto A.card)
    (hgcd : A.gcd id = 1) :
    (A.image (fun a => Nat.lcmUpto A.card / a)).lcm id = Nat.lcmUpto A.card := by
  set L := Nat.lcmUpto A.card with hLdef
  set D := A.image (fun a => L / a) with hDdef
  have hLpos : 0 < L := Nat.lcmUpto_pos A.card
  have hL0 : L ≠ 0 := Nat.lcmUpto_ne_zero A.card
  have hDpos : D.lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    have hapos : 0 < a := by
      by_contra h
      have haz : a = 0 := by omega
      exact hA0 (haz ▸ ha)
    exact (Nat.div_pos (Nat.le_of_dvd hLpos (hdiv a ha)) hapos).ne'
  apply Nat.dvd_antisymm
  · rw [Finset.lcm_dvd_iff]
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    exact ⟨a, (Nat.div_mul_cancel (hdiv a ha)).symm⟩
  · rw [← Nat.factorization_le_iff_dvd hL0 hDpos]
    intro p
    by_cases hp : p.Prime
    · rw [hLdef, Nat.factorization_lcmUpto _ hp]
      have hpowdvd : p ^ Nat.log p A.card ∣ D.lcm id := by
        have hex : ∃ a ∈ A, ¬ p ∣ a := by
          by_contra! h
          have hpgcd : p ∣ A.gcd id := (Finset.dvd_gcd_iff).2 (fun a ha => h a ha)
          rw [hgcd] at hpgcd
          exact hp.not_dvd_one hpgcd
        obtain ⟨a, ha, hpa⟩ := hex
        have hpdvdL : p ^ Nat.log p A.card ∣ L := by
          rw [hLdef, ← Nat.factorization_lcmUpto A.card hp]
          exact (hp.pow_dvd_iff_le_factorization hL0).2 le_rfl
        have hcop : Nat.Coprime (p ^ Nat.log p A.card) a :=
          Nat.Coprime.pow_left (Nat.log p A.card) ((hp.coprime_iff_not_dvd).2 hpa)
        have hLmul : a * (L / a) = L := Nat.mul_div_cancel' (hdiv a ha)
        have hpow_dvd_quot : p ^ Nat.log p A.card ∣ L / a := by
          exact hcop.dvd_of_dvd_mul_left (by rw [hLmul]; exact hpdvdL)
        have hdmem : L / a ∈ D := Finset.mem_image.mpr ⟨a, ha, rfl⟩
        exact dvd_trans hpow_dvd_quot (Finset.dvd_lcm hdmem)
      exact (hp.pow_dvd_iff_le_factorization hDpos).mp hpowdvd
    · rw [Nat.factorization_eq_zero_of_not_prime L hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma image_div_no_universal
    (A : Finset ℕ)
    (hdiv : ∀ a ∈ A, a ∣ Nat.lcmUpto A.card)
    (hno : ¬ ∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b) :
    ∀ d ∈ A.image (fun a => Nat.lcmUpto A.card / a),
      ∃ e ∈ A.image (fun a => Nat.lcmUpto A.card / a),
        Nat.lcm d e ≠ Nat.lcmUpto A.card := by
  set L := Nat.lcmUpto A.card with hLdef
  set D := A.image (fun a => L / a) with hDdef
  have hLpos : 0 < L := Nat.lcmUpto_pos A.card
  intro d hd
  by_contra! h
  rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
  apply hno
  refine ⟨a, ha, ?_⟩
  intro b hb
  have hbD : L / b ∈ D := Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hlcm : Nat.lcm (L / a) (L / b) = L := h (L / b) hbD
  have hdiv_eq := Nat.div_lcm_eq_div_gcd (hdiv a ha) (hdiv b hb)
  have hg_eq : L / Nat.gcd a b = L := by
    rw [← hdiv_eq]
    exact hlcm
  have hga : Nat.gcd a b ∣ L := dvd_trans (Nat.gcd_dvd_left a b) (hdiv a ha)
  have hg1 : Nat.gcd a b = 1 := by
    have hmul : Nat.gcd a b * (L / Nat.gcd a b) = L := Nat.mul_div_cancel' hga
    rw [hg_eq] at hmul
    exact Nat.mul_right_cancel hLpos (by simpa using hmul)
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  exact hg1


private def PairSet (c : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Nat.lcm a b ≤ c * a ∧ Nat.lcm a b ≤ c * b

private def ValidSet (_c L : ℕ) (S : Finset ℕ) : Prop :=
  S.lcm id = L ∧ ∀ d ∈ S, ∃ e ∈ S, Nat.lcm d e ≠ L

private def AllowedSet (c : ℕ) (S : Finset ℕ) : Prop :=
  S = Finset.Icc 1 c ∨ (c = 4 ∧ S = ({2, 3, 4, 6} : Finset ℕ))

private lemma pairOK_true_iff {c a b : ℕ} :
    pairOK c a b = true ↔ Nat.lcm a b ≤ c * a ∧ Nat.lcm a b ≤ c * b := by
  simp [pairOK]

private lemma validList_eq_true {c L : ℕ} {chosen : List ℕ} :
    validList c L chosen = true ↔ ValidSet c L chosen.toFinset := by
  unfold validList ValidSet
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro d hd
    rw [List.mem_toFinset] at hd
    obtain ⟨e, he, hne⟩ := List.any_eq_true.mp (h2 d hd)
    exact ⟨e, by rwa [List.mem_toFinset], by simpa using hne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro d hd
    have hdF : d ∈ chosen.toFinset := by rwa [List.mem_toFinset]
    obtain ⟨e, heF, hne⟩ := h2 d hdF
    rw [List.mem_toFinset] at heF
    exact List.any_eq_true.mpr ⟨e, heF, by simpa using hne⟩

private lemma allowedList_eq_true {c : ℕ} {chosen : List ℕ} :
    allowedList c chosen = true ↔ AllowedSet c chosen.toFinset := by
  unfold allowedList AllowedSet
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private lemma leaf_finish (c L : ℕ) (chosen : List ℕ) (S : Finset ℕ)
    (hch : chosen.Nodup) (hsub : chosen.toFinset ⊆ S)
    (hlen : chosen.length = c) (hcard : S.card = c)
    (hvalid : ValidSet c L S)
    (hleaf : (!validList c L chosen || allowedList c chosen) = true) :
    AllowedSet c S := by
  have heq : chosen.toFinset = S := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hch, hlen, hcard]
  have hv : validList c L chosen = true := by
    rw [validList_eq_true, heq]
    exact hvalid
  have ha : allowedList c chosen = true := by
    rw [hv] at hleaf
    simpa using hleaf
  rw [allowedList_eq_true, heq] at ha
  exact ha

private lemma dfs_sound (c L : ℕ) :
    ∀ (fuel : ℕ) (cand chosen : List ℕ) (S : Finset ℕ),
      cand.length ≤ fuel →
      cand.Nodup →
      chosen.Nodup →
      (∀ x ∈ cand, x ∉ chosen) →
      chosen.toFinset ⊆ S →
      S \ chosen.toFinset ⊆ cand.toFinset →
      S.card = c →
      PairSet c S →
      ValidSet c L S →
      dfs fuel c L cand chosen = true →
      AllowedSet c S := by
  intro fuel
  induction fuel with
  | zero =>
    intro cand chosen S hfuel hcand hch hdisj hsub hrem hcard hpair hvalid hdfs
    have hcandnil : cand = [] := by
      cases cand with
      | nil => rfl
      | cons a rest => simp at hfuel
    subst hcandnil
    have hSsub : S ⊆ chosen.toFinset := by
      intro x hxS
      by_contra hxch
      have hxrem : x ∈ S \ chosen.toFinset := Finset.mem_sdiff.mpr ⟨hxS, hxch⟩
      have := hrem hxrem
      simp at this
    have heq : chosen.toFinset = S := Finset.Subset.antisymm hsub hSsub
    have hlen : chosen.length = c := by
      rw [← List.toFinset_card_of_nodup hch, heq, hcard]
    have hleaf : (!validList c L chosen || allowedList c chosen) = true := by
      change (if chosen.length = c then
        (!validList c L chosen || allowedList c chosen) else true) = true at hdfs
      rwa [if_pos hlen] at hdfs
    exact leaf_finish c L chosen S hch hsub hlen hcard hvalid hleaf
  | succ fuel ih =>
    intro cand chosen S hfuel hcand hch hdisj hsub hrem hcard hpair hvalid hdfs
    cases cand with
    | nil =>
      have hSsub : S ⊆ chosen.toFinset := by
        intro x hxS
        by_contra hxch
        have hxrem : x ∈ S \ chosen.toFinset := Finset.mem_sdiff.mpr ⟨hxS, hxch⟩
        have := hrem hxrem
        simp at this
      have heq : chosen.toFinset = S := Finset.Subset.antisymm hsub hSsub
      have hlen : chosen.length = c := by
        rw [← List.toFinset_card_of_nodup hch, heq, hcard]
      have hleaf : (!validList c L chosen || allowedList c chosen) = true := by
        change (if chosen.length = c then
          (!validList c L chosen || allowedList c chosen) else true) = true at hdfs
        rwa [if_pos hlen] at hdfs
      exact leaf_finish c L chosen S hch hsub hlen hcard hvalid hleaf
    | cons a rest =>
      by_cases hlen : chosen.length = c
      · have heq : chosen.toFinset = S := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [List.toFinset_card_of_nodup hch, hlen, hcard]
        have hleaf : (!validList c L chosen || allowedList c chosen) = true := by
          change (if chosen.length = c then
            (!validList c L chosen || allowedList c chosen)
            else (dfs fuel c L rest chosen &&
              dfs fuel c L (rest.filter fun b => pairOK c a b) (chosen ++ [a]))) = true at hdfs
          rwa [if_pos hlen] at hdfs
        exact leaf_finish c L chosen S hch hsub hlen hcard hvalid hleaf
      · have hdfs' : (dfs fuel c L rest chosen &&
            dfs fuel c L (rest.filter fun b => pairOK c a b) (chosen ++ [a])) = true := by
          change (if chosen.length = c then
            (!validList c L chosen || allowedList c chosen)
            else (dfs fuel c L rest chosen &&
              dfs fuel c L (rest.filter fun b => pairOK c a b) (chosen ++ [a]))) = true at hdfs
          rwa [if_neg hlen] at hdfs
        rw [Bool.and_eq_true] at hdfs'
        obtain ⟨hskip, htake⟩ := hdfs'
        have hrestNodup : rest.Nodup := (List.nodup_cons.mp hcand).2
        have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hcand).1
        by_cases haS : a ∈ S
        · set newCand := rest.filter fun b => pairOK c a b with hnewcand
          set newChosen := chosen ++ [a] with hnewchosen
          have ha_not_chosen : a ∉ chosen := hdisj a (by simp)
          have hnewCandNodup : newCand.Nodup := hrestNodup.filter _
          have hnewChosenNodup : newChosen.Nodup := by
            rw [List.nodup_append]
            refine ⟨hch, by simp, ?_⟩
            intro x hx y hy
            simp at hy
            subst hy
            intro hxy
            subst hxy
            exact ha_not_chosen hx
          have hdisjNew : ∀ x ∈ newCand, x ∉ newChosen := by
            intro x hx
            rw [List.mem_filter] at hx
            have hxrest := hx.1
            have hxcand : x ∈ a :: rest := by simp [hxrest]
            have hxch : x ∉ chosen := hdisj x hxcand
            have hxa : x ≠ a := by
              intro h
              subst h
              exact ha_not_rest hxrest
            intro hmem
            rw [List.mem_append] at hmem
            rcases hmem with hmem | hmem
            · exact hxch hmem
            · simp at hmem
              exact hxa hmem
          have hsubNew : newChosen.toFinset ⊆ S := by
            rw [List.toFinset_append]
            intro x hx
            rw [Finset.mem_union] at hx
            rcases hx with hx | hx
            · exact hsub hx
            · rw [List.toFinset_cons, List.toFinset_nil] at hx
              simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
              simpa [hx] using haS
          have hremNew : S \ newChosen.toFinset ⊆ newCand.toFinset := by
            intro x hx
            rw [Finset.mem_sdiff] at hx
            obtain ⟨hxS, hxnot⟩ := hx
            have hxnotCh : x ∉ chosen.toFinset := by
              intro hxc
              apply hxnot
              rw [List.toFinset_append]
              exact Finset.mem_union_left _ hxc
            have hxrem : x ∈ (a :: rest).toFinset := hrem (Finset.mem_sdiff.mpr ⟨hxS, hxnotCh⟩)
            rw [List.toFinset_cons, Finset.mem_insert] at hxrem
            have hxnotA : x ≠ a := by
              intro hxa
              apply hxnot
              rw [List.toFinset_append]
              exact Finset.mem_union_right _ (by
                rw [List.toFinset_cons, List.toFinset_nil]
                simp [hxa])
            rcases hxrem with hxa | hxrest
            · exact absurd hxa hxnotA
            rw [List.mem_toFinset, List.mem_filter]
            refine ⟨?_, ?_⟩
            · exact List.mem_toFinset.mp hxrest
            · rw [pairOK_true_iff]
              exact hpair a haS x hxS
          have hfuelNew : newCand.length ≤ fuel := by
            have hrestLen : rest.length ≤ fuel := by
              have htmp := hfuel
              simp only [List.length_cons] at htmp
              omega
            have hfilt : newCand.length ≤ rest.length := List.length_filter_le _ _
            omega
          exact ih newCand newChosen S hfuelNew hnewCandNodup hnewChosenNodup hdisjNew
            hsubNew hremNew hcard hpair hvalid htake
        · have hdisjRest : ∀ x ∈ rest, x ∉ chosen := fun x hx => hdisj x (by simp [hx])
          have hremRest : S \ chosen.toFinset ⊆ rest.toFinset := by
            intro x hx
            rw [Finset.mem_sdiff] at hx
            obtain ⟨hxS, hxch⟩ := hx
            have hxrem := hrem (Finset.mem_sdiff.mpr ⟨hxS, hxch⟩)
            rw [List.toFinset_cons, Finset.mem_insert] at hxrem
            rcases hxrem with hxa | hxrest
            · exact absurd (hxa ▸ hxS) haS
            · exact hxrest
          have hfuelRest : rest.length ≤ fuel := by
            have htmp := hfuel
            simp only [List.length_cons] at htmp
            omega
          exact ih rest chosen S hfuelRest hrestNodup hch hdisjRest hsub hremRest
            hcard hpair hvalid hskip


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma check_true {c : ℕ} (hc1 : 1 ≤ c) (hc10 : c ≤ 10) : check c = true := by
  interval_cases c <;> decide +kernel

theorem main_target :
    ∀ (A : Finset ℕ), A.card ≤ 10 → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
      (∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) →
      (¬ ∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b) →
      A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
      A = {2, 3, 4, 6} := by
  intro A hcardle hA0 hAne hgcd hcond hno
  have hcpos : 0 < A.card := Finset.card_pos.mpr hAne
  have hc1 : 1 ≤ A.card := hcpos
  have hc10 : A.card ≤ 10 := hcardle
  let L := Nat.lcmUpto A.card
  have hLpos : 0 < L := Nat.lcmUpto_pos A.card
  have hLof : L = Lof A.card := lcmUpto_eq_Lof hc1 hc10
  have hdivA : ∀ a ∈ A, a ∣ L := by
    intro a ha
    exact divides_lcmUpto_of_gcd_eq_one A hA0 hAne hgcd hcond ha
  let D := A.image (fun a => L / a)
  have hDcard : D.card = A.card := image_div_card hLpos hdivA
  have hDsub : D ⊆ (divsOf A.card).toFinset := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    have hdvd : L / a ∣ L := by
      exact ⟨a, (Nat.div_mul_cancel (hdivA a ha)).symm⟩
    have hdvdOf : L / a ∣ Lof A.card := by
      simpa [hLof] using hdvd
    rw [List.mem_toFinset, mem_divsOf_iff hc1 hc10]
    exact hdvdOf
  have hPairD : PairSet A.card D := by
    intro d hd e he
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp he with ⟨b, hb, rfl⟩
    have hna : a ≤ A.card * Nat.gcd a b := rat_le_to_nat hAne (hcond a ha b hb)
    have hnb : b ≤ A.card * Nat.gcd a b := by
      simpa [Nat.gcd_comm] using rat_le_to_nat hAne (hcond b hb a ha)
    exact (pair_lcm_iff A.card hLpos (hdivA a ha) (hdivA b hb)).mp ⟨hna, hnb⟩
  have hValidD : ValidSet A.card L D := by
    refine ⟨?_, ?_⟩
    · exact image_div_lcm_eq_lcmUpto A hA0 hdivA hgcd
    · exact image_div_no_universal A hdivA hno
  have hcheck : check A.card = true := check_true hc1 hc10
  have hdfs : dfs (divsOf A.card).length A.card L (divsOf A.card) [] = true := by
    dsimp [check] at hcheck
    rw [hLof]
    exact hcheck
  have hAllowedD : AllowedSet A.card D := by
    apply dfs_sound A.card L (divsOf A.card).length (divsOf A.card) [] D
    · simp
    · exact divsOf_nodup hc1 hc10
    · simp
    · simp
    · simp
    · simpa using hDsub
    · exact hDcard
    · exact hPairD
    · exact hValidD
    · exact hdfs
  have hAeqD : A = D.image (fun d => L / d) := by
    ext x
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h0
        exact hA0 (h0 ▸ hx)
      refine Finset.mem_image.mpr ⟨L / x, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · exact div_div_eq_of_dvd hLpos (hdivA x hx) hx0
    · intro hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨d, hd, rfl⟩
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      have ha0 : a ≠ 0 := by
        intro h0
        exact hA0 (h0 ▸ ha)
      rw [div_div_eq_of_dvd hLpos (hdivA a ha) ha0]
      exact ha
  rcases hAllowedD with hD | ⟨hc4, hD⟩
  · left
    have himg : D.image (fun d => L / d) =
        (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) := by
      rw [hD]
      rfl
    conv_lhs => rw [hAeqD]
    rw [himg]
  · right
    have hL12 : L = 12 := by
      rw [hLof, hc4]
      decide +kernel
    have himg : D.image (fun d => L / d) = ({2, 3, 4, 6} : Finset ℕ) := by
      rw [hD, hL12]
      decide +kernel
    conv_lhs => rw [hAeqD]
    rw [himg]

end Erdos402Proto

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos402_erdos_402_variants_equality_R3_H2_R1.H1
  exact Erdos402Proto.main_target
