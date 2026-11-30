import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1

namespace OMA.UPW1052H2
open Finset

theorem odd_prime_two_dvd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ e := by
  have ho : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := ho
  exact ⟨k + 1, by omega⟩

theorem padic_eq_fac2 {n : ℕ} : n.factorization 2 = padicValNat 2 n :=
  Nat.factorization_def n Nat.prime_two

theorem two_pow_add_one_dvd {n : ℕ} (hpos : 0 < n) (hprod0 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) (h2m : 2 ∈ n.primeFactors) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hn0 : n ≠ 0 := hpos.ne'
  have h2 := h2m
  have hprod := hprod0
  rw [← Finset.mul_prod_erase _ _ h2, padic_eq_fac2] at hprod
  have h2a_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← padic_eq_fac2]
    exact Nat.ordProj_dvd n 2
  have hmul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2a_dvd]
  rw [hmul] at hprod
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) :=
    ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), by linarith only [hprod]⟩
  have ha_pos : 0 < padicValNat 2 n := by
    rw [← padic_eq_fac2]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
  have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha_pos
    refine ⟨2 ^ k, ?_⟩
    rw [hk, pow_add, pow_one]
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    hodd.coprime_two_left.symm.pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem sum_val2_odd {n : ℕ} (hpos : 0 < n) (hprod0 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) (h2m : 2 ∈ n.primeFactors) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := hpos.ne'
  have h2 := h2m
  have hprod := hprod0
  rw [← Finset.mul_prod_erase _ _ h2] at hprod
  have ha_pos : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
  have h2ne : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hprod_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac := congrArg (fun x => x.factorization 2) hprod
  rw [Nat.factorization_mul h2ne hprod_ne, Nat.factorization_mul (by decide) hn0,
    Nat.factorization_prod (fun _ _ => by positivity)] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hfac
  have h2odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha_pos
    rw [hk, pow_add, pow_one]
    intro ⟨m, hm⟩; omega
  rw [Nat.factorization_eq_zero_of_not_dvd h2odd, zero_add, padic_eq_fac2] at hfac
  omega

theorem card_odd_le {n : ℕ} (hpos : 0 < n) (hprod0 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) (h2m : 2 ∈ n.primeFactors) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hsum := sum_val2_odd hpos hprod0 h2m
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
        have hp2 := (Finset.mem_erase.mp hp).1
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (odd_prime_two_dvd hpp hp2)
  omega

theorem odd_prod_eq_rat {n : ℕ} (hpos : 0 < n) (hprod0 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) (h2m : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors.erase 2,
      (((p ^ n.factorization p : ℕ) : ℚ) + 1) / (p ^ n.factorization p : ℕ) =
    (2 * (2 ^ padicValNat 2 n : ℚ)) / ((2 ^ padicValNat 2 n : ℚ) + 1) := by
  have hn0 : n ≠ 0 := hpos.ne'
  have h2 := h2m
  have hprod := hprod0
  have hn_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hrat_all : ∏ p ∈ n.primeFactors,
      (((p ^ n.factorization p : ℕ) : ℚ) + 1) / (p ^ n.factorization p : ℕ) = 2 := by
    rw [Finset.prod_div_distrib]
    have hnum : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) = (2 * n : ℚ) := by
      have h' : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
        simpa [add_comm] using hprod
      exact_mod_cast h'
    have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_eq
    rw [hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2, padic_eq_fac2] at hrat_all
  have hpow_pos : (0 : ℚ) < (2 ^ padicValNat 2 n : ℚ) := by positivity
  have hden_ne : ((2 ^ padicValNat 2 n : ℚ) + 1) ≠ 0 := by linarith
  have hpow_ne : (2 ^ padicValNat 2 n : ℚ) ≠ 0 := hpow_pos.ne'
  have hcast : (((2 ^ padicValNat 2 n : ℕ) : ℚ) + 1) / ((2 ^ padicValNat 2 n : ℕ) : ℚ) =
      ((2 ^ padicValNat 2 n : ℚ) + 1) / (2 ^ padicValNat 2 n : ℚ) := by push_cast; rfl
  rw [hcast] at hrat_all
  field_simp at hrat_all ⊢
  linarith

theorem factor_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / b ≤ ((a : ℚ) + 1) / a := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast lt_of_lt_of_le ha hab
  have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ hbQ haQ]
  nlinarith

theorem weight_prod_bound {S A : Finset ℕ} {f g : ℕ → ℚ} {c : ℚ}
    (hc : 0 < c) (hf0 : ∀ p ∈ S, 0 ≤ f p)
    (hg : ∀ p ∈ A, c ≤ g p)
    (hfb : ∀ p ∈ S, (p ∈ A → f p ≤ g p) ∧ (p ∉ A → f p ≤ c)) :
    ∏ p ∈ S, f p ≤ (∏ p ∈ A, (g p / c)) * c ^ S.card := by
  classical
  let w : ℕ → ℚ := fun p => if p ∈ A then g p / c else 1
  have hw1 : ∀ p, 1 ≤ w p := by
    intro p
    dsimp only [w]
    split_ifs with hp
    · exact (one_le_div hc).mpr (hg p hp)
    · exact le_rfl
  have hstep : ∏ p ∈ S, f p ≤ ∏ p ∈ S, (w p * c) := by
    apply Finset.prod_le_prod hf0
    intro p hp
    dsimp only [w]
    split_ifs with hpA
    · rw [div_mul_cancel₀ _ hc.ne']
      exact (hfb p hp).1 hpA
    · rw [one_mul]
      exact (hfb p hp).2 hpA
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hstep
  have hw_le : ∏ p ∈ S, w p ≤ ∏ p ∈ A, (g p / c) := by
    have hsplit : ∏ p ∈ S, w p = (∏ p ∈ S ∩ A, w p) * (∏ p ∈ S \ A, w p) := by
      rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
    have hsdiff : ∏ p ∈ S \ A, w p = 1 :=
      Finset.prod_eq_one fun p hp => by simp [w, (Finset.mem_sdiff.mp hp).2]
    rw [hsplit, hsdiff, mul_one]
    have hsub : S ∩ A ⊆ A := Finset.inter_subset_right
    have hle1 := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => le_trans zero_le_one (hw1 p))
      (fun p _ _ => hw1 p)
    refine hle1.trans_eq ?_
    exact Finset.prod_congr rfl fun p hp => by simp [w, hp]
  exact hstep.trans (mul_le_mul_of_nonneg_right hw_le (pow_nonneg hc.le _))

theorem val2_eq_one_mod4 {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hv : (1 + p ^ e).factorization 2 = 1) : p ^ e % 4 = 1 := by
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := hodd
  by_contra hne
  have hmod3 : p ^ e % 4 = 3 := by omega
  have h4 : 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge2 : 2 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
  omega

theorem two_pow_ratio_ge {a b : ℕ} (hab : a ≤ b) :
    (2 * (2 ^ a : ℚ)) / ((2 ^ a : ℚ) + 1) ≤ (2 * (2 ^ b : ℚ)) / ((2 ^ b : ℚ) + 1) := by
  have h1 : (0 : ℚ) < (2 ^ a : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < (2 ^ b : ℚ) + 1 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hpow : (2 ^ a : ℚ) ≤ (2 ^ b : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hab
  nlinarith

theorem pow_ge_self_of_mem {n p : ℕ} (hn0 : n ≠ 0) (hp : p ∈ n.primeFactors) :
    p ≤ p ^ n.factorization p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpe : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  exact le_trans (by simp) (Nat.pow_le_pow_right hpp.pos hpe)

theorem factor_nonneg (x : ℕ) : 0 ≤ ((x : ℚ) + 1) / x := by positivity

/-- Theorem 1: Wall's lower bound `ω(n) ≥ 5` whenever `4 ≤ padicValNat 2 n`. -/
theorem sw_ge5_of_ge4 {n : ℕ} (hpos : 0 < n) (hprod0 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) (h2m : 2 ∈ n.primeFactors)
    (hge4 : 4 ≤ padicValNat 2 n) : 5 ≤ n.primeFactors.card := by
  classical
  have hn0 : n ≠ 0 := hpos.ne'
  have h2 := h2m
  let S := n.primeFactors.erase 2
  have hcardS : n.primeFactors.card = S.card + 1 := (Finset.card_erase_add_one h2).symm
  by_contra! hlt
  have hSc : S.card ≤ 3 := by omega
  let f : ℕ → ℚ := fun p => (((p ^ n.factorization p : ℕ) : ℚ) + 1) / (p ^ n.factorization p : ℕ)
  let g : ℕ → ℚ := fun p => ((p : ℚ) + 1) / p
  have hub := weight_prod_bound (S := S) (A := ({3, 5} : Finset ℕ)) (f := f) (g := g) (c := 8 / 7)
    (by norm_num) (fun p _ => factor_nonneg _)
    (fun p hp => by simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num [g])
    (fun p hp => by
      have hp_pf := Finset.mem_of_mem_erase hp
      have hpp := Nat.prime_of_mem_primeFactors hp_pf
      have hp2 := (Finset.mem_erase.mp hp).1
      have hpe := pow_ge_self_of_mem hn0 hp_pf
      constructor
      · intro _
        exact factor_le hpp.pos hpe
      · intro hnot
        have hp3 : p ≠ 3 := fun h' => hnot (by simp [h'])
        have hp5 : p ≠ 5 := fun h' => hnot (by simp [h'])
        have h7 : 7 ≤ p := by
          have := hpp.two_le
          by_contra! hlt7
          have : p = 4 ∨ p = 6 := by omega
          rcases this with rfl | rfl <;> exact absurd hpp (by decide)
        dsimp only [f]; exact (factor_le (by decide : 0 < 7) (h7.trans hpe)).trans_eq (by norm_num))
  have hpow : ((8 / 7 : ℚ)) ^ S.card ≤ (8 / 7 : ℚ) ^ 3 :=
    pow_le_pow_right₀ (by norm_num) hSc
  have hA : (∏ p ∈ ({3, 5} : Finset ℕ), (g p / (8 / 7))) = (4 / 3 / (8 / 7)) * (6 / 5 / (8 / 7)) := by
    simp [g]; norm_num
  have hbound : ∏ p ∈ S, f p ≤ 64 / 35 := by
    calc ∏ p ∈ S, f p ≤ (∏ p ∈ ({3, 5} : Finset ℕ), (g p / (8 / 7))) * (8 / 7) ^ S.card := hub
      _ ≤ (∏ p ∈ ({3, 5} : Finset ℕ), (g p / (8 / 7))) * (8 / 7) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow (Finset.prod_nonneg fun p hp => by
          simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num [g])
      _ = 64 / 35 := by rw [hA]; norm_num
  have hrat := odd_prod_eq_rat hpos hprod0 h2m
  have hlo : (32 / 17 : ℚ) ≤ ∏ p ∈ S, f p := by
    rw [hrat]
    have := two_pow_ratio_ge hge4
    norm_num at this
    exact this
  linarith


end OMA.UPW1052H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1.H2 := by
  intro n hn h5
  obtain ⟨hpos, hprod⟩ := hn
  have h2 : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
    exact dvd_of_one_le_padicValNat (by omega)
  exact ⟨OMA.UPW1052H2.sw_ge5_of_ge4 hpos hprod h2 (by omega),
    OMA.UPW1052H2.two_pow_add_one_dvd hpos hprod h2,
    OMA.UPW1052H2.card_odd_le hpos hprod h2⟩
