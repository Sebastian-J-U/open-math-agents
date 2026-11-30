import OMAStatements.S_mo_70427

open MvPolynomial

namespace OMAProof70427

noncomputable section

variable {n : ℕ}

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℝ

def mo (n : ℕ) : MonomialOrder (Fin n) := MonomialOrder.lex

def Dl (i : Fin n) (f : P n) : P n :=
  OMA.S_mo_70427.translate (Pi.single i 1) f - f

def DlL (i : Fin n) : P n →ₗ[ℝ] P n :=
  (aeval (fun j => X j + C ((Pi.single i (1:ℝ) : Fin n → ℝ) j))).toLinearMap - LinearMap.id

lemma DlL_apply (i : Fin n) (f : P n) : DlL i f = Dl i f := rfl

lemma Dl_eq (i : Fin n) (f : P n) :
    Dl i f = aeval (fun j => X j + C ((Pi.single i (1:ℝ) : Fin n → ℝ) j)) f - f := rfl

lemma Dl_monomial (i : Fin n) (β : Fin n →₀ ℕ) :
    Dl i (monomial β 1) = ∑ j ∈ Finset.range (β i),
      monomial (β.erase i + Finsupp.single i j) ((β i).choose j : ℝ) := by
  have hβ : β.erase i + Finsupp.single i (β i) = β := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h]
  have h1 : (monomial β (1:ℝ) : P n) = monomial (β.erase i) 1 * X i ^ (β i) := by
    rw [X_pow_eq_monomial, monomial_mul, one_mul, hβ]
  have h2 : aeval (fun j => X j + C ((Pi.single i (1:ℝ) : Fin n → ℝ) j))
      (monomial (β.erase i) (1:ℝ)) = (monomial (β.erase i) 1 : P n) := by
    rw [aeval_monomial, monomial_eq]
    simp only [map_one, one_mul, C_1]
    apply Finsupp.prod_congr
    intro j hj
    have : j ≠ i := by
      rw [Finsupp.support_erase] at hj
      exact Finset.ne_of_mem_erase hj
    simp [Pi.single_apply, this]
  have h3 : aeval (fun j => X j + C ((Pi.single i (1:ℝ) : Fin n → ℝ) j)) (X i : P n)
      = X i + 1 := by
    simp
  rw [Dl_eq, h1, map_mul, map_pow, h2, h3, add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  rw [mul_add, add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [X_pow_eq_monomial, ← map_natCast (C : ℝ →+* P n), C_apply, monomial_mul, monomial_mul]
  simp

lemma coeff_Dl_monomial (i : Fin n) (β γ : Fin n →₀ ℕ) :
    coeff γ (Dl i (monomial β 1)) = ∑ j ∈ Finset.range (β i),
      if β.erase i + Finsupp.single i j = γ then ((β i).choose j : ℝ) else 0 := by
  rw [Dl_monomial, coeff_sum]
  simp only [coeff_monomial]

lemma P1 (i : Fin n) (β γ : Fin n →₀ ℕ) (h : coeff γ (Dl i (monomial β 1)) ≠ 0) :
    γ + Finsupp.single i 1 ≤ β := by
  rw [coeff_Dl_monomial] at h
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hj' : j < β i := Finset.mem_range.mp hj
  have heq : β.erase i + Finsupp.single i j = γ := by
    by_contra hc
    simp [hc] at hne
  subst heq
  rw [Finsupp.le_def]
  intro t
  by_cases ht : t = i
  · subst ht; simp; omega
  · simp [Finsupp.erase_ne ht, Finsupp.single_apply, Ne.symm ht]

lemma P2 (i : Fin n) (β : Fin n →₀ ℕ) (hβ : β i ≠ 0) :
    coeff (β - Finsupp.single i 1) (Dl i (monomial β 1)) = (β i : ℝ) := by
  rw [coeff_Dl_monomial]
  have key : β - Finsupp.single i 1 = β.erase i + Finsupp.single i (β i - 1) := by
    ext t
    by_cases ht : t = i
    · subst ht; simp
    · simp [Finsupp.erase_ne ht, Finsupp.single_apply, Ne.symm ht]
  rw [key, Finset.sum_eq_single (β i - 1)]
  · rw [if_pos rfl]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hβ
    rw [hk]
    simp [Nat.choose_succ_self_right]
  · intro j _ hne
    rw [if_neg]
    intro h
    apply hne
    have := congrArg (fun g => g i) h
    simpa using this
  · intro h
    exfalso
    apply h
    simp
    omega

lemma coeff_Dl (i : Fin n) (f : P n) (γ : Fin n →₀ ℕ) :
    coeff γ (Dl i f) = ∑ β ∈ f.support, coeff β f * coeff γ (Dl i (monomial β 1)) := by
  conv_lhs => rw [f.as_sum]
  rw [← DlL_apply, map_sum, coeff_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [show (monomial β (coeff β f) : P n) = coeff β f • monomial β 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul, smul_eq_mul, DlL_apply]

lemma step (i : Fin n) (f : P n) (hf : f ≠ 0) (hi : (mo n).degree f i ≠ 0) :
    Dl i f ≠ 0 ∧ (mo n).degree (Dl i f) = (mo n).degree f - Finsupp.single i 1 := by
  set α := (mo n).degree f with hα
  set γ0 := α - Finsupp.single i 1 with hγ0
  have hαe : α = γ0 + Finsupp.single i 1 := by
    rw [hγ0, tsub_add_cancel_of_le]
    rw [Finsupp.single_le_iff]
    omega
  have A1 : ∀ γ, (mo n).toSyn γ0 < (mo n).toSyn γ → coeff γ (Dl i f) = 0 := by
    intro γ hγ
    rw [coeff_Dl]
    apply Finset.sum_eq_zero
    intro β hβ
    by_contra hne
    have h2 : coeff γ (Dl i (monomial β 1)) ≠ 0 := right_ne_zero_of_mul hne
    have h3 := P1 i β γ h2
    have h4 : (mo n).toSyn (γ + Finsupp.single i 1) ≤ (mo n).toSyn α :=
      le_trans ((mo n).toSyn_monotone h3) ((mo n).le_degree hβ)
    rw [hαe, map_add, map_add] at h4
    have := le_of_add_le_add_right h4
    exact absurd this (not_le.mpr hγ)
  have A2 : coeff γ0 (Dl i f) = coeff α f * (α i : ℝ) := by
    rw [coeff_Dl, Finset.sum_eq_single α]
    · rw [hγ0, P2 i α hi]
    · intro β hβ hne
      by_contra hc
      have h2 := P1 i β γ0 (right_ne_zero_of_mul hc)
      rw [← hαe] at h2
      have h5 : (mo n).toSyn α ≤ (mo n).toSyn β := (mo n).toSyn_monotone h2
      have h6 : (mo n).toSyn β ≤ (mo n).toSyn α := (mo n).le_degree hβ
      exact hne ((mo n).toSyn.injective (le_antisymm h6 h5))
    · intro h
      exfalso
      exact h ((mo n).degree_mem_support hf)
  have hlc : coeff α f ≠ 0 := by
    rw [hα]
    exact (mo n).coeff_degree_ne_zero_iff.mpr hf
  have hne : coeff γ0 (Dl i f) ≠ 0 := by
    rw [A2]
    exact mul_ne_zero hlc (by exact_mod_cast hi)
  have hD : Dl i f ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hne
    exact hne rfl
  refine ⟨hD, ?_⟩
  apply (mo n).toSyn.injective
  apply le_antisymm
  · rw [(mo n).degree_le_iff]
    intro c hc
    by_contra hlt
    rw [not_le] at hlt
    exact (mem_support_iff.mp hc) (A1 c hlt)
  · exact (mo n).le_degree (mem_support_iff.mpr hne)

def L (W : Submodule ℝ (P n)) : Set (Fin n →₀ ℕ) :=
  {α | ∃ f ∈ W, f ≠ 0 ∧ (mo n).degree f = α}

lemma L_mono {W W' : Submodule ℝ (P n)} (h : W ≤ W') : L W ⊆ L W' := by
  rintro α ⟨f, hf, hf0, rfl⟩
  exact ⟨f, h hf, hf0, rfl⟩

lemma L_step (W : Submodule ℝ (P n))
    (hW : ∀ a : Fin n → ℝ, ∀ f ∈ W, OMA.S_mo_70427.translate a f ∈ W)
    (α : Fin n →₀ ℕ) (hα : α ∈ L W) (i : Fin n) (hi : α i ≠ 0) :
    α - Finsupp.single i 1 ∈ L W := by
  obtain ⟨f, hf, hf0, rfl⟩ := hα
  obtain ⟨h1, h2⟩ := step i f hf0 hi
  exact ⟨Dl i f, W.sub_mem (hW _ f hf) hf, h1, h2⟩

lemma L_lower (W : Submodule ℝ (P n))
    (hW : ∀ a : Fin n → ℝ, ∀ f ∈ W, OMA.S_mo_70427.translate a f ∈ W) :
    ∀ α, α ∈ L W → ∀ β, β ≤ α → β ∈ L W := by
  intro α
  refine (wellFounded_lt (α := Fin n →₀ ℕ)).induction
    (C := fun α => α ∈ L W → ∀ β, β ≤ α → β ∈ L W) α ?_
  intro α ih hα β hβ
  by_cases heq : β = α
  · rw [heq]; exact hα
  · have hex : ∃ i, β i < α i := by
      by_contra hc
      push_neg at hc
      exact heq (le_antisymm hβ (Finsupp.le_def.mpr hc))
    obtain ⟨i, hi⟩ := hex
    have hi0 : α i ≠ 0 := by omega
    have hα' := L_step W hW α hα i hi0
    have hlt : α - Finsupp.single i 1 < α := by
      apply lt_of_le_of_ne tsub_le_self
      intro h
      have := congrArg (fun g => g i) h
      simp at this
      omega
    apply ih _ hlt hα' β
    rw [Finsupp.le_def]
    intro t
    by_cases ht : t = i
    · subst ht; simp; omega
    · simp [Finsupp.single_apply, Ne.symm ht]
      exact (Finsupp.le_def.mp hβ) t

lemma reduce (W W' : Submodule ℝ (P n)) (hle : W ≤ W') (hL : L W' ⊆ L W) : W' ≤ W := by
  have key : ∀ s : (mo n).syn, ∀ f ∈ W', (mo n).toSyn ((mo n).degree f) = s → f ∈ W := by
    intro s
    refine (wellFounded_lt (α := (mo n).syn)).induction
      (C := fun s => ∀ f ∈ W', (mo n).toSyn ((mo n).degree f) = s → f ∈ W) s ?_
    intro s ih f hf hs
    by_cases hf0 : f = 0
    · rw [hf0]; exact W.zero_mem
    obtain ⟨g, hg, hg0, hgd⟩ := hL ⟨f, hf, hf0, rfl⟩
    set c := (mo n).leadingCoeff f / (mo n).leadingCoeff g with hc
    set r := f - c • g with hr
    have hrW' : r ∈ W' := W'.sub_mem hf (W'.smul_mem c (hle hg))
    have hfr : f = r + c • g := by rw [hr]; abel
    rw [hfr]
    refine W.add_mem ?_ (W.smul_mem c hg)
    by_cases h0 : r = 0
    · rw [h0]; exact W.zero_mem
    apply ih ((mo n).toSyn ((mo n).degree r)) _ r hrW' rfl
    rw [← hs]
    have hlg : (mo n).leadingCoeff g ≠ 0 := (mo n).leadingCoeff_ne_zero_iff.mpr hg0
    have hcoef : coeff ((mo n).degree f) r = 0 := by
      have e1 : coeff ((mo n).degree f) g = (mo n).leadingCoeff g := by rw [← hgd]; rfl
      have e2 : coeff ((mo n).degree f) f = (mo n).leadingCoeff f := rfl
      rw [hr, coeff_sub, coeff_smul, smul_eq_mul, e1, e2, hc, div_mul_cancel₀ _ hlg, sub_self]
    have hle' : (mo n).toSyn ((mo n).degree r) ≤ (mo n).toSyn ((mo n).degree f) := by
      apply le_trans (mo n).degree_sub_le
      apply sup_le le_rfl
      exact le_trans (mo n).degree_smul_le (le_of_eq (by rw [hgd]))
    apply lt_of_le_of_ne hle'
    intro heq
    have h7 := (mo n).toSyn.injective heq
    rw [← h7] at hcoef
    exact h0 ((mo n).coeff_degree_eq_zero_iff.mp hcoef)
  intro f hf
  exact key _ f hf rfl

end

end OMAProof70427

open OMAProof70427 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70427.main) := by
  rintro ⟨n, V, hV, hS⟩
  have hstep : ∀ k, ∃ α, α ∈ L (V k) ∧ α ∉ L (V (k+1)) := by
    intro k
    by_contra hc
    push_neg at hc
    have h1 : V (k+1) ≤ V k := (hS (Nat.lt_succ_self k)).le
    have h2 := reduce (V (k+1)) (V k) h1 hc
    exact lt_irrefl _ (lt_of_lt_of_le (hS (Nat.lt_succ_self k)) h2)
  choose g hg using hstep
  obtain ⟨a, b, hab, hle⟩ := (wellQuasiOrdered_le (α := Fin n →₀ ℕ)) g
  have h1 : g b ∈ L (V (a+1)) := L_mono (hS.antitone (Nat.succ_le_of_lt hab)) (hg b).1
  exact (hg a).2 (L_lower (V (a+1)) (hV (a+1)) (g b) h1 (g a) hle)
