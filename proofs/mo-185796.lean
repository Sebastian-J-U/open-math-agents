import OMAStatements.S_mo_185796
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMAProof185796

noncomputable section
open Classical

def chi {n : ℕ} (U : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ U, (if x i = true then (-1 : ℝ) else 1)

def Ev {n : ℕ} (j : Fin n) : Set (Fin n → Bool) := {x | x j = false}

def NF {n : ℕ} (I : Set (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun U => U ∉ I)

def eps {n : ℕ} (I : Set (Finset (Fin n))) : ℝ := 1 / (2 * (((NF I).card : ℝ) + 1))

def wt {n : ℕ} (I : Set (Finset (Fin n))) (x : Fin n → Bool) : ℝ :=
  (1/2 : ℝ)^n * (1 + eps I * ∑ U ∈ NF I, chi U x)

def mu {n : ℕ} (I : Set (Finset (Fin n))) : Measure (Fin n → Bool) :=
  ∑ x, ENNReal.ofReal (wt I x) • Measure.dirac x

lemma chi_abs {n : ℕ} (U : Finset (Fin n)) (x : Fin n → Bool) : |chi U x| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> simp

lemma chi_ge {n : ℕ} (U : Finset (Fin n)) (x : Fin n → Bool) : -1 ≤ chi U x := by
  have := neg_abs_le (chi U x)
  rw [chi_abs] at this
  exact this

lemma chi_empty {n : ℕ} (x : Fin n → Bool) : chi ∅ x = 1 := by
  simp [chi]

lemma key {n : ℕ} (T U : Finset (Fin n)) :
    ∑ x : Fin n → Bool, (if (∀ j ∈ T, x j = false) then (1/2 : ℝ)^n * chi U x else 0)
      = if U ⊆ T then (1/2 : ℝ)^T.card else 0 := by
  have h1 : ∀ x : Fin n → Bool,
      (if (∀ j ∈ T, x j = false) then (1/2 : ℝ)^n * chi U x else 0)
      = ∏ i, ((if (i ∈ T → x i = false) then (1:ℝ) else 0) *
          (if i ∈ U then (if x i = true then (-1:ℝ) else 1) else 1) * (1/2)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_boole,
      Fintype.prod_ite_mem, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold chi
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun x _ => h1 x)]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if (i ∈ T → b = false) then (1:ℝ) else 0) *
          (if i ∈ U then (if b = true then (-1:ℝ) else 1) else 1) * (1/2))]
  by_cases hUT : U ⊆ T
  · rw [if_pos hUT, show (1/2:ℝ)^T.card = ∏ i, (if i ∈ T then (1/2:ℝ) else 1) by
      rw [Fintype.prod_ite_mem, Finset.prod_const]]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ T
    · norm_num [hi]
    · have hu : i ∉ U := fun h => hi (hUT h)
      norm_num [hi, hu]
  · rw [if_neg hUT]
    obtain ⟨i, hiU, hiT⟩ := Finset.not_subset.mp hUT
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Fintype.sum_bool]
    norm_num [hiU, hiT]

lemma wt_nonneg {n : ℕ} (I : Set (Finset (Fin n))) (x : Fin n → Bool) : 0 ≤ wt I x := by
  unfold wt
  apply mul_nonneg (by positivity)
  have hS : -((NF I).card : ℝ) ≤ ∑ U ∈ NF I, chi U x := by
    have := Finset.sum_le_sum (fun U (_ : U ∈ NF I) => chi_ge U x)
    simpa using this
  have he : 0 ≤ eps I := by unfold eps; positivity
  have he2 : eps I * ((NF I).card : ℝ) ≤ 1 := by
    unfold eps
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hS he]

lemma mu_apply {n : ℕ} (I : Set (Finset (Fin n))) (B : Set (Fin n → Bool)) :
    mu I B = ENNReal.ofReal (∑ x, if x ∈ B then wt I x else 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by
    split_ifs
    · exact wt_nonneg I x
    · exact le_refl 0)]
  unfold mu
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  by_cases hx : x ∈ B <;> simp [hx]

lemma mu_inter {n : ℕ} (I : Set (Finset (Fin n))) (T : Finset (Fin n)) :
    mu I (⋂ j ∈ T, Ev j) = ENNReal.ofReal ((1/2 : ℝ)^T.card *
      (1 + eps I * (((NF I).filter (fun U => U ⊆ T)).card : ℝ))) := by
  rw [mu_apply]
  congr 1
  have hmem : ∀ x : Fin n → Bool, (x ∈ ⋂ j ∈ T, Ev j) ↔ ∀ j ∈ T, x j = false := by
    intro x
    simp [Ev]
  have h2 : ∀ x : Fin n → Bool, (if x ∈ ⋂ j ∈ T, Ev j then wt I x else 0) =
      (if (∀ j ∈ T, x j = false) then (1/2 : ℝ)^n * chi ∅ x else 0) +
      eps I * ∑ U ∈ NF I, (if (∀ j ∈ T, x j = false) then (1/2 : ℝ)^n * chi U x else 0) := by
    intro x
    by_cases hx : ∀ j ∈ T, x j = false
    · have hx' : x ∈ ⋂ j ∈ T, Ev j := (hmem x).mpr hx
      simp only [if_pos hx, if_pos hx']
      rw [chi_empty, ← Finset.mul_sum]
      unfold wt
      ring
    · have hx' : x ∉ ⋂ j ∈ T, Ev j := fun h => hx ((hmem x).mp h)
      simp only [if_neg hx, if_neg hx']
      simp
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm, key]
  simp only [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.empty_subset, if_true]
  ring

lemma cnt_zero_iff {n : ℕ} (I : Set (Finset (Fin n))) (T : Finset (Fin n)) :
    ((NF I).filter (fun U => U ⊆ T)).card = 0 ↔ ∀ U ⊆ T, U ∈ I := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [NF, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h U hU
    by_contra hc
    exact h hc hU
  · intro h U hU hUT
    exact hU (h U hUT)

lemma mu_inter_eq_iff {n : ℕ} (I : Set (Finset (Fin n))) (T : Finset (Fin n)) :
    mu I (⋂ j ∈ T, Ev j) = ENNReal.ofReal ((1/2:ℝ)^T.card) ↔ ∀ U ⊆ T, U ∈ I := by
  have hε : 0 < eps I := by unfold eps; positivity
  rw [mu_inter, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), ← cnt_zero_iff]
  constructor
  · intro h
    have h' : (1/2:ℝ)^T.card * (eps I * (((NF I).filter (fun U => U ⊆ T)).card : ℝ)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h' with h3 | h3
    · exfalso
      have : (0:ℝ) < (1/2)^T.card := by positivity
      linarith
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · exact_mod_cast h4
  · intro h
    rw [h]
    simp

end

end OMAProof185796

open OMAProof185796 in
theorem OMA.solution : type_of% @OMA.S_mo_185796.main := by
  intro n I hI h1
  classical
  have hEvm : ∀ j : Fin n, MeasurableSet (Ev j) := fun j => (Set.toFinite _).measurableSet
  have hsing : ∀ j : Fin n, mu I (Ev j) = ENNReal.ofReal (1/2) := by
    intro j
    have := (mu_inter_eq_iff I {j}).mpr (fun U hU => h1 U (by
      simpa using Finset.card_le_card hU))
    simpa using this
  refine ⟨Fin n → Bool, inferInstance, mu I, Ev, ?_, hEvm, ?_, ?_, ?_⟩
  · constructor
    have := (mu_inter_eq_iff I ∅).mpr (fun U hU => h1 U (by simp [Finset.subset_empty.mp hU]))
    simpa using this
  · intro i j hij
    by_contra hne
    have hx : (fun k => decide (k = j)) ∈ Ev i := by simp [Ev, hne]
    rw [hij] at hx
    simp [Ev] at hx
  · intro i
    rw [hsing]
    constructor
    · simp
    · rw [ENNReal.ofReal_lt_one]
      norm_num
  · intro S
    rw [iIndepSet_iff_meas_biInter (fun i => hEvm _)]
    have hmap : ∀ s : Finset S, (⋂ i ∈ s, Ev (i : Fin n)) =
        ⋂ j ∈ s.map (Function.Embedding.subtype _), Ev j := by
      intro s
      ext x
      simp [Set.mem_iInter]
    have hprod : ∀ s : Finset S, ∏ i ∈ s, mu I (Ev (i : Fin n)) =
        ENNReal.ofReal ((1/2:ℝ)^(s.map (Function.Embedding.subtype _)).card) := by
      intro s
      simp only [hsing, Finset.prod_const, Finset.card_map]
      rw [ENNReal.ofReal_pow (by norm_num)]
    simp only [hmap, hprod, mu_inter_eq_iff]
    constructor
    · intro hS s U hU
      apply hI S hS
      intro u hu
      have := hU hu
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at this
      obtain ⟨a, _, rfl⟩ := this
      exact a.2
    · intro h
      apply h Finset.univ S
      intro u hu
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
      exact ⟨⟨u, hu⟩, rfl⟩
