import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R40.H2.R1.H2: greedy choice of shifts, each keeps at most a fraction (2N - |A|)/(2N) uncovered, then a Bernoulli bound in the naturals
-- Credit: @Sebastian-J-U

namespace OMACoverShift

open Finset

/-- For x in [1, N], exactly |A| shifts t below 2N satisfy x + t = a + N with a in A. -/
lemma fiber_card (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (x : ℕ) (hx : x ∈ Icc 1 N) :
    ((range (2 * N)).filter (fun t => ∃ a ∈ A, x + t = a + N)).card = A.card := by
  have hx' := mem_Icc.mp hx
  have e : (range (2 * N)).filter (fun t => ∃ a ∈ A, x + t = a + N)
      = A.image (fun a => a + (N - x)) := by
    ext t
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨-, a, ha, h⟩
      exact ⟨a, ha, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' := mem_Icc.mp (hA ha)
      exact ⟨by omega, a, ha, by omega⟩
  rw [e, card_image_of_injective _ (add_left_injective _)]

/-- Averaging: some shift covers at least |U| |A| / (2N) points of U. -/
lemma avg (N : ℕ) (A U : Finset ℕ) (hA : A ⊆ Icc 1 N) (hU : U ⊆ Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ 2 * N * (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · refine ⟨0, ?_⟩
    have h := card_le_card hU
    rw [Nat.card_Icc, hN] at h
    have h0 : U.card = 0 := by omega
    rw [h0, zero_mul]
    exact Nat.zero_le _
  · have hx : ∀ x ∈ U,
        (∑ t ∈ range (2 * N), if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := by
      intro x hx
      rw [← card_filter]
      exact fiber_card N A hA x (hU hx)
    have hsum : ∑ t ∈ range (2 * N), (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card
        = U.card * A.card := by
      simp_rw [card_filter]
      rw [sum_comm, sum_congr rfl hx, sum_const, smul_eq_mul]
    have e1 : ∑ _t ∈ range (2 * N), U.card * A.card = 2 * N * (U.card * A.card) := by
      rw [sum_const, card_range, smul_eq_mul]
    have e2 : ∑ t ∈ range (2 * N), 2 * N * (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card
        = 2 * N * (U.card * A.card) := by
      rw [← hsum, mul_sum]
    have hle : ∑ _t ∈ range (2 * N), U.card * A.card
        ≤ ∑ t ∈ range (2 * N), 2 * N * (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card := by
      rw [e1, e2]
    obtain ⟨t, -, ht⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) hle
    exact ⟨t, ht⟩

/-- Greedy: n shifts leave at most N d^n / (2N)^n points uncovered, where d = 2N - |A|. -/
lemma greedy (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (d : ℕ) (hd : A.card + d = 2 * N)
    (n : ℕ) : ∃ t : Fin n → ℕ,
      (2 * N) ^ n * ((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N)).card
        ≤ N * d ^ n := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t0, ht0⟩ := avg N A ((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N))
      hA (filter_subset _ _)
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Icc 1 N).filter (fun x => ∀ c : Fin (n + 1),
          ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) c = a + N)
        = ((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N)).filter
            (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x
      simp only [mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit : (((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N)).filter
          (fun x => ∃ a ∈ A, x + t0 = a + N)).card
        + (((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N)).filter
          (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card
        = ((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N)).card :=
      card_filter_add_card_filter_not _
    set U := (Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N) with hU
    have h4 : 2 * N * (U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card
        + 2 * N * (U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card
        = 2 * N * U.card := by rw [← mul_add, hsplit]
    have h3 : U.card * A.card + U.card * d = U.card * (2 * N) := by rw [← mul_add, hd]
    have hstep : 2 * N * (U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card ≤ U.card * d := by
      nlinarith [ht0, h3, h4]
    calc (2 * N) ^ (n + 1) * (U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card
        = (2 * N) ^ n * (2 * N * (U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card) := by
          ring
      _ ≤ (2 * N) ^ n * (U.card * d) := Nat.mul_le_mul_left _ hstep
      _ = ((2 * N) ^ n * U.card) * d := by ring
      _ ≤ (N * d ^ n) * d := Nat.mul_le_mul_right _ ht
      _ = N * d ^ (n + 1) := by ring

/-- Bernoulli in the naturals. -/
lemma bern (s : ℕ) : ∀ n : ℕ, s ^ (n + 1) + (n + 1) * s ^ n ≤ (s + 1) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (s + 1) ih
    have e1 : s ^ (n + 1 + 1) = s ^ (n + 1) * s := pow_succ _ _
    have e2 : (s + 1) ^ (n + 1 + 1) = (s + 1) ^ (n + 1) * (s + 1) := pow_succ _ _
    have e3 : s ^ (n + 1) = s ^ n * s := pow_succ _ _
    rw [e1, e2]
    rw [e3] at h ⊢
    nlinarith [h, Nat.zero_le (n * s ^ n), Nat.zero_le (s ^ n)]

/-- 4^j s^k < (s+1)^k for k = 2 (s+1) (j+1). -/
lemma key (s j : ℕ) (hs : 1 ≤ s) :
    4 ^ j * s ^ ((s + 1) * 2 * (j + 1)) < (s + 1) ^ ((s + 1) * 2 * (j + 1)) := by
  have hb := bern s s
  have hss : 0 < s ^ s := pow_pos hs s
  have h1 : 2 * s ^ (s + 1) < (s + 1) ^ (s + 1) := by
    have e : s ^ (s + 1) = s ^ s * s := pow_succ _ _
    rw [e] at hb ⊢
    nlinarith [hb, hss]
  have h2 : 4 * (s ^ (s + 1)) ^ 2 < ((s + 1) ^ (s + 1)) ^ 2 := by
    have h := Nat.pow_lt_pow_left h1 (two_ne_zero)
    calc 4 * (s ^ (s + 1)) ^ 2 = (2 * s ^ (s + 1)) ^ 2 := by ring
      _ < _ := h
  have es : s ^ ((s + 1) * 2 * (j + 1)) = ((s ^ (s + 1)) ^ 2) ^ (j + 1) := by
    rw [pow_mul, pow_mul]
  have es' : (s + 1) ^ ((s + 1) * 2 * (j + 1)) = (((s + 1) ^ (s + 1)) ^ 2) ^ (j + 1) := by
    rw [pow_mul, pow_mul]
  rw [es, es']
  calc 4 ^ j * ((s ^ (s + 1)) ^ 2) ^ (j + 1) ≤ 4 ^ (j + 1) * ((s ^ (s + 1)) ^ 2) ^ (j + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    _ = (4 * (s ^ (s + 1)) ^ 2) ^ (j + 1) := by rw [mul_pow]
    _ < (((s + 1) ^ (s + 1)) ^ 2) ^ (j + 1) := Nat.pow_lt_pow_left h2 (Nat.succ_ne_zero j)

theorem cover (j q : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 (4 ^ j)) (hq : 4 ^ j ≤ q * A.card) :
    ∃ t : Fin (4 * q * (j + 1)) → ℕ, ∀ x ∈ Icc 1 (4 ^ j),
      ∃ c, ∃ a ∈ A, x + t c = a + 4 ^ j := by
  obtain ⟨N, hN⟩ : ∃ N, N = 4 ^ j := ⟨_, rfl⟩
  rw [← hN] at hA hq ⊢
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by norm_num)
  have hm : A.card ≤ N := by simpa using card_le_card hA
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hq
      omega
    · exact h
  obtain ⟨d, hd⟩ : ∃ d, A.card + d = 2 * N := ⟨2 * N - A.card, by omega⟩
  obtain ⟨t, ht⟩ := greedy N A hA d hd (4 * q * (j + 1))
  obtain ⟨s, hs⟩ : ∃ s, s + 1 = 2 * q := ⟨2 * q - 1, by omega⟩
  have hs1 : 1 ≤ s := by omega
  have hdq : d * (s + 1) ≤ 2 * N * s := by
    have h1 : A.card * (s + 1) + d * (s + 1) = 2 * N * (s + 1) := by rw [← add_mul, hd]
    have h2 : 2 * N ≤ A.card * (s + 1) := by
      rw [hs]
      nlinarith [hq]
    nlinarith [h1, h2]
  have hk : 4 * q * (j + 1) = (s + 1) * 2 * (j + 1) := by rw [hs]; ring
  have hL : N * s ^ (4 * q * (j + 1)) < (s + 1) ^ (4 * q * (j + 1)) := by
    rw [hk, hN]
    exact key s j hs1
  have hmain : N * d ^ (4 * q * (j + 1)) < (2 * N) ^ (4 * q * (j + 1)) := by
    have h : (s + 1) ^ (4 * q * (j + 1)) * (N * d ^ (4 * q * (j + 1)))
        < (s + 1) ^ (4 * q * (j + 1)) * (2 * N) ^ (4 * q * (j + 1)) := by
      calc (s + 1) ^ (4 * q * (j + 1)) * (N * d ^ (4 * q * (j + 1)))
          = N * (d * (s + 1)) ^ (4 * q * (j + 1)) := by rw [mul_pow]; ring
        _ ≤ N * (2 * N * s) ^ (4 * q * (j + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdq _)
        _ = (2 * N) ^ (4 * q * (j + 1)) * (N * s ^ (4 * q * (j + 1))) := by
          rw [mul_pow (2 * N) s]; ring
        _ < (2 * N) ^ (4 * q * (j + 1)) * (s + 1) ^ (4 * q * (j + 1)) :=
          mul_lt_mul_of_pos_left hL (by positivity)
        _ = (s + 1) ^ (4 * q * (j + 1)) * (2 * N) ^ (4 * q * (j + 1)) := mul_comm _ _
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
  have hzero : ((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N)).card = 0 := by
    have h' : (2 * N) ^ (4 * q * (j + 1))
          * ((Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N)).card
        < (2 * N) ^ (4 * q * (j + 1)) * 1 := by
      rw [mul_one]
      exact lt_of_le_of_lt ht hmain
    have h'' := lt_of_mul_lt_mul_left h' (Nat.zero_le _)
    omega
  refine ⟨t, fun x hx => ?_⟩
  by_contra hno
  have hmem : x ∈ (Icc 1 N).filter (fun x => ∀ c, ¬ ∃ a ∈ A, x + t c = a + N) := by
    rw [mem_filter]
    exact ⟨hx, fun c hc => hno ⟨c, hc⟩⟩
  rw [card_eq_zero] at hzero
  rw [hzero] at hmem
  simp at hmem

end OMACoverShift

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1.H2
  intro j q A hA hq
  exact OMACoverShift.cover j q A hA hq
