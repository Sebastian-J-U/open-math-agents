import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2

-- Step Erdos396.erdos_396.R5.H3.R2.H1: since 4 ((p+1)/2) <= 3p, depth r = 3K with K 3^r <= 4^r (as 64 >= 2 * 27) keeps the main terms below T/2, and the root and rounding terms below T/4 each for large T
-- Credit: @Sebastian-J-U

namespace OMA.H1Proof

open Finset

/-- For every K the depth 3K works: K 27^K <= 2^K 27^K = 54^K <= 64^K. -/
lemma depth_exists (K : ℕ) : K * 3 ^ (3 * K) ≤ 4 ^ (3 * K) := by
  have h1 : K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
  have h2 : (54 : ℕ) ^ K ≤ 64 ^ K := Nat.pow_le_pow_left (by norm_num) K
  calc K * 3 ^ (3 * K) = K * 27 ^ K := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ K * 27 ^ K := Nat.mul_le_mul_right _ h1
    _ = 54 ^ K := by rw [← mul_pow]; norm_num
    _ ≤ 64 ^ K := h2
    _ = 4 ^ (3 * K) := by rw [pow_mul]; norm_num

/-- One main term, scaled by K, is at most T. -/
lemma term_bound {K r p T : ℕ} (hp : 2 ≤ p) (hK : K * 3 ^ r ≤ 4 ^ r) :
    K * (T / p ^ (r + 1) * ((p + 1) / 2) ^ r) ≤ T := by
  have ha : 4 * ((p + 1) / 2) ≤ 3 * p := by omega
  have h1 : 4 ^ r * (K * ((p + 1) / 2) ^ r) ≤ 4 ^ r * p ^ r := by
    calc 4 ^ r * (K * ((p + 1) / 2) ^ r) = K * (4 * ((p + 1) / 2)) ^ r := by
          rw [mul_pow]; ring
      _ ≤ K * (3 * p) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha r)
      _ = (K * 3 ^ r) * p ^ r := by rw [mul_pow]; ring
      _ ≤ 4 ^ r * p ^ r := Nat.mul_le_mul_right _ hK
  have h2 : K * ((p + 1) / 2) ^ r ≤ p ^ r :=
    Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h3 : p ^ r ≤ p ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc K * (T / p ^ (r + 1) * ((p + 1) / 2) ^ r)
      = T / p ^ (r + 1) * (K * ((p + 1) / 2) ^ r) := by ring
    _ ≤ T / p ^ (r + 1) * p ^ (r + 1) := Nat.mul_le_mul_left _ (h2.trans h3)
    _ ≤ T := Nat.div_mul_le_self T _

/-- The square root term: 4 D sqrt (M T) <= T once T >= 16 D^2 M. -/
lemma sqrt_bound {M D T : ℕ} (hT : 16 * D ^ 2 * M ≤ T) :
    4 * D * Nat.sqrt (M * T) ≤ T := by
  have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
  have hsq : (4 * D * Nat.sqrt (M * T)) * (4 * D * Nat.sqrt (M * T)) ≤ T * T := by
    calc (4 * D * Nat.sqrt (M * T)) * (4 * D * Nat.sqrt (M * T))
        = 16 * D ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      _ ≤ 16 * D ^ 2 * (M * T) := Nat.mul_le_mul_left _ hs
      _ = (16 * D ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ hT
  exact Nat.mul_self_le_mul_self_iff.mp hsq

end OMA.H1Proof

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R5_H3_R2.H1
  intro P M D hP
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * D * (P.card + 1) := ⟨_, rfl⟩
  have hdepth : K * 3 ^ (3 * K) ≤ 4 ^ (3 * K) := OMA.H1Proof.depth_exists K
  generalize 3 * K = r at hdepth
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ p ∈ P, ((p + 1) / 2) ^ r := ⟨_, rfl⟩
  refine ⟨r, 16 * D ^ 2 * M + 4 * D * (1 + c), fun T hT => ?_⟩
  have hT1 : 16 * D ^ 2 * M ≤ T := le_trans (Nat.le_add_right _ _) hT
  have hT2 : 4 * D * (1 + c) ≤ T := le_trans (Nat.le_add_left _ _) hT
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r := ⟨_, rfl⟩
  have hmain : 2 * D * S ≤ T := by
    have hsum : ∑ p ∈ P, K * (T / p ^ (r + 1) * ((p + 1) / 2) ^ r) ≤ ∑ _p ∈ P, T :=
      Finset.sum_le_sum fun p hp => OMA.H1Proof.term_bound (hP p hp).two_le hdepth
    rw [← Finset.mul_sum, ← hS, Finset.sum_const, smul_eq_mul] at hsum
    have h4 : (P.card + 1) * (2 * D * S) ≤ (P.card + 1) * T := by
      calc (P.card + 1) * (2 * D * S) = K * S := by rw [hK]; ring
        _ ≤ P.card * T := hsum
        _ ≤ (P.card + 1) * T := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos _)
  have hroot := OMA.H1Proof.sqrt_bound (M := M) hT1
  have hsplit : ∑ p ∈ P, (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r = S + c := by
    rw [hS, hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsplit]
  nlinarith [hmain, hroot, hT2]
