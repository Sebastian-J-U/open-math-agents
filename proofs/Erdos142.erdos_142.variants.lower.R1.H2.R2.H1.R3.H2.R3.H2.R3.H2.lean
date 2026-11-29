import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R3.H2.R3.H2: three colours on Fin 12 with no monochromatic r, r + s, r + s + s for s nonzero, applied digit by digit to the first k base-12 digits of a, then induction on k.
-- Credit: @Sebastian-J-U

namespace OMAStepE142R3H2

/-- The residue of a natural number modulo 12, as an element of Fin 12. -/
def res (a : ℕ) : Fin 12 := ⟨a % 12, Nat.mod_lt _ (by norm_num)⟩

lemma res_add (a b : ℕ) : res (a + b) = res a + res b := by
  apply Fin.ext
  simp only [res, Fin.val_add]
  omega

lemma res_eq_zero (t : ℕ) (h : res t = 0) : 12 ∣ t := by
  have h' : t % 12 = 0 := congrArg Fin.val h
  exact Nat.dvd_of_mod_eq_zero h'

/-- Colours of the residues 0, 1, ..., 11. -/
def g (r : Fin 12) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD r.val 0

lemma g_lt : ∀ r : Fin 12, g r < 3 := by decide

set_option maxRecDepth 8000 in
lemma g_noAP : ∀ r s : Fin 12, g r = g (r + s) → g (r + s) = g (r + s + s) → s = 0 := by
  decide

/-- Colour of a read off its first k digits in base 12, packed in base 3. -/
def col : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => g (res a) + 3 * col k (a / 12)

lemma col_lt (k : ℕ) : ∀ a : ℕ, col k a < 3 ^ k := by
  induction k with
  | zero => intro a; simp [col]
  | succ k ih =>
    intro a
    have h1 := g_lt (res a)
    have h2 := ih (a / 12)
    simp only [col]
    rw [pow_succ]
    omega

lemma col_ap (k : ℕ) : ∀ a t : ℕ, col k a = col k (a + t) →
    col k (a + t) = col k (a + 2 * t) → 12 ^ k ∣ t := by
  induction k with
  | zero => intro a t _ _; simp
  | succ k ih =>
    intro a t h1 h2
    simp only [col] at h1 h2
    have b0 := g_lt (res a)
    have b1 := g_lt (res (a + t))
    have b2 := g_lt (res (a + 2 * t))
    have d1 : g (res a) = g (res (a + t)) := by omega
    have d2 : g (res (a + t)) = g (res (a + 2 * t)) := by omega
    have v1 : col k (a / 12) = col k ((a + t) / 12) := by omega
    have v2 : col k ((a + t) / 12) = col k ((a + 2 * t) / 12) := by omega
    have e1 : res (a + t) = res a + res t := res_add a t
    have e2 : res (a + 2 * t) = res a + res t + res t := by
      rw [show a + 2 * t = a + t + t by ring, res_add, res_add]
    rw [e1] at d1 d2
    rw [e2] at d2
    have hz := g_noAP (res a) (res t) d1 d2
    obtain ⟨u, rfl⟩ := res_eq_zero t hz
    have q1 : (a + 12 * u) / 12 = a / 12 + u := by omega
    have q2 : (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u := by omega
    rw [q1] at v1 v2
    rw [q2] at v2
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 12 (ih (a / 12) u v1 v2)

end OMAStepE142R3H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3.H2
  intro k
  exact ⟨fun a => ⟨OMAStepE142R3H2.col k a, OMAStepE142R3H2.col_lt k a⟩,
    fun a t h1 h2 => OMAStepE142R3H2.col_ap k a t (congrArg Fin.val h1) (congrArg Fin.val h2)⟩
