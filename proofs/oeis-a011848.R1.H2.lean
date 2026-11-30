import OMAReductions.R_oeis_a011848_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a011848_R1.H2 := by
  intro k hk
  have h : OMA.S_oeis_a011848.edges k < OMA.S_oeis_a011848.triangular (2 - 2) := hk.2
  have h0 : OMA.S_oeis_a011848.triangular (2 - 2) = 0 := by
    simp [OMA.S_oeis_a011848.triangular]
  rw [h0] at h
  exact absurd h (Nat.not_lt_zero _)
