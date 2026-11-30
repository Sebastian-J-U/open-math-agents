import OMAStatements.S_mo_405126
import Mathlib

open Polynomial DirectSum

private theorem nilp_smul_conj {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : V →ₗ[F] V) (hf : IsNilpotent f) (q : F) (hq : q ≠ 0) :
    ∃ C : V ≃ₗ[F] V, ∀ v, C (f v) = q • f (C v) := by
  classical
  obtain ⟨N, hN⟩ := hf
  have hT0 : ∀ m : Module.AEval' f, (X ^ N : F[X]) • m = 0 := by
    intro m
    obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective m
    rw [Module.AEval'.X_pow_smul_of, hN]
    simp
  have hT : Module.IsTorsion F[X] (Module.AEval' f) := by
    intro m
    exact ⟨⟨X ^ N, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero)⟩, hT0 m⟩
  obtain ⟨ι, _, p, hp, e, ⟨E⟩⟩ := Module.equiv_directSum_of_isTorsion hT
  let φ : F[X] ≃ₐ[F] F[X] := algEquivOfCompEqX (C q * X) (C q⁻¹ * X)
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hq, C_1, one_mul])
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hq, C_1, one_mul])
  have hφX : φ X = C q * X := by simp [φ]
  have hI : ∀ i, (Ideal.span {p i ^ e i} : Ideal F[X]) =
      (Ideal.span {p i ^ e i}).map (φ : F[X] →+* F[X]) := by
    intro i
    have hdvd : p i ^ e i ∣ X ^ N := by
      have h0 := congrArg E (hT0 (E.symm (DirectSum.of (fun i => F[X] ⧸ F[X] ∙ p i ^ e i) i
        (Submodule.Quotient.mk 1))))
      rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, ← DirectSum.of_smul] at h0
      have h1 := DirectSum.of_injective (β := fun i => F[X] ⧸ F[X] ∙ p i ^ e i) i
        (h0.trans (map_zero _).symm)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton] at h1
      obtain ⟨a, ha⟩ := h1
      exact ⟨a, by simpa [mul_comm] using ha.symm⟩
    obtain ⟨k, -, hk⟩ := (dvd_prime_pow prime_X N).1 hdvd
    rw [Ideal.map_span, Set.image_singleton]
    apply Ideal.span_singleton_eq_span_singleton.mpr
    have h1 : Associated ((φ : F[X] →+* F[X]) (p i ^ e i)) ((φ : F[X] →+* F[X]) (X ^ k)) :=
      hk.map (φ : F[X] →+* F[X])
    have h2 : (φ : F[X] →+* F[X]) (X ^ k) = C (q ^ k) * X ^ k := by
      simp [hφX, mul_pow]
    have hu : IsUnit (C (q ^ k) : F[X]) := isUnit_C.mpr (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hq))
    have h3 : Associated (X ^ k) (C (q ^ k) * X ^ k) :=
      (associated_unit_mul_left (X ^ k) (C (q ^ k)) hu).symm
    rw [h2] at h1
    exact hk.trans (h3.trans h1.symm)
  let Q : ι → Type := fun i => F[X] ⧸ F[X] ∙ p i ^ e i
  let σ : ∀ i, Q i ≃ₐ[F] Q i := fun i =>
    Ideal.quotientEquivAlg (Ideal.span {p i ^ e i}) (Ideal.span {p i ^ e i}) φ (hI i)
  have hσ : ∀ i (g : F[X]) (x : Q i), σ i (g • x) = φ g • σ i x := by
    intro i g x
    induction x using Submodule.Quotient.induction_on with
    | H a =>
      have e1 : (g • Submodule.Quotient.mk a : Q i) =
          Ideal.Quotient.mk (Ideal.span {p i ^ e i}) (g * a) := rfl
      have e2 : (Submodule.Quotient.mk a : Q i) = Ideal.Quotient.mk (Ideal.span {p i ^ e i}) a := rfl
      have e3 : ∀ b : F[X], (φ g • Ideal.Quotient.mk (Ideal.span {p i ^ e i}) b : Q i) =
          Ideal.Quotient.mk (Ideal.span {p i ^ e i}) (φ g * b) := fun b => rfl
      have e4 : ∀ b : F[X], σ i (Ideal.Quotient.mk (Ideal.span {p i ^ e i}) b) =
          Ideal.Quotient.mk (Ideal.span {p i ^ e i}) (φ b) := fun b => rfl
      rw [e1, e2, e4, e4, e3, map_mul]
  let S : (⨁ i, Q i) ≃ₗ[F] (⨁ i, Q i) :=
    DFinsupp.mapRange.linearEquiv (fun i => (σ i).toLinearEquiv)
  have hS : ∀ (g : F[X]) (d : ⨁ i, Q i), S (g • d) = φ g • S d := by
    intro g d
    refine DFinsupp.ext fun i => ?_
    show σ i ((g • d) i) = φ g • σ i (d i)
    rw [DFinsupp.smul_apply]
    exact hσ i g (d i)
  let E' : Module.AEval' f ≃ₗ[F] (⨁ i, Q i) := E.restrictScalars F
  refine ⟨(Module.AEval'.of f).trans (E'.trans (S.trans (E'.symm.trans (Module.AEval'.of f).symm))),
    fun v => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [← Module.AEval'.X_smul_of]
  rw [show E' (X • Module.AEval'.of f v) = X • E' (Module.AEval'.of f v) from E.map_smul _ _]
  rw [hS, hφX]
  rw [show E'.symm ((C q * X) • S (E' (Module.AEval'.of f v))) =
    (C q * X) • E'.symm (S (E' (Module.AEval'.of f v))) from E.symm.map_smul _ _]
  rw [Module.AEval.of_symm_smul]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_405126.main := by
  intro F _ _ n A hA q q' hq hq'
  have hcount : ∀ r : F, r ≠ 0 →
      Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = r • (B * A)} =
        Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = B * A} := by
    intro r hr
    have hnil : IsNilpotent (Matrix.toLin' A) := by
      obtain ⟨k, hk⟩ := hA
      exact ⟨k, by rw [← Matrix.toLin'_pow, hk, map_zero]⟩
    obtain ⟨Cl, hC⟩ := nilp_smul_conj (Matrix.toLin' A) hnil r hr
    obtain ⟨P, hP⟩ : ∃ P, P = LinearMap.toMatrix' Cl.toLinearMap := ⟨_, rfl⟩
    obtain ⟨P', hP'⟩ : ∃ P', P' = LinearMap.toMatrix' Cl.symm.toLinearMap := ⟨_, rfl⟩
    have hPP' : P * P' = 1 := by
      rw [hP, hP', ← LinearMap.toMatrix'_comp]
      simp
    have hP'P : P' * P = 1 := by
      rw [hP, hP', ← LinearMap.toMatrix'_comp]
      simp
    have hPA : P * A = r • (A * P) := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_mul, LinearEquiv.map_smul, Matrix.toLin'_mul, hP, Matrix.toLin'_toMatrix']
      simpa using hC v
    have hAP' : A * P' = r • (P' * A) := by
      calc A * P' = P' * P * A * P' := by rw [hP'P, Matrix.one_mul]
        _ = P' * (P * A) * P' := by rw [Matrix.mul_assoc P' P A]
        _ = P' * (r • (A * P)) * P' := by rw [hPA]
        _ = r • (P' * A * (P * P')) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = r • (P' * A) := by rw [hPP', Matrix.mul_one]
    apply Nat.card_congr
    exact {
      toFun := fun B => ⟨B.1 * P, by
        calc A * (B.1 * P) = (A * B.1) * P := (Matrix.mul_assoc _ _ _).symm
          _ = (r • (B.1 * A)) * P := by rw [B.2]
          _ = r • (B.1 * (A * P)) := by rw [Matrix.smul_mul, Matrix.mul_assoc]
          _ = B.1 * (r • (A * P)) := by rw [Matrix.mul_smul]
          _ = B.1 * (P * A) := by rw [hPA]
          _ = B.1 * P * A := (Matrix.mul_assoc _ _ _).symm⟩
      invFun := fun B => ⟨B.1 * P', by
        calc A * (B.1 * P') = (A * B.1) * P' := (Matrix.mul_assoc _ _ _).symm
          _ = (B.1 * A) * P' := by rw [B.2]
          _ = B.1 * (r • (P' * A)) := by rw [Matrix.mul_assoc, hAP']
          _ = r • (B.1 * P' * A) := by rw [Matrix.mul_smul, Matrix.mul_assoc]⟩
      left_inv := fun B => Subtype.ext (by simp [Matrix.mul_assoc, hPP'])
      right_inv := fun B => Subtype.ext (by simp [Matrix.mul_assoc, hP'P]) }
  rw [hcount q hq, hcount q' hq']
