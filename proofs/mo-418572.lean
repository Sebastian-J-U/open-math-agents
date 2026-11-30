import OMAStatements.S_mo_418572

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_418572.main := by
  intro R _ _ _ I hI hfree
  classical
  by_cases htop : I = ⊤
  · exact ⟨1, monic_one, by rw [htop, Ideal.span_singleton_one]⟩
  have : Nontrivial (R[X] ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr htop
  set α : R[X] ⧸ I := Ideal.Quotient.mk I X with hα
  have haev : ∀ p : R[X], aeval α p = Ideal.Quotient.mk I p := by
    intro p
    rw [hα, ← Ideal.Quotient.mkₐ_eq_mk R I, aeval_algHom_apply, aeval_X_left_apply]
  have hal : ∀ c : R, algebraMap R (R[X] ⧸ I) c = Ideal.Quotient.mk I (C c) := by
    intro c; rfl
  have hsm : ∀ (c : R) (p : R[X]), c • Ideal.Quotient.mk I p = Ideal.Quotient.mk I (C c * p) := by
    intro c p
    rw [map_mul, ← hal, ← Algebra.smul_def]
  have htf : ∀ (c : R) (p : R[X]), c ≠ 0 → C c * p ∈ I → p ∈ I := by
    intro c p hc hp
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hp ⊢
    rw [← hsm] at hp
    exact (smul_eq_zero.mp hp).resolve_left hc
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hfα : aeval α f = 0 := by rw [haev]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hfI
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hyint : IsIntegral R (algebraMap R _ f.leadingCoeff * α) := by
    have := isIntegral_leadingCoeff_smul f α hfα
    rwa [Algebra.smul_def] at this
  set A := Subalgebra.toSubmodule (Algebra.adjoin R {algebraMap R _ f.leadingCoeff * α}) with hA
  have hAfg : A.FG := hyint.fg_adjoin_singleton
  have : Module.Finite R A := Module.Finite.iff_fg.mpr hAfg
  have hrankA : Module.rank R A < Cardinal.aleph0 := Module.rank_lt_aleph0 R A
  have htors : Module.rank R ((R[X] ⧸ I) ⧸ A) = 0 := by
    rw [rank_eq_zero_iff]
    intro v
    induction v using Submodule.Quotient.induction_on with
    | H m =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective m
    refine ⟨f.leadingCoeff ^ p.natDegree, pow_ne_zero _ ha, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have key : f.leadingCoeff ^ p.natDegree • Ideal.Quotient.mk I p =
        aeval (algebraMap R _ f.leadingCoeff * α) (scaleRoots p f.leadingCoeff) := by
      rw [hsm, aeval_def, scaleRoots_eval₂_mul, ← aeval_def, haev, ← map_pow, hal, map_mul]
    rw [hA, Subalgebra.mem_toSubmodule, key]
    exact aeval_mem_adjoin_singleton _ _
  have hrankM : Module.rank R (R[X] ⧸ I) < Cardinal.aleph0 := by
    rw [← rank_quotient_add_rank_of_isDomain A, htors, zero_add]; exact hrankA
  have hfinM : Module.Finite R (R[X] ⧸ I) := Module.rank_lt_aleph0_iff.mp hrankM
  have : Algebra.IsIntegral R (R[X] ⧸ I) := Algebra.IsIntegral.of_finite R (R[X] ⧸ I)
  obtain ⟨g, hgm, hg⟩ := Algebra.IsIntegral.isIntegral (R := R) α
  have hgI : g ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← haev, aeval_def]; exact hg
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let φ : R[X] →+* K[X] := mapRingHom (algebraMap R K)
  set J : Ideal K[X] := I.map φ with hJ
  obtain ⟨q₀, hq₀⟩ := (IsPrincipalIdealRing.principal J).principal
  have hgJ : g.map (algebraMap R K) ∈ J := Ideal.mem_map_of_mem φ hgI
  have hq₀dvd : q₀ ∣ g.map (algebraMap R K) := by
    rw [hq₀] at hgJ; exact Ideal.mem_span_singleton.mp hgJ
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hgm hq₀dvd
  have hq₀ne : q₀ ≠ 0 := ne_zero_of_dvd_ne_zero (hgm.map _).ne_zero hq₀dvd
  have hlc : q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq₀ne
  have hJq : J = Ideal.span {q.map (algebraMap R K)} := by
    rw [hq₀, ← hq]
    exact Ideal.span_singleton_mul_right_unit (isUnit_C.mpr (IsUnit.mk0 _ hlc)) _
  have hqmK : (q.map (algebraMap R K)).Monic := by
    have h := congrArg leadingCoeff hq
    rw [leadingCoeff_mul, leadingCoeff_C] at h
    exact mul_right_cancel₀ hlc (h.trans (one_mul _).symm)
  have hqm : q.Monic := monic_of_injective hinj hqmK
  refine ⟨q, hqm, le_antisymm ?_ ?_⟩
  · intro p hp
    have : p.map (algebraMap R K) ∈ J := Ideal.mem_map_of_mem φ hp
    rw [hJq, Ideal.mem_span_singleton] at this
    exact Ideal.mem_span_singleton.mpr ((map_dvd_map _ hinj hqm).mp this)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hclear : ∀ z ∈ J, ∃ d : R, d ≠ 0 ∧ ∃ p ∈ I,
        p.map (algebraMap R K) = C (algebraMap R K d) * z := by
      intro z (hz : z ∈ Submodule.span K[X] (⇑φ '' (I : Set R[X])))
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, rfl⟩ := hx
        exact ⟨1, one_ne_zero, p, hp, by simp [φ]⟩
      | zero => exact ⟨1, one_ne_zero, 0, I.zero_mem, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨d1, hd1, p1, hp1, e1⟩ := hx
        obtain ⟨d2, hd2, p2, hp2, e2⟩ := hy
        refine ⟨d1 * d2, mul_ne_zero hd1 hd2, C d2 * p1 + C d1 * p2,
          I.add_mem (I.mul_mem_left _ hp1) (I.mul_mem_left _ hp2), ?_⟩
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, map_C, map_C]
        simp only [map_mul]; ring
      | smul c x _ hx =>
        obtain ⟨d, hd, p, hp, e⟩ := hx
        obtain ⟨b, hb, hbc⟩ :=
          IsLocalization.integerNormalization_spec (nonZeroDivisors R) c
        refine ⟨b * d, mul_ne_zero (nonZeroDivisors.ne_zero hb) hd,
          IsLocalization.integerNormalization (nonZeroDivisors R) c * p, I.mul_mem_left _ hp, ?_⟩
        rw [Polynomial.map_mul, hbc, e, smul_eq_mul, Algebra.smul_def, Polynomial.algebraMap_apply]
        simp only [map_mul]; ring
    obtain ⟨d, hd, p, hp, e⟩ := hclear _ (hJq ▸ Ideal.mem_span_singleton_self _)
    have hpq : p = C d * q := by
      apply map_injective _ hinj
      rw [e, Polynomial.map_mul, map_C]
    exact htf d q hd (hpq ▸ hp)
