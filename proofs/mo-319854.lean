import OMAStatements.S_mo_319854

theorem OMA.solution : type_of% @OMA.S_mo_319854.main := by
  intro R _ hP
  obtain ⟨P, hproj, hsep, hcomm⟩ := hP
  refine ⟨P, ?_, hproj, hsep, hcomm⟩
  have key : ∀ (f g : P →ₗ[R] R) (p q x : P), (g q * f p) • x = (f q * g x) • p := by
    intro f g p q x
    have h := LinearMap.congr_fun (hcomm (f.smulRight x) (g.smulRight p)) q
    simpa [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_smul]
      using h
  let I : Submodule R R := ⨆ f : P →ₗ[R] R, LinearMap.range f
  have h1 : (1 : R) ∈ I := by
    have hmk : ModuleCat.ofHom I.mkQ = (0 : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ I)) := by
      apply (CategoryTheory.isSeparator_def P).1 hsep
      intro h
      ext p
      have hp : h.hom p ∈ I :=
        (le_iSup (fun f : P →ₗ[R] R => LinearMap.range f) h.hom) (LinearMap.mem_range_self _ _)
      simpa [Submodule.Quotient.mk_eq_zero] using hp
    have h2 := congrArg (fun φ => φ.hom (1 : R)) hmk
    simpa [Submodule.Quotient.mk_eq_zero] using h2
  let C : R → Prop := fun r => ∃ S : Set P, S.Finite ∧ ∀ x : P, r • x ∈ Submodule.span R S
  have Cadd : ∀ a b, C a → C b → C (a + b) := by
    rintro a b ⟨S, hS, ha⟩ ⟨T, hT, hb⟩
    refine ⟨S ∪ T, hS.union hT, fun x => ?_⟩
    rw [add_smul]
    exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (ha x))
      (Submodule.span_mono Set.subset_union_right (hb x))
  have C0 : C 0 := ⟨∅, Set.finite_empty, fun x => by simp⟩
  have main : ∀ r ∈ I, ∀ s ∈ I, C (s * r) := by
    intro r hr
    refine Submodule.iSup_induction _ (motive := fun r => ∀ s ∈ I, C (s * r)) hr ?_ ?_ ?_
    · intro f r hrf s hs
      obtain ⟨p, rfl⟩ := hrf
      refine Submodule.iSup_induction _ (motive := fun s => C (s * f p)) hs ?_ ?_ ?_
      · intro g s hsg
        obtain ⟨q, rfl⟩ := hsg
        refine ⟨{p}, Set.finite_singleton p, fun x => ?_⟩
        rw [key f g p q x]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · simpa using C0
      · intro a b ha hb
        rw [add_mul]
        exact Cadd _ _ ha hb
    · intro s _
      simpa using C0
    · intro a b ha hb s hs
      rw [mul_add]
      exact Cadd _ _ (ha s hs) (hb s hs)
  obtain ⟨S, hS, hx⟩ := main 1 h1 1 h1
  refine ⟨Submodule.fg_def.2 ⟨S, hS, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  simpa using hx x
