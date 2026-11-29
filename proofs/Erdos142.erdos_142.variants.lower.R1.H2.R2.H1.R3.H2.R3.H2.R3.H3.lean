import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R3.H2.R3.H3: average over all k-colourings to find one with at most k(k+1)/2 monochromatic 3-APs, delete the first point of each, and split the deleted points greedily into k more 3-AP-free sets.
-- Credit: @Sebastian-J-U

namespace OMAH3Cover

-- no three-term progression with positive step
abbrev NoAP (G : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ G → a + d ∈ G → a + 2 * d ∈ G → False

-- the points 2b - a for a ≤ b in G (this includes G itself, from a = b)
def Cov (G : Finset ℕ) : Finset ℕ :=
  ((G ×ˢ G).filter (fun p => p.1 ≤ p.2)).image (fun p => 2 * p.2 - p.1)

theorem pairs_le (G : Finset ℕ) :
    2 * ((G ×ˢ G).filter (fun p => p.1 ≤ p.2)).card ≤ G.card * G.card + G.card := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℕ × ℕ), A = (G ×ˢ G).filter (fun p => p.1 ≤ p.2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (ℕ × ℕ), B = (G ×ˢ G).filter (fun p => p.2 ≤ p.1) := ⟨_, rfl⟩
  rw [← hA]
  have hAB : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.swap
    · intro p hp
      have hp' : p ∈ A := Finset.mem_coe.mp hp
      rw [hA, Finset.mem_filter, Finset.mem_product] at hp'
      apply Finset.mem_coe.mpr
      rw [hB, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp'.1.2, hp'.1.1⟩, hp'.2⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
  have hU : (A ∪ B).card ≤ G.card * G.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · rw [hA] at h
      exact (Finset.mem_filter.mp h).1
    · rw [hB] at h
      exact (Finset.mem_filter.mp h).1
  have hI : (A ∩ B).card ≤ G.card := by
    calc (A ∩ B).card ≤ (G.image (fun x => (x, x))).card := by
          apply Finset.card_le_card
          intro p hp
          have hpA := Finset.mem_inter.mp hp
          rw [hA, Finset.mem_filter, Finset.mem_product] at hpA
          have hpB := hpA.2
          rw [hB, Finset.mem_filter] at hpB
          rw [Finset.mem_image]
          refine ⟨p.1, hpA.1.1.1, ?_⟩
          apply Prod.ext
          · rfl
          · show p.1 = p.2
            have h1 := hpA.1.2
            have h2 := hpB.2
            omega
      _ ≤ G.card := Finset.card_image_le
  have := Finset.card_union_add_card_inter A B
  omega

theorem cov_card (G : Finset ℕ) : 2 * (Cov G).card ≤ G.card * (G.card + 1) := by
  have h1 : (Cov G).card ≤ ((G ×ˢ G).filter (fun p => p.1 ≤ p.2)).card := Finset.card_image_le
  have h2 := pairs_le G
  have e : G.card * (G.card + 1) = G.card * G.card + G.card := by ring
  omega

theorem cov_mono {G H : Finset ℕ} (h : G ⊆ H) : Cov G ⊆ Cov H := by
  unfold Cov
  apply Finset.image_subset_image
  apply Finset.filter_subset_filter
  exact Finset.product_subset_product h h

theorem self_mem_cov {G : Finset ℕ} {x : ℕ} (hx : x ∈ G) : x ∈ Cov G := by
  unfold Cov
  rw [Finset.mem_image]
  refine ⟨(x, x), ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx, hx⟩, le_refl x⟩
  · show 2 * x - x = x
    omega

-- greedy in increasing order
theorem greedy (R : Finset ℕ) : ∃ G : Finset ℕ, G ⊆ R ∧ NoAP G ∧ R ⊆ Cov G := by
  refine Finset.induction_on_max R ?_ ?_
  · refine ⟨∅, Finset.empty_subset _, ?_, Finset.empty_subset _⟩
    intro a d _ h _ _
    simp at h
  · intro x s hx ih
    obtain ⟨G, hGs, hG, hcov⟩ := ih
    have hlt : ∀ y ∈ G, y < x := fun y hy => hx y (hGs hy)
    by_cases hxc : x ∈ Cov G
    · refine ⟨G, hGs.trans (Finset.subset_insert _ _), hG, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with e | hy'
      · rw [e]
        exact hxc
      · exact hcov hy'
    · refine ⟨insert x G, Finset.insert_subset_insert _ hGs, ?_, ?_⟩
      · intro a d hd h1 h2 h3
        have hle : a + 2 * d ≤ x := by
          rcases Finset.mem_insert.mp h3 with e | g
          · omega
          · have := hlt _ g
            omega
        have g1 : a ∈ G := by
          rcases Finset.mem_insert.mp h1 with e | g
          · exfalso
            omega
          · exact g
        have g2 : a + d ∈ G := by
          rcases Finset.mem_insert.mp h2 with e | g
          · exfalso
            omega
          · exact g
        rcases Finset.mem_insert.mp h3 with e | g3
        · apply hxc
          unfold Cov
          rw [Finset.mem_image]
          refine ⟨(a, a + d), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨g1, g2⟩, show a ≤ a + d by omega⟩
          · show 2 * (a + d) - a = x
            omega
        · exact hG a d hd g1 g2 g3
      · intro y hy
        rcases Finset.mem_insert.mp hy with e | hy'
        · rw [e]
          exact self_mem_cov (Finset.mem_insert_self x G)
        · exact cov_mono (Finset.subset_insert x G) (hcov hy')

theorem greedy_card (R : Finset ℕ) :
    ∃ G : Finset ℕ, G ⊆ R ∧ NoAP G ∧ 2 * R.card ≤ G.card * (G.card + 1) := by
  obtain ⟨G, hGR, hG, hcov⟩ := greedy R
  refine ⟨G, hGR, hG, ?_⟩
  have h1 := Finset.card_le_card hcov
  have h2 := cov_card G
  omega

-- at most m(m+1)/2 points split into m progression-free sets
theorem partition : ∀ m : ℕ, ∀ R : Finset ℕ, 2 * R.card ≤ m * (m + 1) →
    ∃ B : Fin m → Finset ℕ, (∀ x ∈ R, ∃ i, x ∈ B i) ∧ ∀ i, B i ⊆ R ∧ NoAP (B i) := by
  intro m
  induction m with
  | zero =>
    intro R hR
    have hR0 : R.card = 0 := by omega
    have hR1 : R = ∅ := Finset.card_eq_zero.mp hR0
    refine ⟨fun i => i.elim0, ?_, fun i => i.elim0⟩
    intro x hx
    rw [hR1] at hx
    simp at hx
  | succ m ih =>
    intro R hR
    obtain ⟨G, hGR, hG, hcard⟩ := greedy_card R
    have hsd : (R \ G).card + G.card = R.card := Finset.card_sdiff_add_card_eq_card hGR
    have hrest : 2 * (R \ G).card ≤ m * (m + 1) := by
      rcases Nat.lt_or_ge G.card (m + 1) with h | h
      · have h' : G.card * (G.card + 1) ≤ m * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · have e : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        omega
    obtain ⟨B, hBcov, hB⟩ := ih (R \ G) hrest
    refine ⟨(Fin.cons G B : Fin (m + 1) → Finset ℕ), ?_, ?_⟩
    · intro x hx
      by_cases hxG : x ∈ G
      · exact ⟨0, by rw [Fin.cons_zero]; exact hxG⟩
      · obtain ⟨i, hi⟩ := hBcov x (Finset.mem_sdiff.mpr ⟨hx, hxG⟩)
        exact ⟨i.succ, by rw [Fin.cons_succ]; exact hi⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        exact ⟨hGR, hG⟩
      · rw [Fin.cons_succ]
        exact ⟨(hB j).1.trans Finset.sdiff_subset, (hB j).2⟩

-- recolouring two points of a monochromatic progression is injective
theorem upd_eq {n k : ℕ} {ia ib ie : Fin n} (hab : ia ≠ ib) (hae : ia ≠ ie) (hbe : ib ≠ ie)
    {g g' : Fin n → Fin k} {i j i' j' : Fin k}
    (hg : g ia = g ib ∧ g ia = g ie) (hg' : g' ia = g' ib ∧ g' ia = g' ie)
    (h : Function.update (Function.update g ib i) ie j
      = Function.update (Function.update g' ib i') ie j') :
    g = g' ∧ i = i' ∧ j = j' := by
  have hx : ∀ x, Function.update (Function.update g ib i) ie j x
      = Function.update (Function.update g' ib i') ie j' x := fun x => congrFun h x
  have hj := hx ie
  rw [Function.update_self, Function.update_self] at hj
  have hi := hx ib
  rw [Function.update_of_ne hbe, Function.update_of_ne hbe, Function.update_self,
    Function.update_self] at hi
  have ha := hx ia
  rw [Function.update_of_ne hae, Function.update_of_ne hae, Function.update_of_ne hab,
    Function.update_of_ne hab] at ha
  refine ⟨?_, hi, hj⟩
  funext x
  by_cases h1 : x = ie
  · rw [h1, ← hg.2, ← hg'.2]
    exact ha
  · by_cases h2 : x = ib
    · rw [h2, ← hg.1, ← hg'.1]
      exact ha
    · have h3 := hx x
      rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h2] at h3
      exact h3

theorem mono_bound {n k : ℕ} {ia ib ie : Fin n} (hab : ia ≠ ib) (hae : ia ≠ ie) (hbe : ib ≠ ie)
    (A : Finset (Fin n → Fin k)) (hA : ∀ g ∈ A, g ia = g ib ∧ g ia = g ie) :
    k * k * A.card ≤ Fintype.card (Fin n → Fin k) := by
  have hinj : Set.InjOn (fun z : (Fin n → Fin k) × (Fin k × Fin k) =>
      Function.update (Function.update z.1 ib z.2.1) ie z.2.2)
      (↑(A ×ˢ (Finset.univ : Finset (Fin k × Fin k))) : Set ((Fin n → Fin k) × (Fin k × Fin k))) := by
    intro z hz z' hz' heq
    have h1 := (Finset.mem_product.mp (Finset.mem_coe.mp hz)).1
    have h1' := (Finset.mem_product.mp (Finset.mem_coe.mp hz')).1
    obtain ⟨e1, e2, e3⟩ := upd_eq hab hae hbe (hA _ h1) (hA _ h1') heq
    exact Prod.ext e1 (Prod.ext e2 e3)
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin n → Fin k))) _
    (by intro z _; simp) hinj
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  calc k * k * A.card = A.card * (k * k) := Nat.mul_comm _ _
    _ ≤ _ := h

def idx (M x : ℕ) : Fin (M + 1) := ⟨min x M, Nat.lt_succ_of_le (Nat.min_le_right x M)⟩

theorem idx_inj {M x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) (h : idx M x = idx M y) : x = y := by
  have h' : min x M = min y M := congrArg Fin.val h
  omega

abbrev Mono {k : ℕ} (c : ℕ → Fin k) (p : ℕ × ℕ) : Prop :=
  c p.1 = c (p.1 + p.2) ∧ c p.1 = c (p.1 + 2 * p.2)

-- averaging over all colourings of 0..M
theorem good_colouring (k M : ℕ) (hk : 0 < k) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < p.2 ∧ p.1 + 2 * p.2 ≤ M) :
    ∃ c : ℕ → Fin k, k * k * (P.filter (fun p => Mono c p)).card ≤ P.card := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hper : ∀ p ∈ P, k * k * ((Finset.univ : Finset (Fin (M + 1) → Fin k)).filter
      (fun g => Mono (fun x => g (idx M x)) p)).card ≤ Fintype.card (Fin (M + 1) → Fin k) := by
    intro p hp
    obtain ⟨hd, hle⟩ := hP p hp
    have hab : idx M p.1 ≠ idx M (p.1 + p.2) := fun h => by
      have := idx_inj (by omega) (by omega) h
      omega
    have hae : idx M p.1 ≠ idx M (p.1 + 2 * p.2) := fun h => by
      have := idx_inj (by omega) (by omega) h
      omega
    have hbe : idx M (p.1 + p.2) ≠ idx M (p.1 + 2 * p.2) := fun h => by
      have := idx_inj (by omega) (by omega) h
      omega
    exact mono_bound hab hae hbe _ (fun g hg => (Finset.mem_filter.mp hg).2)
  have hdc : ∑ g : Fin (M + 1) → Fin k, (P.filter (fun p => Mono (fun x => g (idx M x)) p)).card
      = ∑ p ∈ P, ((Finset.univ : Finset (Fin (M + 1) → Fin k)).filter
        (fun g => Mono (fun x => g (idx M x)) p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum : ∑ g : Fin (M + 1) → Fin k,
      k * k * (P.filter (fun p => Mono (fun x => g (idx M x)) p)).card
      ≤ ∑ _g : Fin (M + 1) → Fin k, P.card := by
    calc ∑ g : Fin (M + 1) → Fin k,
          k * k * (P.filter (fun p => Mono (fun x => g (idx M x)) p)).card
        = k * k * ∑ g : Fin (M + 1) → Fin k,
          (P.filter (fun p => Mono (fun x => g (idx M x)) p)).card := by
          rw [Finset.mul_sum]
      _ = k * k * ∑ p ∈ P, ((Finset.univ : Finset (Fin (M + 1) → Fin k)).filter
          (fun g => Mono (fun x => g (idx M x)) p)).card := by
          rw [hdc]
      _ = ∑ p ∈ P, k * k * ((Finset.univ : Finset (Fin (M + 1) → Fin k)).filter
          (fun g => Mono (fun x => g (idx M x)) p)).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _p ∈ P, Fintype.card (Fin (M + 1) → Fin k) := Finset.sum_le_sum hper
      _ = ∑ _g : Fin (M + 1) → Fin k, P.card := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul,
            Nat.mul_comm]
  obtain ⟨g, _, hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨fun x => g (idx M x), hg⟩

theorem main_cover (S : Finset ℕ) (k : ℕ) (hk : 0 < k) {T3 : Finset (Finset ℕ)}
    (hT : 2 * T3.card ≤ k ^ 3 * (k + 1))
    (hT3 : ∀ A : Finset ℕ, A ∈ S.powersetCard 3 →
      (∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d}) → A ∈ T3) :
    ∃ B : Fin (k + k) → Finset ℕ, (∀ x ∈ S, ∃ i, x ∈ B i) ∧ ∀ i, B i ⊆ S ∧ NoAP (B i) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ S, x ≤ M := ⟨S.sup id, fun x hx => Finset.le_sup (f := id) hx⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ), P = (S ×ˢ Finset.range (M + 1)).filter
      (fun p => 0 < p.2 ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S) := ⟨_, rfl⟩
  have memP : ∀ p : ℕ × ℕ, p ∈ P ↔ p.1 ∈ S ∧ 0 < p.2 ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S := by
    intro p
    rw [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, ?_⟩, h2, h3, h4⟩
      have := hM _ h3
      omega
  have hPT : P.card ≤ T3.card := by
    apply Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ))
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := (memP p).mp (Finset.mem_coe.mp hp)
      apply Finset.mem_coe.mpr
      apply hT3
      · rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with e | e | e
          · rw [e]
            exact h1
          · rw [e]
            exact h3
          · rw [e]
            exact h4
        · exact Finset.card_eq_three.mpr
            ⟨p.1, p.1 + p.2, p.1 + 2 * p.2, by omega, by omega, by omega, rfl⟩
      · exact ⟨p.1, p.2, h2, rfl⟩
    · intro p hp q hq he
      obtain ⟨_, hp2, _, _⟩ := (memP p).mp (Finset.mem_coe.mp hp)
      obtain ⟨_, hq2, _, _⟩ := (memP q).mp (Finset.mem_coe.mp hq)
      have he' : ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ)
          = {q.1, q.1 + q.2, q.1 + 2 * q.2} := he
      have m1 : p.1 ∈ ({q.1, q.1 + q.2, q.1 + 2 * q.2} : Finset ℕ) := by
        rw [← he']
        simp
      have m2 : q.1 ∈ ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ) := by
        rw [he']
        simp
      have m3 : p.1 + 2 * p.2 ∈ ({q.1, q.1 + q.2, q.1 + 2 * q.2} : Finset ℕ) := by
        rw [← he']
        simp
      have m4 : q.1 + 2 * q.2 ∈ ({p.1, p.1 + p.2, p.1 + 2 * p.2} : Finset ℕ) := by
        rw [he']
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3 m4
      exact Prod.ext (by omega) (by omega)
  have hPb : ∀ p ∈ P, 0 < p.2 ∧ p.1 + 2 * p.2 ≤ M := by
    intro p hp
    obtain ⟨_, h2, _, h4⟩ := (memP p).mp hp
    exact ⟨h2, hM _ h4⟩
  obtain ⟨c, hc⟩ := good_colouring k M hk P hPb
  obtain ⟨Mo, hMo⟩ : ∃ Mo : Finset (ℕ × ℕ), Mo = P.filter (fun p => Mono c p) := ⟨_, rfl⟩
  rw [← hMo] at hc
  have hMo2 : 2 * Mo.card ≤ k * (k + 1) := by
    have h1 : k * k * (2 * Mo.card) ≤ k * k * (k * (k + 1)) := by
      calc k * k * (2 * Mo.card) = 2 * (k * k * Mo.card) := by ring
        _ ≤ 2 * P.card := by omega
        _ ≤ 2 * T3.card := by omega
        _ ≤ k ^ 3 * (k + 1) := hT
        _ = k * k * (k * (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hk hk)
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = Mo.image Prod.fst := ⟨_, rfl⟩
  have hR2 : 2 * R.card ≤ k * (k + 1) := by
    have h := Finset.card_image_le (s := Mo) (f := Prod.fst)
    rw [← hR] at h
    omega
  have hRS : R ⊆ S := by
    intro x hx
    rw [hR, Finset.mem_image] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    rw [hMo, Finset.mem_filter] at hp
    rw [← hpx]
    exact ((memP p).mp hp.1).1
  obtain ⟨B', hB'cov, hB'⟩ := partition k R hR2
  obtain ⟨B0, hB0⟩ : ∃ B0 : Fin k → Finset ℕ,
      B0 = fun i => (S \ R).filter (fun x => c x = i) := ⟨_, rfl⟩
  have memB0 : ∀ i x, x ∈ B0 i ↔ (x ∈ S ∧ x ∉ R) ∧ c x = i := by
    intro i x
    simp only [hB0, Finset.mem_filter, Finset.mem_sdiff]
  have hB0free : ∀ i, NoAP (B0 i) := by
    intro i a d hd h1 h2 h3
    obtain ⟨⟨s1, n1⟩, c1⟩ := (memB0 i a).mp h1
    obtain ⟨⟨s2, _⟩, c2⟩ := (memB0 i _).mp h2
    obtain ⟨⟨s3, _⟩, c3⟩ := (memB0 i _).mp h3
    apply n1
    rw [hR, Finset.mem_image]
    refine ⟨(a, d), ?_, rfl⟩
    rw [hMo, Finset.mem_filter]
    refine ⟨(memP (a, d)).mpr ⟨s1, hd, s2, s3⟩, ?_⟩
    show c a = c (a + d) ∧ c a = c (a + 2 * d)
    rw [c1, c2, c3]
    exact ⟨rfl, rfl⟩
  refine ⟨Fin.append B0 B', ?_, ?_⟩
  · intro x hx
    by_cases hxR : x ∈ R
    · obtain ⟨j, hj⟩ := hB'cov x hxR
      exact ⟨Fin.natAdd k j, by rw [Fin.append_right]; exact hj⟩
    · exact ⟨Fin.castAdd k (c x), by rw [Fin.append_left]; exact (memB0 _ _).mpr ⟨⟨hx, hxR⟩, rfl⟩⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact ⟨fun x hx => ((memB0 j x).mp hx).1.1, hB0free j⟩
    · rw [Fin.append_right]
      exact ⟨(hB' j).1.trans hRS, (hB' j).2⟩

-- the conversion to IsAPOfLengthFree 3
theorem toFree {G : Finset ℕ} (h : NoAP G) : ((G : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  intro t ht hap
  exfalso
  obtain ⟨a, d, hcard, heq⟩ := hap
  have mem : ∀ n : ℕ, n < 3 → a + n * d ∈ t := by
    intro n hn
    rw [heq, Set.mem_setOf_eq]
    exact ⟨n, by exact_mod_cast hn, by rw [smul_eq_mul]⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have ht1 : t = {a} := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [heq, Set.mem_setOf_eq] at hx
        obtain ⟨n, _, hn⟩ := hx
        rw [Set.mem_singleton_iff, ← hn, hd, smul_zero, add_zero]
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        have h0 := mem 0 (by norm_num)
        rw [hx]
        simpa using h0
    rw [ht1, ENat.card_coe_set_eq, Set.encard_singleton] at hcard
    have h13 : (1 : ℕ) = 3 := by exact_mod_cast hcard
    omega
  · have h0 := ht (mem 0 (by norm_num))
    have h1 := ht (mem 1 (by norm_num))
    have h2 := ht (mem 2 (by norm_num))
    rw [Nat.zero_mul, Nat.add_zero] at h0
    rw [Nat.one_mul] at h1
    exact h a d hd (Finset.mem_coe.mp h0) (Finset.mem_coe.mp h1) (Finset.mem_coe.mp h2)

end OMAH3Cover

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3.H3 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3.H3
  intro S k hk hT
  classical
  obtain ⟨B, hcov, hB⟩ := OMAH3Cover.main_cover S k hk hT
    (fun A hA hap => Finset.mem_filter.mpr ⟨hA, hap⟩)
  refine ⟨B, ?_, fun i => ⟨(hB i).1, OMAH3Cover.toFree (hB i).2⟩⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcov x hx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
