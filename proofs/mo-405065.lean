import OMAStatements.S_mo_405065

universe u

namespace OMA.Cyc405065
open Finset

noncomputable def cyc (G : Type*) [Group G] [Fintype G] : ℕ :=
  Nat.card {H : Subgroup G // IsCyclic H}

section part1
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma frob_pow_eq_of_modEq {K : Type*} [Group K] {x : K} {n m m' : ℕ} (hx : x ^ n = 1)
    (h : m ≡ m' [MOD n]) : x ^ m = x ^ m' :=
  pow_eq_pow_iff_modEq.mpr (h.of_dvd (orderOf_dvd_of_pow_eq_one hx))

lemma frob_natCard_eq_card {K : Type*} [Fintype K] (P : K → Prop) [DecidablePred P] :
    Nat.card {x : K // P x} = (univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

-- F0
lemma frob_decomp {K : Type*} [Group K] [Fintype K] [DecidableEq K] {a b : ℕ}
    (hab : Nat.Coprime a b) :
    (univ.filter fun x : K => x ^ (a * b) = 1).card =
      ∑ v ∈ univ.filter (fun v : K => v ^ b = 1),
        (univ.filter fun u : K => u ^ a = 1 ∧ u * v = v * u).card := by
  obtain ⟨α, hα0, hα1⟩ := Nat.chineseRemainder hab 0 1
  obtain ⟨β, hβ1, hβ0⟩ := Nat.chineseRemainder hab 1 0
  have haα : a ∣ α := Nat.modEq_zero_iff_dvd.mp hα0
  have hbβ : b ∣ β := Nat.modEq_zero_iff_dvd.mp hβ0
  have hsum : β + α ≡ 1 [MOD a * b] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hab]
    constructor
    · have := Nat.ModEq.add hβ1 hα0
      simpa using this
    · have := Nat.ModEq.add hβ0 hα1
      simpa using this
  have hβa : a * b ∣ β * a := by
    rw [mul_comm β]; exact Nat.mul_dvd_mul_left a hbβ
  have hαb : a * b ∣ α * b := Nat.mul_dvd_mul_right haα b
  rw [card_eq_sum_card_fiberwise (f := fun x : K => x ^ α)
    (t := univ.filter (fun v : K => v ^ b = 1))]
  · refine sum_congr rfl fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hv
    refine card_nbij' (fun x => x * v⁻¹) (fun u => u * v) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hx1, rfl⟩ := hx
      have key : x * (x ^ α)⁻¹ = x ^ β := by
        rw [mul_inv_eq_iff_eq_mul, ← pow_add]
        rw [frob_pow_eq_of_modEq hx1 hsum, pow_one]
      rw [key]
      refine ⟨?_, ?_⟩
      · rw [← pow_mul]
        obtain ⟨c, hc⟩ := hβa
        rw [hc, pow_mul, hx1, one_pow]
      · rw [← pow_add, ← pow_add, add_comm]
    · intro u hu
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      obtain ⟨hu1, hu2⟩ := hu
      have hc : Commute u v := hu2
      refine ⟨?_, ?_⟩
      · rw [hc.mul_pow, pow_mul, hu1, one_pow, one_mul, mul_comm, pow_mul, hv, one_pow]
      · rw [hc.mul_pow]
        obtain ⟨c, hc'⟩ := haα
        rw [hc', pow_mul, hu1, one_pow, one_mul, ← hc', frob_pow_eq_of_modEq hv hα1, pow_one]
    · intro x _
      simp
    · intro u _
      simp
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [← pow_mul]
    obtain ⟨c, hc⟩ := hαb
    rw [hc, pow_mul, hx, one_pow]

section ClassSums
variable {K : Type*} [Group K] [Fintype K] [DecidableEq K]

-- conjugacy class as a finset
def frob_cls (v : K) : Finset K :=
  univ.image fun h : K => h * v * h⁻¹

lemma frob_mem_cls {v w : K} : w ∈ frob_cls v ↔ ∃ h, h * v * h⁻¹ = w := by
  simp [frob_cls]

lemma frob_self_mem_cls (v : K) : v ∈ frob_cls v := frob_mem_cls.mpr ⟨1, by simp⟩

lemma frob_cls_conj (v h : K) : frob_cls (h * v * h⁻¹) = frob_cls v := by
  ext w
  simp only [frob_mem_cls]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k * h, by group⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k * h⁻¹, by group⟩

lemma frob_cls_card_mul (v : K) :
    (frob_cls v).card * (univ.filter fun h : K => h * v = v * h).card = Fintype.card K := by
  have h1 : (univ : Finset K).card =
      ∑ w ∈ frob_cls v, (univ.filter fun h : K => h * v * h⁻¹ = w).card :=
    card_eq_sum_card_fiberwise (fun h _ => frob_mem_cls.mpr ⟨h, rfl⟩)
  have hfib : ∀ w ∈ frob_cls v, (univ.filter fun h : K => h * v * h⁻¹ = w).card =
      (univ.filter fun h : K => h * v = v * h).card := by
    intro w hw
    obtain ⟨h0, rfl⟩ := frob_mem_cls.mp hw
    refine card_nbij' (fun h => h0⁻¹ * h) (fun k => h0 * k) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh ⊢
      calc h0⁻¹ * h * v = h0⁻¹ * (h * v * h⁻¹) * h := by group
        _ = h0⁻¹ * (h0 * v * h0⁻¹) * h := by rw [hh]
        _ = v * (h0⁻¹ * h) := by group
    · intro k hk
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk ⊢
      calc h0 * k * v * (h0 * k)⁻¹ = h0 * (k * v) * k⁻¹ * h0⁻¹ := by group
        _ = h0 * (v * k) * k⁻¹ * h0⁻¹ := by rw [hk]
        _ = h0 * v * h0⁻¹ := by group
    · intro h _
      simp
    · intro k _
      simp
  rw [← card_univ, h1, sum_congr rfl hfib, sum_const, smul_eq_mul]

-- F1
lemma frob_class_sum (V : Finset K) (hV : ∀ v ∈ V, ∀ h : K, h * v * h⁻¹ ∈ V) (f : K → ℕ)
    (hf : ∀ v h : K, f (h * v * h⁻¹) = f v) (M : ℕ)
    (hM : ∀ v ∈ V, M ∣ f v * (frob_cls v).card) : M ∣ ∑ v ∈ V, f v := by
  rw [← sum_fiberwise_of_maps_to (g := frob_cls) (t := V.image frob_cls)
    (fun v hv => mem_image_of_mem _ hv)]
  refine dvd_sum fun c hc => ?_
  obtain ⟨v0, hv0, rfl⟩ := mem_image.mp hc
  have hfib : V.filter (fun v => frob_cls v = frob_cls v0) = frob_cls v0 := by
    ext w
    simp only [mem_filter]
    constructor
    · rintro ⟨_, hw⟩
      rw [← hw]
      exact frob_self_mem_cls w
    · intro hw
      obtain ⟨h, rfl⟩ := frob_mem_cls.mp hw
      exact ⟨hV v0 hv0 h, frob_cls_conj v0 h⟩
  rw [hfib, sum_congr rfl (g := fun _ => f v0), sum_const, smul_eq_mul, mul_comm]
  · exact hM v0 hv0
  · intro w hw
    obtain ⟨h, rfl⟩ := frob_mem_cls.mp hw
    exact hf v0 h

lemma frob_f_conj (a : ℕ) (v h : K) :
    (univ.filter fun u : K => u ^ a = 1 ∧ u * (h * v * h⁻¹) = (h * v * h⁻¹) * u).card =
      (univ.filter fun u : K => u ^ a = 1 ∧ u * v = v * u).card := by
  refine card_nbij' (fun u => h⁻¹ * u * h) (fun u => h * u * h⁻¹) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, ?_⟩
    · have := conj_pow (a := h⁻¹) (b := u) (i := a)
      rw [inv_inv] at this
      rw [this, h1]
      group
    · calc h⁻¹ * u * h * v = h⁻¹ * (u * (h * v * h⁻¹)) * h := by group
        _ = h⁻¹ * ((h * v * h⁻¹) * u) * h := by rw [h2]
        _ = v * (h⁻¹ * u * h) := by group
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, ?_⟩
    · rw [conj_pow, h1]
      group
    · calc h * u * h⁻¹ * (h * v * h⁻¹) = h * (u * v) * h⁻¹ := by group
        _ = h * (v * u) * h⁻¹ := by rw [h2]
        _ = h * v * h⁻¹ * (h * u * h⁻¹) := by group
  · intro u _
    simp only
    group
  · intro u _
    simp only
    group

lemma frob_natCard_centralizer (v : K) :
    Nat.card (Subgroup.centralizer {v}) = (univ.filter fun h : K => h * v = v * h).card := by
  rw [← frob_natCard_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun h => Subgroup.mem_centralizer_singleton_iff)

lemma frob_natCard_centralizer_pow (v : K) (e : ℕ) :
    Nat.card {y : Subgroup.centralizer {v} // y ^ e = 1} =
      (univ.filter fun u : K => u ^ e = 1 ∧ u * v = v * u).card := by
  rw [← frob_natCard_eq_card]
  refine Nat.card_congr ((Equiv.subtypeEquivRight
    (q := fun y : Subgroup.centralizer {v} => (y : K) ^ e = 1) ?_).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (fun u => u ∈ Subgroup.centralizer {v})
      (fun u => u ^ e = 1)).trans (Equiv.subtypeEquivRight ?_)))
  · intro y
    rw [← Subgroup.coe_pow, OneMemClass.coe_eq_one]
  · intro u
    rw [Subgroup.mem_centralizer_singleton_iff, and_comm]

end ClassSums

lemma frob_zpowers_eq_iff {K : Type*} [Group K] [Fintype K] {x g : K} :
    Subgroup.zpowers x = Subgroup.zpowers g ↔ x ∈ Subgroup.zpowers g ∧ orderOf x = orderOf g := by
  constructor
  · intro h
    refine ⟨h ▸ Subgroup.mem_zpowers x, ?_⟩
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, h]
  · rintro ⟨hx, ho⟩
    apply Subgroup.eq_of_le_of_card_ge
    · exact Subgroup.zpowers_le.mpr hx
    · rw [Nat.card_zpowers, Nat.card_zpowers, ho]

lemma frob_fiber_card {K : Type*} [Group K] [Fintype K] [DecidableEq (Subgroup K)] (g : K) :
    (univ.filter fun x : K => Subgroup.zpowers x = Subgroup.zpowers g).card =
      (orderOf g).totient := by
  classical
  have h1 := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers g) (d := orderOf g)
    (by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers])
  rw [← h1]
  symm
  refine card_bij (fun a _ => (a : K)) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [frob_zpowers_eq_iff, Subgroup.orderOf_coe]
    exact ⟨a.2, ha⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨hx1, hx2⟩ := frob_zpowers_eq_iff.mp hx
    refine ⟨⟨x, hx1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← Subgroup.orderOf_coe]
    exact hx2

section Cyclic
variable {K : Type*} [Group K] [Fintype K]

lemma frob_totient_dvd (d : ℕ) : d.totient ∣ (univ.filter fun x : K => orderOf x = d).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun x : K => Subgroup.zpowers x)
    (s := univ.filter fun x : K => orderOf x = d)
    (t := (univ.filter fun x : K => orderOf x = d).image fun x => Subgroup.zpowers x)
    (fun x hx => mem_image_of_mem _ hx)]
  refine dvd_sum fun C hC => ?_
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hC
  simp only [mem_filter, mem_univ, true_and] at hg
  have : ((univ.filter fun x : K => orderOf x = d).filter
      fun x => Subgroup.zpowers x = Subgroup.zpowers g) =
      univ.filter fun x : K => Subgroup.zpowers x = Subgroup.zpowers g := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(frob_zpowers_eq_iff.mp h).2.trans hg, h⟩
  rw [this]
  refine dvd_of_eq ?_
  rw [← hg]
  convert (frob_fiber_card g).symm

lemma frob_cyc_eq_sum : (cyc K : ℚ) = ∑ x : K, 1 / ((orderOf x).totient : ℚ) := by
  classical
  set T : Finset (Subgroup K) := univ.image fun x : K => Subgroup.zpowers x with hT
  have hcyc : cyc K = T.card := by
    unfold cyc
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun H => by
      rw [Subgroup.isCyclic_iff_exists_zpowers_eq_top]
      simp [T])
  rw [hcyc, ← sum_fiberwise_of_maps_to (g := fun x : K => Subgroup.zpowers x) (t := T)
    (fun x _ => mem_image_of_mem _ (mem_univ x)), card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨g, _, rfl⟩ := mem_image.mp hC
  rw [sum_congr rfl (g := fun _ => 1 / ((orderOf g).totient : ℚ)), sum_const, nsmul_eq_mul]
  · have h3 : (univ.filter fun i : K => Subgroup.zpowers i = Subgroup.zpowers g).card =
        (orderOf g).totient := by
      convert frob_fiber_card g
    rw [h3]
    have : ((orderOf g).totient : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (orderOf_pos g)).ne'
    simp [this]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [(frob_zpowers_eq_iff.mp hx).2]

end Cyclic

section Frob

lemma frob_card_pow_succ {K : Type*} [Group K] [Fintype K] [DecidableEq K] {p : ℕ}
    (hp : p.Prime) (b : ℕ) :
    (univ.filter fun x : K => x ^ p ^ (b + 1) = 1).card =
      (univ.filter fun x : K => x ^ p ^ b = 1).card +
        (univ.filter fun x : K => orderOf x = p ^ (b + 1)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, ← orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      obtain ⟨i, hi, hx⟩ := (Nat.dvd_prime_pow hp).mp h
      rcases Nat.lt_or_ge i (b + 1) with h' | h'
      · left
        rw [hx]
        exact pow_dvd_pow p (by omega)
      · right
        rw [hx, show i = b + 1 by omega]
    · rintro (h | h)
      · exact h.trans (pow_dvd_pow p (Nat.le_succ b))
      · rw [h]
  · rw [disjoint_filter]
    intro x _ h1 h2
    rw [← orderOf_dvd_iff_pow_eq_one, h2] at h1
    have h3 := Nat.le_of_dvd (pow_pos hp.pos _) h1
    have h4 := Nat.pow_lt_pow_right hp.one_lt (show b < b + 1 by omega)
    omega

-- central elements with v ^ k = 1
def frob_Zk (K : Type*) [Group K] (k : ℕ) : Subgroup K where
  carrier := {v | v ^ k = 1 ∧ ∀ g : K, g * v = v * g}
  one_mem' := ⟨one_pow k, fun g => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · have hab : Commute a b := (ha2 b).symm
      rw [hab.mul_pow, ha1, hb1, one_mul]
    · intro g
      calc g * (a * b) = (g * a) * b := (mul_assoc _ _ _).symm
        _ = a * (g * b) := by rw [ha2 g, mul_assoc]
        _ = a * b * g := by rw [hb2 g, mul_assoc]
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨by rw [inv_pow, ha1, inv_one], fun g => ?_⟩
    exact Commute.inv_right (ha2 g)

lemma frob_Zk_card {K : Type*} [Group K] [Finite K] {p k : ℕ} (hp : p.Prime) (hk : ¬ p ∣ k) :
    ¬ p ∣ Nat.card (frob_Zk K k) := by
  intro h
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
  apply hk
  rw [← hx]
  apply orderOf_dvd_of_pow_eq_one
  apply Subtype.ext
  rw [Subgroup.coe_pow]
  exact x.2.1

lemma frob_local {K : Type*} [Group K] [Fintype K] [DecidableEq K] (v : K) (P : ℕ)
    (hP : P ∣ Fintype.card K)
    (hIH : Nat.gcd P (Nat.card (Subgroup.centralizer {v})) ∣
      Nat.card {y : Subgroup.centralizer {v} //
        y ^ Nat.gcd P (Nat.card (Subgroup.centralizer {v})) = 1}) :
    P ∣ (univ.filter fun u : K => u ^ P = 1 ∧ u * v = v * u).card * (frob_cls v).card := by
  set C := Subgroup.centralizer {v} with hC
  set g := Nat.gcd P (Nat.card C) with hg
  have h1 : Nat.card {y : C // y ^ P = 1} = Nat.card {y : C // y ^ g = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro h
      exact Nat.dvd_gcd h (orderOf_dvd_natCard y)
    · intro h
      exact h.trans (Nat.gcd_dvd_left _ _)
  have h2 : g ∣ (univ.filter fun u : K => u ^ P = 1 ∧ u * v = v * u).card := by
    rw [← frob_natCard_centralizer_pow, h1]
    exact hIH
  have h3 : P ∣ g * (frob_cls v).card := by
    have hc := frob_cls_card_mul v
    rw [← frob_natCard_centralizer] at hc
    have : P ∣ Nat.gcd (P * (frob_cls v).card) (Nat.card C * (frob_cls v).card) :=
      Nat.dvd_gcd (dvd_mul_right _ _) (by rw [mul_comm, hc]; exact hP)
    rwa [Nat.gcd_mul_right] at this
  exact h3.trans (Nat.mul_dvd_mul_right h2 _)

-- F2
theorem frob_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ (K : Type*) [Group K] [Finite K], Nat.card K = n → ∀ b : ℕ, p ^ b ∣ Nat.card K →
      p ^ b ∣ Nat.card {x : K // x ^ p ^ b = 1} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K _ _ hK
  have : DecidableEq K := Classical.decEq K
  have : Fintype K := Fintype.ofFinite K
  have hn0 : Fintype.card K ≠ 0 := Fintype.card_ne_zero
  set N := Fintype.card K with hN
  set m := N.factorization p with hm
  set k := N / p ^ m with hk
  have hNk : p ^ m * k = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hkp : ¬ p ∣ k := Nat.not_dvd_ordCompl hp hn0
  have hcop : Nat.Coprime (p ^ m) k := (Nat.coprime_ordCompl hp hn0).pow_left m
  -- Step A
  have hA : p ^ m ∣ (univ.filter fun x : K => x ^ p ^ m = 1).card := by
    have h1 := frob_decomp (K := K) hcop
    rw [hNk] at h1
    have hall : (univ.filter fun x : K => x ^ N = 1) = univ := by
      ext x
      simp [hN, pow_card_eq_one]
    rw [hall, card_univ, ← sum_filter_add_sum_filter_not _
      (fun v : K => ∀ g : K, g * v = v * g)] at h1
    have hcen : ∑ v ∈ (univ.filter fun v : K => v ^ k = 1).filter
        (fun v => ∀ g : K, g * v = v * g),
        (univ.filter fun u : K => u ^ p ^ m = 1 ∧ u * v = v * u).card =
        ((univ.filter fun v : K => v ^ k = 1).filter (fun v => ∀ g : K, g * v = v * g)).card *
          (univ.filter fun u : K => u ^ p ^ m = 1).card := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun v hv => ?_
      simp only [mem_filter, mem_univ, true_and] at hv
      congr 1
      ext u
      simp [hv.2 u]
    have hnc : p ^ m ∣ ∑ v ∈ (univ.filter fun v : K => v ^ k = 1).filter
        (fun v => ¬ ∀ g : K, g * v = v * g),
        (univ.filter fun u : K => u ^ p ^ m = 1 ∧ u * v = v * u).card := by
      refine frob_class_sum _ ?_
        (fun v => (univ.filter fun u : K => u ^ p ^ m = 1 ∧ u * v = v * u).card) ?_ _ ?_
      · intro v hv h
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        refine ⟨by rw [conj_pow, hv.1]; group, fun hc => hv.2 fun g => ?_⟩
        have := hc (h * g * h⁻¹)
        calc g * v = h⁻¹ * ((h * g * h⁻¹) * (h * v * h⁻¹)) * h := by group
          _ = h⁻¹ * ((h * v * h⁻¹) * (h * g * h⁻¹)) * h := by rw [this]
          _ = v * g := by group
      · intro v h
        exact frob_f_conj _ v h
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        apply frob_local v (p ^ m) (Dvd.intro k hNk)
        have hne : Subgroup.centralizer {v} ≠ ⊤ := by
          intro htop
          apply hv.2
          intro g
          have : g ∈ Subgroup.centralizer {v} := htop ▸ Subgroup.mem_top g
          exact Subgroup.mem_centralizer_singleton_iff.mp this
        have hlt : Nat.card (Subgroup.centralizer {v}) < n := by
          rw [← hK]
          exact lt_of_le_of_ne (Subgroup.card_le_card_group _)
            (fun h => hne ((Subgroup.card_eq_iff_eq_top _).mp h))
        obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hp).mp
          (Nat.gcd_dvd_left (p ^ m) (Nat.card (Subgroup.centralizer {v})))
        rw [hc]
        exact ih _ hlt _ rfl c (hc ▸ Nat.gcd_dvd_right _ _)
    rw [hcen] at h1
    have h2 : p ^ m ∣ ((univ.filter fun v : K => v ^ k = 1).filter
        (fun v => ∀ g : K, g * v = v * g)).card *
          (univ.filter fun u : K => u ^ p ^ m = 1).card :=
      by
        have hdiv : p ^ m ∣ Fintype.card K := Dvd.intro k hNk
        rw [h1] at hdiv
        exact (Nat.dvd_add_left hnc).mp hdiv
    have hZ : ¬ p ∣ ((univ.filter fun v : K => v ^ k = 1).filter
        (fun v => ∀ g : K, g * v = v * g)).card := by
      have := frob_Zk_card (K := K) hp hkp
      rwa [show Nat.card (frob_Zk K k) = ((univ.filter fun v : K => v ^ k = 1).filter
        (fun v => ∀ g : K, g * v = v * g)).card by
          rw [filter_filter, ← frob_natCard_eq_card]
          rfl] at this
    exact (Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hZ)).dvd_of_dvd_mul_left h2
  -- Step B
  have hB : ∀ j, p ^ (m - j) ∣ (univ.filter fun x : K => x ^ p ^ (m - j) = 1).card := by
    intro j
    induction j with
    | zero => simpa using hA
    | succ j ihj =>
      rcases Nat.eq_zero_or_pos (m - j) with h0 | hpos
      · rw [show m - (j + 1) = 0 by omega, pow_zero]
        exact one_dvd _
      · rw [show m - j = (m - (j + 1)) + 1 by omega, frob_card_pow_succ hp] at ihj
        have ht : p ^ (m - (j + 1)) ∣
            (univ.filter fun x : K => orderOf x = p ^ (m - (j + 1) + 1)).card := by
          refine dvd_trans ?_ (frob_totient_dvd _)
          rw [Nat.totient_prime_pow_succ hp]
          exact dvd_mul_right _ _
        exact (Nat.dvd_add_left ht).mp ((pow_dvd_pow p (Nat.le_succ _)).trans ihj)
  intro b hb
  rw [Nat.card_eq_fintype_card] at hb
  have hbm : b ≤ m := (hp.pow_dvd_iff_le_factorization hn0).mp hb
  have := hB (m - b)
  rw [show m - (m - b) = b by omega] at this
  rw [frob_natCard_eq_card]
  exact this

-- F3
theorem frob_main {K : Type*} [Group K] [Fintype K] [DecidableEq K] {n : ℕ}
    (hn : n ∣ Fintype.card K) : n ∣ (univ.filter fun x : K => x ^ n = 1).card := by
  have hcard0 : Fintype.card K ≠ 0 := Fintype.card_ne_zero
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hcard0 (zero_dvd_iff.mp hn)
  have hL0 : (univ.filter fun x : K => x ^ n = 1).card ≠ 0 := by
    apply card_ne_zero_of_mem (a := 1)
    simp
  rw [← Nat.factorization_prime_le_iff_dvd hn0 hL0]
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization hL0]
  set b := n.factorization p with hb
  have hcop : Nat.Coprime (p ^ b) (n / p ^ b) := (Nat.coprime_ordCompl hp hn0).pow_left b
  have hnb : p ^ b * (n / p ^ b) = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have h1 := frob_decomp (K := K) hcop
  rw [hnb] at h1
  rw [h1]
  refine frob_class_sum _ ?_
    (fun v => (univ.filter fun u : K => u ^ p ^ b = 1 ∧ u * v = v * u).card) ?_ _ ?_
  · intro v hv h
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [conj_pow, hv]
    group
  · intro v h
    exact frob_f_conj _ v h
  · intro v _
    apply frob_local v (p ^ b) ((Nat.ordProj_dvd n p).trans hn)
    obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow hp).mp
      (Nat.gcd_dvd_left (p ^ b) (Nat.card (Subgroup.centralizer {v})))
    rw [hc]
    exact frob_prime_pow hp _ _ rfl c (hc ▸ Nat.gcd_dvd_right _ _)

end Frob

theorem totient_dvd_card_orderOf_eq (d : ℕ) :
    d.totient ∣ (univ.filter fun x : G => orderOf x = d).card :=
  frob_totient_dvd d

theorem cyc_eq_sum (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (cyc G : ℚ) = ∑ x : G, 1 / ((orderOf x).totient : ℚ) :=
  frob_cyc_eq_sum

theorem frobenius {n : ℕ} (hn : n ∣ Fintype.card G) :
    n ∣ (univ.filter fun x : G => x ^ n = 1).card :=
  frob_main hn
end part1

section part2
theorem rich_sum_mul {m n : ℕ} (hmn : m.Coprime n) (f : ℕ → ℚ) :
    ∑ e ∈ (m * n).divisors, f e = ∑ e₁ ∈ m.divisors, ∑ e₂ ∈ n.divisors, f (e₁ * e₂) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hmn.mul_injOn_divisors,
    Finset.sum_product]

theorem rich_coprime {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : m.Coprime k)
    (Pm : ∀ a : ℕ → ℚ, (∀ d ∈ m.divisors, (d : ℚ) ≤ ∑ e ∈ d.divisors, a e) →
      (m.divisors.card : ℚ) ≤ ∑ e ∈ m.divisors, a e / (e.totient : ℚ))
    (Pk : ∀ a : ℕ → ℚ, (∀ d ∈ k.divisors, (d : ℚ) ≤ ∑ e ∈ d.divisors, a e) →
      (k.divisors.card : ℚ) ≤ ∑ e ∈ k.divisors, a e / (e.totient : ℚ))
    (a : ℕ → ℚ) (h : ∀ d ∈ (m * k).divisors, (d : ℚ) ≤ ∑ e ∈ d.divisors, a e) :
    ((m * k).divisors.card : ℚ) ≤ ∑ e ∈ (m * k).divisors, a e / (e.totient : ℚ) := by
  have hτk : (0 : ℚ) < k.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hk.ne')
  set c : ℕ → ℚ := fun e₁ => ∑ e₂ ∈ k.divisors, a (e₁ * e₂) / (e₂.totient : ℚ) with hc
  have hrhs : ∑ e ∈ (m * k).divisors, a e / (e.totient : ℚ)
      = ∑ e₁ ∈ m.divisors, c e₁ / (e₁.totient : ℚ) := by
    rw [rich_sum_mul hmk]
    apply Finset.sum_congr rfl
    intro e₁ he₁
    rw [hc, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e₂ he₂
    have hcop : e₁.Coprime e₂ :=
      Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors he₁)
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he₂) hmk)
    rw [Nat.totient_mul hcop, Nat.cast_mul, div_div, mul_comm (e₂.totient : ℚ)]
  have hkey : ∀ d₁ ∈ m.divisors, (d₁ : ℚ) * k.divisors.card ≤ ∑ e₁ ∈ d₁.divisors, c e₁ := by
    intro d₁ hd₁
    have hd₁pos : (0 : ℚ) < d₁ := by exact_mod_cast Nat.pos_of_mem_divisors hd₁
    have hcop1 : d₁.Coprime k := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd₁) hmk
    have hP := Pk (fun e₂ => (∑ e₁ ∈ d₁.divisors, a (e₁ * e₂)) / d₁) ?_
    · have heq : ∑ e₂ ∈ k.divisors, (∑ e₁ ∈ d₁.divisors, a (e₁ * e₂)) / d₁ / (e₂.totient : ℚ)
          = (∑ e₁ ∈ d₁.divisors, c e₁) / d₁ := by
        rw [hc]
        simp only [Finset.sum_div]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      rw [heq, le_div_iff₀ hd₁pos] at hP
      linarith
    · intro d₂ hd₂
      have hcop : d₁.Coprime d₂ :=
        Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hd₂) hcop1
      have hmem : d₁ * d₂ ∈ (m * k).divisors := by
        rw [Nat.mem_divisors]
        exact ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂),
          by positivity⟩
      have hh := h _ hmem
      rw [rich_sum_mul hcop, Nat.cast_mul] at hh
      rw [← Finset.sum_div, Finset.sum_comm, le_div_iff₀ hd₁pos]
      linarith
  have hP := Pm (fun e₁ => c e₁ / k.divisors.card) ?_
  · rw [hrhs, Nat.Coprime.card_divisors_mul hmk, Nat.cast_mul]
    have heq : ∑ e₁ ∈ m.divisors, c e₁ / k.divisors.card / (e₁.totient : ℚ)
        = (∑ e₁ ∈ m.divisors, c e₁ / (e₁.totient : ℚ)) / k.divisors.card := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [heq, le_div_iff₀ hτk] at hP
    linarith
  · intro d₁ hd₁
    rw [← Finset.sum_div, le_div_iff₀ hτk]
    exact hkey d₁ hd₁

theorem rich_chain {p : ℕ} (hp : p.Prime) (x : ℕ → ℚ) (A : ℕ)
    (hx : ∀ j ≤ A, (p : ℚ) ^ j ≤ ∑ i ∈ range (j + 1), x i) :
    (A + 1 : ℚ) + (∑ i ∈ range (A + 1), x i - (p : ℚ) ^ A) / ((p ^ A).totient : ℚ)
      ≤ ∑ j ∈ range (A + 1), x j / ((p ^ j).totient : ℚ) := by
  induction A with
  | zero => simp
  | succ A ih =>
    have ih' := ih (fun j hj => hx j (by omega))
    have hA := hx A (by omega)
    have hA1 := hx (A + 1) le_rfl
    rw [Finset.sum_range_succ] at hA1
    rw [Finset.sum_range_succ x (A + 1), Finset.sum_range_succ (fun j => x j / _) (A + 1)]
    have hφA : (0 : ℚ) < ((p ^ A).totient : ℚ) := by
      exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hφ1 : (((p ^ (A + 1)).totient : ℕ) : ℚ) = (p : ℚ) ^ A * ((p : ℚ) - 1) := by
      rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_le]
      push_cast
      ring
    have hle : ((p ^ A).totient : ℚ) ≤ ((p ^ (A + 1)).totient : ℚ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp.pos _))
        (Nat.totient_dvd_of_dvd (pow_dvd_pow p (Nat.le_succ A)))
    have hu : 0 ≤ ∑ i ∈ range (A + 1), x i - (p : ℚ) ^ A := by linarith
    have h1 : (∑ i ∈ range (A + 1), x i - (p : ℚ) ^ A) / ((p ^ (A + 1)).totient : ℚ)
        ≤ (∑ i ∈ range (A + 1), x i - (p : ℚ) ^ A) / ((p ^ A).totient : ℚ) :=
      div_le_div_of_nonneg_left hu hφA hle
    have hp0 : (p : ℚ) ≠ 0 := by positivity
    have hpm : (p : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (∑ i ∈ range (A + 1), x i + x (A + 1) - (p : ℚ) ^ (A + 1))
          / ((p ^ (A + 1)).totient : ℚ)
        = (∑ i ∈ range (A + 1), x i - (p : ℚ) ^ A) / ((p ^ (A + 1)).totient : ℚ)
          + x (A + 1) / ((p ^ (A + 1)).totient : ℚ) - 1 := by
      rw [hφ1]
      field_simp
      ring
    rw [h2]
    push_cast
    linarith

theorem rich_prime_pow {p : ℕ} (hp : p.Prime) (A : ℕ) (a : ℕ → ℚ)
    (h : ∀ d ∈ (p ^ A).divisors, (d : ℚ) ≤ ∑ e ∈ d.divisors, a e) :
    ((p ^ A).divisors.card : ℚ) ≤ ∑ e ∈ (p ^ A).divisors, a e / (e.totient : ℚ) := by
  have hx : ∀ j ≤ A, (p : ℚ) ^ j ≤ ∑ i ∈ range (j + 1), a (p ^ i) := by
    intro j hj
    have hmem : p ^ j ∈ (p ^ A).divisors := by
      rw [Nat.mem_divisors]
      exact ⟨pow_dvd_pow p hj, pow_ne_zero _ hp.ne_zero⟩
    have hh := h _ hmem
    rw [Nat.sum_divisors_prime_pow hp] at hh
    exact_mod_cast hh
  have key := rich_chain hp (fun i => a (p ^ i)) A hx
  have hφA : (0 : ℚ) < ((p ^ A).totient : ℚ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
  have hnn : 0 ≤ (∑ i ∈ range (A + 1), a (p ^ i) - (p : ℚ) ^ A) / ((p ^ A).totient : ℚ) :=
    div_nonneg (by linarith [hx A le_rfl]) hφA.le
  rw [Nat.sum_divisors_prime_pow hp, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range]
  push_cast
  linarith

theorem richard_arith (n : ℕ) (hn : 0 < n) (a : ℕ → ℚ)
    (h : ∀ d ∈ n.divisors, (d : ℚ) ≤ ∑ e ∈ d.divisors, a e) :
    (n.divisors.card : ℚ) ≤ ∑ e ∈ n.divisors, a e / (e.totient : ℚ) := by
  clear hn
  revert a h
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p A hp _ => intro a h; exact rich_prime_pow hp A a h
  | zero => intro a _; simp
  | one => intro a h; simpa using h 1 (by simp)
  | coprime m k hm hk hmk Pm Pk => intro a h; exact rich_coprime (by omega) (by omega) hmk Pm Pk a h
end part2

section main
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
theorem main_richard : (Fintype.card G).divisors.card ≤ cyc G := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have key := richard_arith (Fintype.card G) hpos
    (fun e => ((univ.filter fun x : G => orderOf x = e).card : ℚ)) (by
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      rw [← Nat.cast_sum, sum_card_orderOf_eq_card_pow_eq_one hd0]
      have hdv := frobenius (G := G) (Nat.dvd_of_mem_divisors hd)
      have hpos' : 0 < (univ.filter fun x : G => x ^ d = 1).card :=
        Finset.card_pos.mpr ⟨1, by simp⟩
      exact_mod_cast Nat.le_of_dvd hpos' hdv)
  have hsum : ∑ e ∈ (Fintype.card G).divisors,
      ((univ.filter fun x : G => orderOf x = e).card : ℚ) / (e.totient : ℚ)
        = ∑ x : G, 1 / ((orderOf x).totient : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := orderOf) (t := (Fintype.card G).divisors)
      (fun x _ => Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (e.totient : ℚ))]
    · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_one_div]
    · intro x hx
      rw [(Finset.mem_filter.mp hx).2]
  have := key.trans (le_of_eq (hsum.trans (cyc_eq_sum G).symm))
  exact_mod_cast this

end main

end OMA.Cyc405065

theorem OMA.solution : type_of% @OMA.S_mo_405065.main := by
  intro G _ hfin
  classical
  letI : Fintype G := Fintype.ofFinite G
  have h1 := OMA.Cyc405065.main_richard (G := G)
  rw [Nat.card_eq_fintype_card]
  refine h1.trans ?_
  unfold OMA.Cyc405065.cyc
  exact Nat.card_le_card_of_injective (fun H => H.1) (fun a b h => Subtype.ext h)
