import OMAStatements.S_mo_209033

/- Infinitely many zeros on the critical line, by a Hardy Z-function style argument.
On Re s = 1/2 the equation is equivalent to Re(H(s) conj(V(s))) = 0, where
H(s) = pi^(-s/2) Gamma(s/2) and V(s) = 1 - 2^(-s) (duplication and reflection formulas).
The complex Stirling formula with explicit remainder (Gamma_eq_exp, norm_theta_lt) is reused,
with comments removed, from the accepted proof DirichletDivisorProblem.divisor_error_hardy
in this repository (Apache License 2.0). The phase of H conj(V) tends to infinity, so the
real part changes sign beyond every height, and the intermediate value theorem gives zeros. -/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real Nat
namespace HardyOmegaFC.Vendor.Stirling
noncomputable def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u
lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]
noncomputable def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1
noncomputable def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))
lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw
lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 := slitPlane_ne_zero (slit hw u)
noncomputable def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹
lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring
lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop
lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring
noncomputable def phi (v s : ℝ) : ℝ := s / (v ^ 2 * √(s ^ 2 + v ^ 2))
lemma hasDerivAt_phi {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (phi v) (1 / ((s ^ 2 + v ^ 2) * √(s ^ 2 + v ^ 2))) s := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (v ^ 2)
  have H := (hasDerivAt_id s).div ((hs.sqrt hq.ne').const_mul (v ^ 2))
    (by positivity)
  have hsq := Real.sq_sqrt hq.le
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · symm
    simp only [id]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [hsq]; ring
  all_goals simp [phi]
lemma abs_phi_le {v : ℝ} (hv : v ≠ 0) (s : ℝ) : |phi v s| ≤ 1 / v ^ 2 := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hv2 : 0 < v ^ 2 := by positivity
  have habs : |s| ≤ √(s ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi, abs_div, abs_of_pos (by positivity : 0 < v ^ 2 * √(s ^ 2 + v ^ 2)), div_le_div_iff₀
    (by positivity) hv2]
  nlinarith
lemma norm_integrand_le {w : ℂ} (hw : w.im ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
      * √((w.re + u) ^ 2 + w.im ^ 2))) := by
  have hq : 0 < (w.re + u) ^ 2 + w.im ^ 2 := by positivity
  have hn : ‖w + (u : ℂ)‖ = √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hcube : ‖w + (u : ℂ)‖ ^ 3 = ((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [hn, pow_succ, Real.sq_sqrt hq.le]
  rw [norm_div, norm_pow, hcube, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div (|B3 u|)]
  gcongr
  exact abs_B3_le hu.1 hu.2
lemma norm_hT_le {w : ℂ} (hw : w.im ≠ 0) :
    ‖hT w‖ ≤ 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
  rw [hT_eq_integral hw, norm_mul]
  have hb : ∀ u : ℝ, 0 < (w.re + u) ^ 2 + w.im ^ 2 := fun u => by positivity
  have hcont : Continuous fun u : ℝ => 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) (fun u => ?_)
    have := hb u; positivity
  have hI : ∫ u in (0 : ℝ)..1, 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2))
      = phi w.im (w.re + 1) - phi w.im w.re := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun u => phi w.im (w.re + u))
      (fun u _ => ((hasDerivAt_phi hw (w.re + u)).comp u ((hasDerivAt_id u).const_add w.re)).congr_deriv
        (by simp)) (hcont.intervalIntegrable _ _)]
    simp
  calc ‖-(1 / 3 : ℂ)‖ * ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖
      ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ := by
        gcongr
        · norm_num
        · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
          * √((w.re + u) ^ 2 + w.im ^ 2))) := by
        gcongr
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_integrand hw).norm.intervalIntegrable _ _)
          ((hcont.const_mul _).intervalIntegrable _ _) (fun u hu => norm_integrand_le hw hu)
    _ = 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
        rw [intervalIntegral.integral_const_mul, hI]; ring
lemma norm_hT_add_le {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ‖hT (z + k)‖ ≤ 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) := by
  have hw : (z + k).im ≠ 0 := by simpa using hz
  have := norm_hT_le hw
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at this
  push_cast; convert this using 3; ring_nf
lemma sum_norm_hT_le {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) := by
  calc ∑ k ∈ Finset.range n, ‖hT (z + k)‖
      ≤ ∑ k ∈ Finset.range n, 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) :=
        Finset.sum_le_sum fun k _ => norm_hT_add_le hz k
    _ = 1 / 48 * (phi z.im (z.re + n) - phi z.im (z.re + (0 : ℕ))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => phi z.im (z.re + k))]
    _ ≤ 1 / 48 * (1 / z.im ^ 2 + 1 / z.im ^ 2) := by
        have h1 := abs_phi_le hz (z.re + n)
        have h2 := abs_phi_le hz (z.re + (0 : ℕ))
        rw [abs_le] at h1 h2
        gcongr; linarith
    _ = 1 / (24 * z.im ^ 2) := by
        have : z.im ^ 2 ≠ 0 := by positivity
        field_simp; ring
lemma summable_hT {z : ℂ} (hz : z.im ≠ 0) : Summable fun k : ℕ => hT (z + k) :=
  Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))
lemma norm_tsum_hT_le {z : ℂ} (hz : z.im ≠ 0) : ‖∑' k : ℕ, hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) :=
  (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))
noncomputable def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)
theorem norm_theta_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖theta z‖ ≤ 1 / (12 * |z.im|) + 1 / (24 * z.im ^ 2) := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tsum_hT_le hz))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  gcongr
  exact Complex.abs_im_le_norm z
theorem norm_theta_lt {z : ℂ} (hz : 1 < |z.im|) : ‖theta z‖ < 1 / (12 * (|z.im| - 1)) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  refine (norm_theta_le hz0).trans_lt ?_
  set v := |z.im| with hv
  have hsq : z.im ^ 2 = v ^ 2 := (sq_abs _).symm
  rw [hsq]
  have hv1 : 0 < v - 1 := by linarith
  have hv0 : 0 < v := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hv0 hv1, mul_pos (mul_pos hv0 hv0) hv1]
lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring
lemma GammaSeq_eq_exp {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (n ! : ℕ) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm
lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * π) / 2)) := by
  have h := ((Real.continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √π + 1 / 2 * Real.log 2 = Real.log (2 * π) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring
lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz n
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring
lemma tendsto_sum_gT {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := ((hf.const_sub (1 / (12 * z))).add hS)
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ))) - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ))))
      + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm
theorem Gamma_eq_exp {z : ℂ} (hz : z.im ≠ 0) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring
theorem vertical_stirling {z : ℂ} (hz : 1 < |z.im|) :
    ∃ θ : ℂ, ‖θ‖ < 1 / (12 * (|z.im| - 1)) ∧
      Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + θ) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  exact ⟨theta z, norm_theta_lt hz, Gamma_eq_exp hz0⟩
end HardyOmegaFC.Vendor.Stirling
namespace OMA.P209033

noncomputable def H (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)
noncomputable def V (s : ℂ) : ℂ := 1 - (2 : ℂ) ^ (-s)
noncomputable def sl (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I

lemma sl_re (t : ℝ) : (sl t).re = 1 / 2 := by simp [sl]
lemma sl_im (t : ℝ) : (sl t).im = t := by simp [sl]

lemma hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

lemma chi_H {s : ℂ} (hs : s.re = 1 / 2) :
    (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
      Complex.Gamma (1 - s) * H s = H (1 - s) := by
  have hG1 : Complex.Gamma (1 - s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp [hs]; norm_num
  have hsin : Complex.sin ((Real.pi : ℂ) * (s / 2)) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have := congrArg Complex.re hk
    simp [hs] at this
    have h2 : (k : ℝ) = 1 / 4 := by
      field_simp at this
      nlinarith [Real.pi_pos]
    have h3 : (0 : ℝ) < k := by rw [h2]; norm_num
    have h4 : (k : ℝ) < 1 := by rw [h2]; norm_num
    have h5 : (0 : ℤ) < k := by exact_mod_cast h3
    have h6 : k < (1 : ℤ) := by exact_mod_cast h4
    omega
  have hd := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
  rw [show (1 - s) / 2 + 1 / 2 = 1 - s / 2 by ring, show 2 * ((1 - s) / 2) = 1 - s by ring,
    show (1 : ℂ) - (1 - s) = s by ring] at hd
  have hr := Complex.Gamma_mul_Gamma_one_sub (s / 2)
  rw [eq_div_iff hsin] at hr
  have key : (Real.pi : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) =
      (Real.pi : ℂ) ^ (-(1 - s) / 2) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    conv_lhs => rw [show (Real.pi : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) =
      (Real.pi : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (1 : ℂ) by rw [Complex.cpow_one]]
    rw [← Complex.cpow_add _ _ hpi, ← Complex.cpow_add _ _ hpi, ← Complex.cpow_add _ _ hpi]
    congr 1
    push_cast
    ring
  unfold H
  rw [mul_div_assoc]
  apply mul_right_cancel₀ hG1
  linear_combination ((2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
    (Real.pi : ℂ) ^ (-s / 2)) * hr - (Real.pi : ℂ) ^ (-(1 - s) / 2) * hd +
    ((2 : ℂ) ^ s * Complex.Gamma (1 - s)) * key

lemma conj_sl {s : ℂ} (hs : s.re = 1 / 2) : (starRingEnd ℂ) s = 1 - s := by
  apply Complex.ext <;> simp <;> linarith

lemma conj_H {s : ℂ} (hs : s.re = 1 / 2) : (starRingEnd ℂ) (H s) = H (1 - s) := by
  have hc := conj_sl hs
  unfold H
  rw [Complex.cpow_def_of_ne_zero hpi, Complex.cpow_def_of_ne_zero hpi, map_mul,
    ← Complex.exp_conj, ← Complex.Gamma_conj, ← Complex.ofReal_log Real.pi_pos.le]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  congr 2
  · simp [hc, h2]
  · simp [hc, h2]

lemma norm_two_cpow (w : ℂ) : ‖(2 : ℂ) ^ w‖ = (2 : ℝ) ^ w.re := by
  have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]

lemma V_re_pos {s : ℂ} (hs : s.re = 1 / 2) : 0 < (V s).re := by
  have h1 : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_two_cpow]
    simp [hs]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 := Complex.re_le_norm ((2 : ℂ) ^ (-s))
  simp only [V, Complex.sub_re, Complex.one_re]
  linarith

lemma V_ne {s : ℂ} (hs : s.re = 1 / 2) : V s ≠ 0 := by
  intro h; have := V_re_pos hs; rw [h] at this; simp at this

lemma f_eq {s : ℂ} (hs : s.re = 1 / 2) :
    ((2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1)) / ((2 : ℂ) ^ s - 1) = (starRingEnd ℂ) (V s) / V s := by
  have hc := conj_sl hs
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hconj : (starRingEnd ℂ) (V s) = 1 - (2 : ℂ) ^ (s - 1) := by
    unfold V
    rw [map_sub, map_one, Complex.cpow_def_of_ne_zero two0, Complex.cpow_def_of_ne_zero two0,
      ← Complex.exp_conj]
    have hl : (starRingEnd ℂ) (Complex.log 2) = Complex.log 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
        Complex.conj_ofReal]
    congr 2
    simp [hc, hl]
    ring
  have hden : (2 : ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have h1 : ‖(2 : ℂ) ^ s‖ = 1 := by rw [sub_eq_zero.mp h]; simp
    rw [norm_two_cpow, hs] at h1
    have : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith
  rw [hconj, div_eq_div_iff hden (V_ne hs)]
  have hXY : (2 : ℂ) ^ (2 * s - 1) = (2 : ℂ) ^ s * (2 : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_add _ _ two0]; congr 1; ring
  have hXZ : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ two0, add_neg_cancel, Complex.cpow_zero]
  unfold V
  rw [hXY]
  linear_combination ((2 : ℂ) ^ (s - 1) - 1) * hXZ

lemma H_ne {s : ℂ} (hs : s.re = 1 / 2) : H s ≠ 0 := by
  unfold H
  apply mul_ne_zero
  · rw [Complex.cpow_def_of_ne_zero hpi]; exact Complex.exp_ne_zero _
  · apply Complex.Gamma_ne_zero_of_re_pos; simp [hs]

lemma eq_of_re {s : ℂ} (hs : s.re = 1 / 2) (h : (H s * (starRingEnd ℂ) (V s)).re = 0) :
    (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) +
        ((2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1)) / ((2 : ℂ) ^ s - 1) = 0 := by
  rw [f_eq hs]
  have h1 := chi_H hs
  have hG : H (1 - s) * V s = -(H s * (starRingEnd ℂ) (V s)) := by
    have e : (starRingEnd ℂ) (H s * (starRingEnd ℂ) (V s)) = -(H s * (starRingEnd ℂ) (V s)) := by
      apply Complex.ext
      · simp only [Complex.conj_re, Complex.neg_re, h, neg_zero]
      · simp only [Complex.conj_im, Complex.neg_im]
    rw [← e, map_mul, Complex.conj_conj, conj_H hs]
  have hinv : V s * (V s)⁻¹ = 1 := mul_inv_cancel₀ (V_ne hs)
  set c := (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) with hcdef
  have hm : (c + (starRingEnd ℂ) (V s) / V s) * (H s * V s) = 0 := by
    rw [div_eq_mul_inv]
    linear_combination V s * h1 + ((starRingEnd ℂ) (V s) * H s) * hinv + hG
  rcases mul_eq_zero.mp hm with h | h
  · exact h
  · exact absurd h (mul_ne_zero (H_ne hs) (V_ne hs))


open HardyOmegaFC.Vendor.Stirling

noncomputable def zz (t : ℝ) : ℂ := sl t / 2

noncomputable def W0 (t : ℝ) : ℂ :=
  Complex.log (Real.pi : ℂ) * (-(sl t) / 2) +
   ((zz t - 1 / 2) * Complex.log (zz t) - zz t + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) +
   Complex.log ((starRingEnd ℂ) (V (sl t)))

noncomputable def Phi (t : ℝ) : ℝ := (W0 t).im

noncomputable def R (t : ℝ) : ℝ := (H (sl t) * (starRingEnd ℂ) (V (sl t))).re

lemma zz_re (t : ℝ) : (zz t).re = 1 / 4 := by simp [zz, sl]; norm_num
lemma zz_im (t : ℝ) : (zz t).im = t / 2 := by simp [zz, sl]

lemma R_eq {t : ℝ} (ht : 4 ≤ t) :
    R t = Real.exp ((W0 t + theta (zz t)).re) * Real.cos (Phi t + (theta (zz t)).im) := by
  have hz : (zz t).im ≠ 0 := by rw [zz_im]; linarith
  have hV : (starRingEnd ℂ) (V (sl t)) ≠ 0 := by
    rw [map_ne_zero]; exact V_ne (sl_re t)
  have hG := Gamma_eq_exp hz
  have e : H (sl t) * (starRingEnd ℂ) (V (sl t)) = Complex.exp (W0 t + theta (zz t)) := by
    unfold H W0
    rw [Complex.cpow_def_of_ne_zero hpi]
    rw [show sl t / 2 = zz t from rfl, hG]
    conv_lhs => rw [← Complex.exp_log hV]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  unfold R Phi
  rw [e, Complex.exp_re, Complex.add_im]

lemma cont_R : Continuous R := by
  unfold R H V
  have hg : Continuous fun t : ℝ => Complex.Gamma (sl t / 2) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply ContinuousAt.comp (g := Complex.Gamma)
    · apply (Complex.differentiableAt_Gamma _ _).continuousAt
      intro m hm
      have := congrArg Complex.re hm
      simp [sl] at this
      have := m.cast_nonneg (α := ℝ)
      linarith
    · unfold sl; fun_prop
  apply Complex.continuous_re.comp
  apply Continuous.mul
  · apply Continuous.mul
    · exact Continuous.const_cpow (by unfold sl; fun_prop) (Or.inl hpi)
    · exact hg
  · apply Complex.continuous_conj.comp
    apply Continuous.sub continuous_const
    exact Continuous.const_cpow (by unfold sl; fun_prop) (Or.inl two_ne_zero)

lemma cont_Phi : Continuous Phi := by
  unfold Phi W0
  apply Complex.continuous_im.comp
  have hz : Continuous zz := by unfold zz sl; fun_prop
  have hlz : Continuous fun t => Complex.log (zz t) := by
    apply Continuous.clog hz
    intro t
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [zz_re]; norm_num))
  have hcv : Continuous fun t => (starRingEnd ℂ) (V (sl t)) := by
    unfold V
    apply Complex.continuous_conj.comp
    apply Continuous.sub continuous_const
    exact Continuous.const_cpow (by unfold sl; fun_prop) (Or.inl two_ne_zero)
  have hlv : Continuous fun t => Complex.log ((starRingEnd ℂ) (V (sl t))) := by
    apply Continuous.clog hcv
    intro t
    apply Complex.mem_slitPlane_iff.mpr (Or.inl _)
    rw [Complex.conj_re]
    exact V_re_pos (sl_re t)
  have hs : Continuous sl := by unfold sl; fun_prop
  fun_prop

lemma Phi_ge {t : ℝ} (ht : 0 < t) :
    t / 2 * (Real.log (t / 2) - Real.log Real.pi - 1) - 2 * Real.pi ≤ Phi t := by
  have hlogpi : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hsim : (-(sl t) / 2 : ℂ).im = -(t / 2) := by simp [sl]; ring
  have hsre : (-(sl t) / 2 : ℂ).re = -(1 / 4) := by simp [sl]; norm_num
  have h12re : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
  have h12im : ((1 : ℂ) / 2).im = 0 := by norm_num
  have e : Phi t = Real.log Real.pi * (-(t / 2)) + ((1 / 4 - 1 / 2) * Complex.arg (zz t) +
      t / 2 * Real.log ‖zz t‖ - t / 2) + Complex.arg ((starRingEnd ℂ) (V (sl t))) := by
    unfold Phi W0
    rw [hlogpi]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_re, Complex.log_im, zz_re, zz_im, Complex.sub_re, hsim, hsre,
      h12re, h12im]
    ring
  rw [e]
  have h1 := Complex.neg_pi_lt_arg (zz t)
  have h2 := Complex.arg_le_pi (zz t)
  have h3 := Complex.neg_pi_lt_arg ((starRingEnd ℂ) (V (sl t)))
  have h4 : Real.log (t / 2) ≤ Real.log ‖zz t‖ := by
    apply Real.log_le_log (by positivity)
    have := Complex.abs_im_le_norm (zz t)
    rw [zz_im, abs_of_pos (by positivity)] at this
    exact this
  have h5 : t / 2 * Real.log (t / 2) ≤ t / 2 * Real.log ‖zz t‖ :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  nlinarith [Real.pi_pos]

lemma Phi_unbounded (M T : ℝ) : ∃ t, T ≤ t ∧ M ≤ Phi t := by
  set m := max (max (M + 2 * Real.pi) 1) T with hmdef
  have hM : M + 2 * Real.pi ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1m : 1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTm : T ≤ m := le_max_right _ _
  have hE := Real.add_one_le_exp (1 + m)
  have hpi3 := Real.pi_gt_three
  refine ⟨2 * Real.pi * Real.exp (1 + m), ?_, ?_⟩
  · nlinarith [Real.exp_pos (1 + m)]
  · have ht : 0 < 2 * Real.pi * Real.exp (1 + m) := by positivity
    have hb := Phi_ge ht
    have hlog : Real.log (2 * Real.pi * Real.exp (1 + m) / 2) = Real.log Real.pi + (1 + m) := by
      rw [show 2 * Real.pi * Real.exp (1 + m) / 2 = Real.pi * Real.exp (1 + m) by ring,
        Real.log_mul Real.pi_ne_zero (Real.exp_ne_zero _), Real.log_exp]
    rw [hlog] at hb
    have hE1 : 1 ≤ Real.pi * Real.exp (1 + m) := by nlinarith
    have := mul_nonneg (sub_nonneg.mpr hE1) (by linarith : (0 : ℝ) ≤ m)
    nlinarith

lemma exists_zero (T : ℝ) : ∃ t, T ≤ t ∧ R t = 0 := by
  set T1 := max T 4 with hT1
  set k : ℤ := ⌈Phi T1 / (2 * Real.pi)⌉ with hk
  set c0 : ℝ := (k : ℝ) * (2 * Real.pi) with hc0def
  have hp : 0 < 2 * Real.pi := by positivity
  have hc0 : Phi T1 ≤ c0 := by
    have := Int.le_ceil (Phi T1 / (2 * Real.pi))
    rw [div_le_iff₀ hp] at this
    exact this
  obtain ⟨t1, ht1, hPhi1⟩ := Phi_unbounded (c0 + Real.pi) T1
  have hcont := cont_Phi
  obtain ⟨a, ha, hPa⟩ := intermediate_value_Icc ht1 hcont.continuousOn
    (show c0 ∈ Set.Icc (Phi T1) (Phi t1) from ⟨hc0, by linarith [Real.pi_pos]⟩)
  obtain ⟨b, hb, hPb⟩ := intermediate_value_Icc ht1 hcont.continuousOn
    (show c0 + Real.pi ∈ Set.Icc (Phi T1) (Phi t1) from ⟨by linarith [Real.pi_pos], hPhi1⟩)
  have hθ : ∀ t, T1 ≤ t → |(theta (zz t)).im| < Real.pi / 2 := by
    intro t ht
    have h4 : 4 ≤ t := le_trans (le_max_right _ _) ht
    have hz : 1 < |(zz t).im| := by rw [zz_im, abs_of_pos (by linarith)]; linarith
    have h1 := norm_theta_lt hz
    have h2 := Complex.abs_im_le_norm (theta (zz t))
    rw [zz_im, abs_of_pos (by linarith)] at h1
    have h3 : 1 / (12 * (t / 2 - 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith [Real.pi_gt_three]
  have hRa : 0 < R a := by
    have h4 : 4 ≤ a := le_trans (le_max_right _ _) ha.1
    rw [R_eq h4, hPa]
    apply mul_pos (Real.exp_pos _)
    rw [show c0 + (theta (zz a)).im = (theta (zz a)).im + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
    have := abs_lt.mp (hθ a ha.1)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hRb : R b < 0 := by
    have h4 : 4 ≤ b := le_trans (le_max_right _ _) hb.1
    rw [R_eq h4, hPb]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    rw [show c0 + Real.pi + (theta (zz b)).im =
        ((theta (zz b)).im + Real.pi) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have := abs_lt.mp (hθ b hb.1)
    have : 0 < Real.cos (theta (zz b)).im := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨c, hc, hRc⟩ := intermediate_value_uIcc (a := a) (b := b) cont_R.continuousOn
    (show (0 : ℝ) ∈ Set.uIcc (R a) (R b) from Set.mem_uIcc.mpr (Or.inr ⟨hRb.le, hRa.le⟩))
  refine ⟨c, ?_, hRc⟩
  have h1 : min a b ≤ c := (Set.mem_uIcc.mp hc).elim (fun h => le_trans (min_le_left _ _) h.1)
    (fun h => le_trans (min_le_right _ _) h.1)
  have h2 : T ≤ min a b :=
    le_min (le_trans (le_max_left _ _) ha.1) (le_trans (le_max_left _ _) hb.1)
  linarith

end OMA.P209033

theorem OMA.solution : type_of% @OMA.S_mo_209033.main := by
  apply Set.Infinite.of_image Complex.im
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨t, ht, hR⟩ := OMA.P209033.exists_zero (a + 1)
  refine ⟨t, ⟨OMA.P209033.sl t, ⟨OMA.P209033.sl_re t,
    OMA.P209033.eq_of_re (OMA.P209033.sl_re t) hR⟩, OMA.P209033.sl_im t⟩, by linarith⟩
