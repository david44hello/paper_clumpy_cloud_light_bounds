-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Analysis.LFunction

/-!
# Slant optical depths of a spherical shell

The substitution from the impact parameter to its relative square, the thin-shell limit, and the
closed form for `r⁻²` winds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RadiativeBounds

/-- The substitution `u = b²/R²`. -/
theorem integral_impact_substitution {R : ℝ} (hR : 0 < R) (τ : ℝ → ℝ) :
    4 / R ^ 2 * (∫ b in (0 : ℝ)..R, b / (2 + τ b)) =
      ∫ u in (0 : ℝ)..1, 2 / (2 + τ (R * √u)) := by
  have hderiv : ∀ b ∈ Ioo 0 R, HasDerivWithinAt (fun b => (b / R) ^ 2) (2 * b / R ^ 2)
      (Ioo 0 R) b := fun b _ => by
    have h1 : HasDerivAt (fun b => (b / R) ^ 2) (2 * (b / R) * (1 / R)) b := by
      have h2 := ((hasDerivAt_id b).div_const R).pow 2
      exact h2.congr_deriv (by simp)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp
  have hinj : InjOn (fun b => (b / R) ^ 2) (Ioo 0 R) := fun b hb c hc h => by
    have h1 : b / R = c / R :=
      (pow_left_inj₀ (div_pos hb.1 hR).le (div_pos hc.1 hR).le two_ne_zero).1 h
    field_simp at h1
    exact h1
  have himage : (fun b => (b / R) ^ 2) '' Ioo 0 R = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨b, hb, rfl⟩
      have h1 : 0 < b / R := div_pos hb.1 hR
      have h2 : b / R < 1 := (div_lt_one hR).2 hb.2
      exact ⟨by positivity, by nlinarith⟩
    · intro hu
      refine ⟨R * √u, ⟨mul_pos hR (Real.sqrt_pos.2 hu.1), ?_⟩, ?_⟩
      · have h1 : √u < 1 := by
          rw [Real.sqrt_lt' one_pos]
          linarith [hu.2]
        nlinarith
      · simp only
        rw [mul_div_cancel_left₀ _ hR.ne', Real.sq_sqrt hu.1.le]
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    fun u => 2 / (2 + τ (R * √u))
  rw [himage] at h
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
  have h1 : R * √((b / R) ^ 2) = b := by
    rw [Real.sqrt_sq (div_pos hb.1 hR).le]
    field_simp
  simp only [h1, smul_eq_mul]
  rw [abs_of_nonneg (by have := hb.1; positivity)]
  ring

/-- The thin-shell integral is the function `L`. -/
theorem integral_thin_eq_Lfun {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ u in (0 : ℝ)..1, 2 / (2 + τ / √(1 - u)) = Lfun τ := by
  rcases hτ.eq_or_lt with rfl | hτ
  · simp [Lfun_zero]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t => 1 - t ^ 2) (-(2 * t))
      (Ioo 0 1) t := fun t _ => by
    have h1 := ((hasDerivAt_id t).pow 2).const_sub 1
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    simp
  have hinj : InjOn (fun t : ℝ => 1 - t ^ 2) (Ioo 0 1) := fun b hb c hc h => by
    have h1 : b ^ 2 = c ^ 2 := by
      simp only at h
      linarith
    exact (pow_left_inj₀ hb.1.le hc.1.le two_ne_zero).1 h1
  have himage : (fun t : ℝ => 1 - t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · intro hu
      refine ⟨√(1 - u), ⟨Real.sqrt_pos.2 (by linarith [hu.2]), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos]
        linarith [hu.1]
      · simp only
        rw [Real.sq_sqrt (by linarith [hu.2])]
        ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    fun u => 2 / (2 + τ / √(1 - u))
  rw [himage] at h
  rw [Lfun_eq_four_mul_integral hτ, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 := ht.1
  have h1 : √(1 - (1 - t ^ 2)) = t := by
    rw [sub_sub_cancel, Real.sqrt_sq ht0.le]
  simp only [h1, smul_eq_mul]
  rw [abs_neg, abs_of_nonneg (by positivity)]
  field_simp
  ring

/-- Bounds of the slant factor at the impact parameter `b = R₁ √u`. -/
theorem slant_factor_bounds {R1 R2 r u : ℝ} (h1 : 0 < R1) (hr : r ∈ Icc R1 R2)
    (hu : u ∈ Ico (0 : ℝ) 1) :
    1 / √(1 - u * (R1 / R2) ^ 2) ≤ 1 / √(1 - (R1 * √u) ^ 2 / r ^ 2) ∧
      1 / √(1 - (R1 * √u) ^ 2 / r ^ 2) ≤ 1 / √(1 - u) := by
  have hr0 : 0 < r := h1.trans_le hr.1
  have hR2 : 0 < R2 := hr0.trans_le hr.2
  have he : (R1 * √u) ^ 2 / r ^ 2 = u * (R1 / r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu.1, div_pow]
    ring
  have h2 : R1 / R2 ≤ R1 / r := div_le_div_of_nonneg_left h1.le hr0 hr.2
  have h3 : R1 / r ≤ 1 := (div_le_one hr0).2 hr.1
  have h4 : (R1 / R2) ^ 2 ≤ (R1 / r) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 : (R1 / r) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
  have h6 : 0 < 1 - u := by linarith [hu.2]
  rw [he]
  constructor
  · refine one_div_le_one_div_of_le (Real.sqrt_pos.2 ?_) (Real.sqrt_le_sqrt ?_)
    · nlinarith [hu.1]
    · nlinarith [mul_le_mul_of_nonneg_left h4 hu.1]
  · refine one_div_le_one_div_of_le (Real.sqrt_pos.2 h6) (Real.sqrt_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left h5 hu.1]

theorem intervalIntegrable_slant {R1 R2 b : ℝ} (h1 : 0 < R1) (h2 : R1 < R2) {χ : ℝ → ℝ}
    (hχ : IntervalIntegrable χ volume R1 R2) (hb : b ∈ Ico 0 R1) :
    IntervalIntegrable (fun r => χ r / √(1 - b ^ 2 / r ^ 2)) volume R1 R2 := by
  simp only [div_eq_mul_inv]
  refine hχ.mul_continuousOn ?_
  rw [uIcc_of_le h2.le]
  intro r hr
  have hr0 : 0 < r := h1.trans_le hr.1
  have h3 : 0 < 1 - b ^ 2 * (r ^ 2)⁻¹ := by
    rw [sub_pos, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (hb.2.trans_le hr.1) hb.1 two_ne_zero
  have h4 : ContinuousAt (fun r : ℝ => 1 - b ^ 2 * (r ^ 2)⁻¹) r :=
    continuousAt_const.sub (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀
      (pow_ne_zero 2 hr0.ne')))
  exact (h4.sqrt.inv₀ (Real.sqrt_pos.2 h3).ne').continuousWithinAt

/-- **The thin-shell limit.** At fixed radial depth the bound of the shell tends to `L(τ)`. -/
theorem tendsto_integral_slant {R1 R2 : ℕ → ℝ} (h1 : ∀ n, 0 < R1 n) (h2 : ∀ n, R1 n < R2 n)
    {τ : ℝ} {χ : ℕ → ℝ → ℝ} (hχ : ∀ n r, 0 ≤ χ n r)
    (hint : ∀ n, IntervalIntegrable (χ n) volume (R1 n) (R2 n))
    (hτ : ∀ n, ∫ r in (R1 n)..(R2 n), χ n r = τ)
    (hthin : Tendsto (fun n => R1 n / R2 n) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, 2 / (2 + ∫ r in (R1 n)..(R2 n),
      χ n r / √(1 - (R1 n * √u) ^ 2 / r ^ 2))) atTop (𝓝 (Lfun τ)) := by
  have hτ0 : 0 ≤ τ := by
    rw [← hτ 0]
    exact intervalIntegral.integral_nonneg (h2 0).le fun r _ => hχ 0 r
  rw [← integral_thin_eq_Lfun hτ0]
  have hb : ∀ n, ∀ u ∈ Ico (0 : ℝ) 1, R1 n * √u ∈ Ico 0 (R1 n) := fun n u hu => by
    have h3 : √u < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith [hu.2]
    exact ⟨mul_nonneg (h1 n).le (Real.sqrt_nonneg _), by nlinarith [h1 n]⟩
  have hnn : ∀ n u, 0 ≤ ∫ r in (R1 n)..(R2 n), χ n r / √(1 - (R1 n * √u) ^ 2 / r ^ 2) :=
    fun n u => intervalIntegral.integral_nonneg (h2 n).le fun r _ =>
      div_nonneg (hχ n r) (Real.sqrt_nonneg _)
  have hmono : ∀ n, AntitoneOn (fun u => 2 / (2 + ∫ r in (R1 n)..(R2 n),
      χ n r / √(1 - (R1 n * √u) ^ 2 / r ^ 2))) (Ioo 0 1) := fun n u hu v hv huv => by
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    refine div_le_div_of_nonneg_left (by norm_num) (by linarith [hnn n u]) ?_
    refine add_le_add_right (intervalIntegral.integral_mono_on (h2 n).le
      (intervalIntegrable_slant (h1 n) (h2 n) (hint n) (hb n u hu'))
      (intervalIntegrable_slant (h1 n) (h2 n) (hint n) (hb n v hv')) fun r hr => ?_) 2
    have hr0 : 0 < r := (h1 n).trans_le hr.1
    have hbv := hb n v hv'
    refine div_le_div_of_nonneg_left (hχ n r) (Real.sqrt_pos.2 ?_) (Real.sqrt_le_sqrt ?_)
    · rw [sub_pos, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ (hbv.2.trans_le hr.1) hbv.1 two_ne_zero
    · refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (by positivity)) 1
      exact pow_le_pow_left₀ (hb n u hu').1
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (h1 n).le) 2
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo (hmono n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun u => ?_) ?_
  · rw [Real.norm_of_nonneg (div_nonneg zero_le_two (by linarith [hnn n u])),
      div_le_one (by linarith [hnn n u])]
    linarith [hnn n u]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have h6 : 0 < 1 - u := by linarith [hu.2]
    refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_)
      (by have := Real.sqrt_nonneg (1 - u); positivity)
    have hlow : Tendsto (fun n => τ * (1 / √(1 - u * (R1 n / R2 n) ^ 2))) atTop
        (𝓝 (τ * (1 / √(1 - u * 1 ^ 2)))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.div
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hthin.pow 2))).sqrt) ?_)
      rw [one_pow, mul_one]
      exact (Real.sqrt_pos.2 h6).ne'
    have hlim : τ * (1 / √(1 - u * 1 ^ 2)) = τ / √(1 - u) := by
      rw [one_pow, mul_one, mul_one_div]
    rw [hlim] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
      fun n => ?_
    · simp only
      rw [← hτ n, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on (h2 n).le ((hint n).mul_const _)
        (intervalIntegrable_slant (h1 n) (h2 n) (hint n) (hb n u hu')) fun r hr => ?_
      rw [div_eq_mul_one_div (χ n r)]
      exact mul_le_mul_of_nonneg_left (slant_factor_bounds (h1 n) hr hu').1 (hχ n r)
    · simp only
      rw [← hτ n, div_eq_mul_one_div, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on (h2 n).le
        (intervalIntegrable_slant (h1 n) (h2 n) (hint n) (hb n u hu')) ((hint n).mul_const _)
        fun r hr => ?_
      rw [div_eq_mul_one_div (χ n r)]
      exact mul_le_mul_of_nonneg_left (slant_factor_bounds (h1 n) hr hu').2 (hχ n r)

/-- The slant depth of an `r⁻²` wind in closed form. -/
theorem integral_wind {R1 R2 b : ℝ} (h1 : 0 < R1) (h2 : R1 < R2) (hb : b ∈ Ioo 0 R1) (c : ℝ) :
    ∫ r in R1..R2, c / r ^ 2 / √(1 - b ^ 2 / r ^ 2) =
      c * ((Real.arcsin (b / R1) - Real.arcsin (b / R2)) / b) := by
  have hb' : b ∈ Ico 0 R1 := ⟨hb.1.le, hb.2⟩
  have hderiv : ∀ r ∈ uIcc R1 R2, HasDerivAt (fun r => -(c / b) * Real.arcsin (b / r))
      (c / r ^ 2 / √(1 - b ^ 2 / r ^ 2)) r := fun r hr => by
    rw [uIcc_of_le h2.le] at hr
    have hr0 : 0 < r := h1.trans_le hr.1
    have h3 : b / r < 1 := (div_lt_one hr0).2 (hb.2.trans_le hr.1)
    have h4 : 0 < b / r := div_pos hb.1 hr0
    have h5 : HasDerivAt (fun r => b / r) (-(b / r ^ 2)) r := by
      refine ((hasDerivAt_inv hr0.ne').const_mul b).congr_deriv ?_
      ring
    have h6 := ((Real.hasDerivAt_arcsin (by linarith) h3.ne).comp r h5).const_mul (-(c / b))
    refine h6.congr_deriv ?_
    have h7 : 0 < √(1 - b ^ 2 / r ^ 2) := by
      rw [← div_pow]
      exact Real.sqrt_pos.2 (by nlinarith)
    have hb0 := hb.1.ne'
    rw [div_pow]
    field_simp
  have hcont : IntervalIntegrable (fun r => c / r ^ 2) volume R1 R2 := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun r hr => ?_)
    rw [uIcc_of_le h2.le] at hr
    have := h1.trans_le hr.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_slant h1 h2 hcont hb')]
  ring

/-- The removable limit of the slant depth at `b = 0`. -/
theorem tendsto_integral_wind {R1 R2 : ℝ} (h1 : 0 < R1) (h2 : R1 < R2) (τ : ℝ) :
    Tendsto (fun b => ∫ r in R1..R2, τ * (R1 * R2 / (R2 - R1)) / r ^ 2 / √(1 - b ^ 2 / r ^ 2))
      (𝓝[>] 0) (𝓝 τ) := by
  have hR2 : 0 < R2 := h1.trans h2
  set c := τ * (R1 * R2 / (R2 - R1)) with hc
  have harc : ∀ R : ℝ, 0 < R → Tendsto (fun b => Real.arcsin (b / R) / b) (𝓝[>] 0)
      (𝓝 (1 / R)) := fun R hR => by
    have h3 : HasDerivAt (fun b => Real.arcsin (b / R)) (1 / R) 0 := by
      have h4 : HasDerivAt (fun b : ℝ => b / R) (1 / R) 0 := (hasDerivAt_id 0).div_const R
      have h5 := (Real.hasDerivAt_arcsin (x := 0 / R) (by simp) (by simp)).comp 0 h4
      exact h5.congr_deriv (by simp)
    have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun b hb => ne_of_gt hb
    have h6 := h3.tendsto_slope.mono_left (nhdsWithin_mono 0 hsub)
    refine h6.congr fun b => ?_
    simp [slope_def_field]
  have h3 : Tendsto (fun b => c * ((Real.arcsin (b / R1) - Real.arcsin (b / R2)) / b)) (𝓝[>] 0)
      (𝓝 (c * (1 / R1 - 1 / R2))) := by
    refine tendsto_const_nhds.mul (((harc R1 h1).sub (harc R2 hR2)).congr fun b => ?_)
    ring
  have h4 : c * (1 / R1 - 1 / R2) = τ := by
    have : R2 - R1 ≠ 0 := by linarith
    rw [hc]
    field_simp
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h1] with b hb
  exact (integral_wind h1 h2 hb c).symm

end RadiativeBounds
