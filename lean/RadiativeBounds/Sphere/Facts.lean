-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Sphere.LegendreAux

/-!
# Integrals over the unit sphere

The hat-box theorem, the Funk-Hecke formula for Legendre polynomials, polar coordinates and
integration by parts on the sphere, for the normalized measure `dΩ/(4π)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace RadiativeBounds

lemma toSphere_univ_E3 :
    (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show ((3 : ℕ) : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

instance : IsProbabilityMeasure sphereProb := by
  constructor
  rw [sphereProb, smul_apply, toSphere_univ_E3, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top

/-- The unnormalized area measure in terms of the normalized one. -/
lemma toSphere_eq_smul_sphereProb :
    (volume : Measure E3).toSphere = ENNReal.ofReal (4 * Real.pi) • sphereProb := by
  rw [sphereProb, smul_smul, ENNReal.mul_inv_cancel (by simpa using Real.pi_pos)
    ENNReal.ofReal_ne_top, one_smul]

/-- A continuous function on the sphere is integrable. -/
lemma integrable_sphereProb_of_continuous {f : S2 → ℝ} (hf : Continuous f) :
    Integrable f sphereProb :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma measurable_smul_sphere : Measurable (fun p : S2 × ℝ => p.2 • (p.1 : E3)) :=
  (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable

/-- Polar coordinates in the whole space, for non-negative functions. -/
lemma lintegral_polar {f : E3 → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
          ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp
  rw [hdim] at hmp
  have hmeas : Measurable (fun p : S2 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : E3))) :=
    hf.comp (measurable_smul_sphere.comp
      (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd)))
  have hinner : Measurable (fun r : ℝ => ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb) :=
    Measurable.lintegral_prod_left' (f := fun p : S2 × ℝ => f (p.2 • (p.1 : E3)))
      (hf.comp measurable_smul_sphere)
  calc ∫⁻ x, f x = ∫⁻ x in ({0}ᶜ : Set E3), f x := by rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set E3), f x ∂(volume.comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl f).symm
    _ = ∫⁻ p : S2 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E3))
          ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hmp.lintegral_comp hmeas]
        refine lintegral_congr fun x => ?_
        congr 1
        have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
        simp [smul_smul, hx]
    _ = ∫⁻ r : Ioi (0 : ℝ), ∫⁻ n : S2, f ((r : ℝ) • (n : E3)) ∂(volume : Measure E3).toSphere
          ∂(Measure.volumeIoiPow 2) := lintegral_prod_symm' _ hmeas
    _ = ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal ((r : ℝ) ^ 2) *
          ∫⁻ n : S2, f ((r : ℝ) • (n : E3)) ∂sphereProb) ∂(volume.comap Subtype.val) := by
        have hm : Measurable fun r : Ioi (0 : ℝ) =>
            ∫⁻ n : S2, f ((r : ℝ) • (n : E3)) ∂(volume : Measure E3).toSphere := by
          rw [toSphere_eq_smul_sphereProb]
          simp only [lintegral_smul_measure]
          exact (hinner.comp measurable_subtypeVal).const_smul (ENNReal.ofReal (4 * Real.pi))
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
        refine lintegral_congr fun r => ?_
        rw [Pi.mul_apply, toSphere_eq_smul_sphereProb, lintegral_smul_measure, smul_eq_mul]
        ring
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (r ^ 2) *
          ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb) :=
        lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (4 * Real.pi) *
          (ENNReal.ofReal (r ^ 2) * ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb))
    _ = _ := lintegral_const_mul _ (by fun_prop)

lemma measurableSet_shell (r₁ r₂ : ℝ) : MeasurableSet {x : E3 | r₁ < ‖x‖ ∧ ‖x‖ < r₂} :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

/-- Polar coordinates in a shell, for non-negative functions. -/
theorem lintegral_shell_polar {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) {f : E3 → ENNReal} (hf : Measurable f) :
    ∫⁻ x in {x : E3 | r₁ < ‖x‖ ∧ ‖x‖ < r₂}, f x =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal (r ^ 2) * ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb := by
  rw [← lintegral_indicator (measurableSet_shell r₁ r₂),
    lintegral_polar (hf.indicator (measurableSet_shell r₁ r₂))]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioo r₁ r₂
  · have hr0 : 0 < r := h1.trans_lt hr.1
    rw [indicator_of_mem hr, indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0)]
    congr 1
    refine lintegral_congr fun n => ?_
    refine indicator_of_mem ?_ _
    simpa [norm_smul, abs_of_pos hr0] using hr
  · rw [indicator_of_notMem hr]
    by_cases hr0 : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0)]
      have : ∀ n : S2, ({x : E3 | r₁ < ‖x‖ ∧ ‖x‖ < r₂}.indicator f (r • (n : E3))) = 0 := by
        intro n
        refine indicator_of_notMem ?_ _
        simpa [norm_smul, abs_of_pos hr0] using hr
      simp [this]
    · exact indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr0) _

/-- Polar coordinates in a shell as an identity of measures. -/
lemma volume_restrict_shell_eq_map {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) :
    (volume : Measure E3).restrict {x : E3 | r₁ < ‖x‖ ∧ ‖x‖ < r₂} =
      (sphereProb.prod ((volume.restrict (Ioo r₁ r₂)).withDensity
        fun r => ENNReal.ofReal (4 * Real.pi * r ^ 2))).map
          (fun p : S2 × ℝ => p.2 • (p.1 : E3)) := by
  have hd : Measurable fun r : ℝ => ENNReal.ofReal (4 * Real.pi * r ^ 2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hcomp : Measurable fun p : S2 × ℝ => f (p.2 • (p.1 : E3)) :=
    hf.comp measurable_smul_sphere
  have hinner : Measurable (fun r : ℝ => ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb) :=
    Measurable.lintegral_prod_left' hcomp
  rw [lintegral_shell_polar h1 hf, lintegral_map hf measurable_smul_sphere,
    lintegral_prod_symm' _ hcomp, lintegral_withDensity_eq_lintegral_mul _ hd hinner,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun r => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (p := 4 * Real.pi) (by positivity), mul_assoc]

/-- Polar coordinates in a shell, for integrable functions. -/
theorem integral_shell_polar {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) {f : E3 → ℝ}
    (hf : IntegrableOn f {x : E3 | r₁ < ‖x‖ ∧ ‖x‖ < r₂}) :
    ∫ x in {x : E3 | r₁ < ‖x‖ ∧ ‖x‖ < r₂}, f x =
      4 * Real.pi * ∫ r in Ioo r₁ r₂, r ^ 2 * ∫ n : S2, f (r • (n : E3)) ∂sphereProb := by
  have hd : Measurable fun r : ℝ => ENNReal.ofReal (4 * Real.pi * r ^ 2) := by fun_prop
  rw [IntegrableOn, volume_restrict_shell_eq_map h1] at hf
  have hf' := (integrable_map_measure hf.aestronglyMeasurable
    measurable_smul_sphere.aemeasurable).mp hf
  rw [volume_restrict_shell_eq_map h1, integral_map measurable_smul_sphere.aemeasurable
    hf.aestronglyMeasurable]
  refine (integral_prod_symm _ hf').trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul hd (by simp), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]
  rfl

/-- A smooth bump function of the radius, supported in `[3/4, 5/4]`. -/
def radialBump : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma radialBump_eq_zero {r : ℝ} (hr : r ∉ Ioo (3 / 4 : ℝ) (5 / 4)) : radialBump r = 0 := by
  refine radialBump.zero_of_le_dist ?_
  change (1 / 4 : ℝ) ≤ dist r 1
  rw [Real.dist_eq]
  by_contra hh
  rw [not_le, abs_lt] at hh
  exact hr ⟨by linarith [hh.1], by linarith [hh.2]⟩

lemma radialBump_contDiff : ContDiff ℝ 1 (fun r : ℝ => radialBump r) := radialBump.contDiff

/-- `∫ r² ρ'(r) dr = -2 ∫ r ρ(r) dr`. -/
lemma radialBump_moments :
    (∫ r in Ioo (1 / 2 : ℝ) (3 / 2), r ^ 2 * deriv (fun r : ℝ => radialBump r) r) +
      2 * ∫ r in Ioo (1 / 2 : ℝ) (3 / 2), r * radialBump r = 0 := by
  have hc := radialBump_contDiff.continuous
  have hc' : Continuous (deriv fun r : ℝ => radialBump r) :=
    radialBump_contDiff.continuous_deriv le_rfl
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r ^ 2 * radialBump r)
      (r ^ 2 * deriv (fun r : ℝ => radialBump r) r + 2 * (r * radialBump r)) r := by
    intro r
    have h1 := (radialBump_contDiff.differentiable one_ne_zero r).hasDerivAt
    convert ((hasDerivAt_pow 2 r).mul h1) using 1
    push_cast; ring
  have hint : ∫ r in (1 / 2 : ℝ)..(3 / 2),
      (r ^ 2 * deriv (fun r : ℝ => radialBump r) r + 2 * (r * radialBump r)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      radialBump_eq_zero (r := 3 / 2) (by norm_num), radialBump_eq_zero (r := 1 / 2) (by norm_num)]
    simp
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ioc_eq_integral_Ioo.symm] at hint
  rw [← integral_const_mul, ← integral_add]
  · exact hint
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

lemma radialBump_integral_pos : 0 < ∫ r in Ioo (1 / 2 : ℝ) (3 / 2), r * radialBump r := by
  have hc := radialBump_contDiff.continuous
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_pos (by norm_num) (by fun_prop)
    (fun r hr => mul_nonneg (by linarith [hr.1]) radialBump.nonneg)
    ⟨1, by norm_num, mul_pos one_pos (radialBump.pos_of_mem_ball ?_)⟩
  exact Metric.mem_ball_self radialBump.rOut_pos

/-- The cut-off extension `ρ(|x|) f(x/|x|)` of a function on the sphere. -/
def radialExt (f : E3 → ℝ) (x : E3) : ℝ := radialBump ‖x‖ * f (‖x‖⁻¹ • x)

lemma radialExt_eq_zero (f : E3 → ℝ) {x : E3}
    (hx : ¬ ((3 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < 5 / 4)) : radialExt f x = 0 := by
  rw [radialExt, radialBump_eq_zero (r := ‖x‖) hx, zero_mul]

lemma radialExt_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (radialExt f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have : radialExt f =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      refine radialExt_eq_zero f fun h => ?_
      rw [mem_ball_zero_iff] at hy
      linarith [h.1]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hn : ContDiffAt ℝ 1 (fun y : E3 => ‖y‖) x := contDiffAt_norm ℝ hx
    have hn0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    exact (radialBump_contDiff.contDiffAt.comp x hn).mul
      (hf.contDiffAt.comp x ((hn.inv hn0).smul contDiffAt_id))

lemma tsupport_radialExt_subset (f : E3 → ℝ) :
    tsupport (radialExt f) ⊆ {x : E3 | (3 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4} := by
  refine closure_minimal (fun x hx => ?_)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  by_contra hh
  exact hx (radialExt_eq_zero f fun h => hh ⟨h.1.le, h.2.le⟩)

lemma radialExt_hasCompactSupport (f : E3 → ℝ) : HasCompactSupport (radialExt f) := by
  refine (isCompact_closedBall (0 : E3) (5 / 4)).of_isClosed_subset (isClosed_tsupport _)
    fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact (tsupport_radialExt_subset f hx).2

/-- The directional derivative of the cut-off extension at `r Ω`. -/
lemma fderiv_radialExt {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (a : E3) (n : S2) {r : ℝ}
    (hr : 0 < r) :
    fderiv ℝ (radialExt f) (r • (n : E3)) a =
      deriv (fun r : ℝ => radialBump r) r * (⟪a, (n : E3)⟫ * f (n : E3)) +
        radialBump r * r⁻¹ * fderiv ℝ f (n : E3) (a - ⟪a, (n : E3)⟫ • (n : E3)) := by
  have hn : ‖(n : E3)‖ = 1 := by simp
  have hn0 : (n : E3) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hnorm : ‖r • (n : E3)‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]
  have h0 : HasDerivAt (fun t : ℝ => r • (n : E3) + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (r • (n : E3))
  -- derivative of the norm
  have h1 : HasDerivAt (fun t : ℝ => ‖r • (n : E3) + t • a‖) ⟪a, (n : E3)⟫ 0 := by
    have hs := h0.norm_sq
    have hq := hs.sqrt (by simp [hr.ne', hn0])
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), hnorm] at hq
    convert hq using 1
    rw [real_inner_smul_left, real_inner_comm, Real.sqrt_sq hr.le]
    field_simp
  -- derivative of the direction
  have h2 : HasDerivAt (fun t : ℝ => ‖r • (n : E3) + t • a‖⁻¹ • (r • (n : E3) + t • a))
      (r⁻¹ • (a - ⟪a, (n : E3)⟫ • (n : E3))) 0 := by
    have hi := h1.fun_inv (by simp [hr.ne', hn0])
    have hm := hi.fun_smul h0
    simp only [zero_smul, add_zero, hnorm] at hm
    convert hm using 1
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  have hdir : ‖r • (n : E3) + (0 : ℝ) • a‖⁻¹ • (r • (n : E3) + (0 : ℝ) • a) = (n : E3) := by
    rw [zero_smul, add_zero, hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h3 : HasDerivAt (fun t : ℝ => f (‖r • (n : E3) + t • a‖⁻¹ • (r • (n : E3) + t • a)))
      (fderiv ℝ f (n : E3) (r⁻¹ • (a - ⟪a, (n : E3)⟫ • (n : E3)))) 0 := by
    have hF : HasFDerivAt f (fderiv ℝ f (n : E3))
        (‖r • (n : E3) + (0 : ℝ) • a‖⁻¹ • (r • (n : E3) + (0 : ℝ) • a)) := by
      rw [hdir]
      exact (hf.differentiable one_ne_zero _).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℝ) h2
  have h4 : HasDerivAt (fun t : ℝ => radialBump ‖r • (n : E3) + t • a‖)
      (deriv (fun r : ℝ => radialBump r) r * ⟪a, (n : E3)⟫) 0 := by
    have hR : HasDerivAt (fun r : ℝ => radialBump r) (deriv (fun r : ℝ => radialBump r) r)
        ‖r • (n : E3) + (0 : ℝ) • a‖ := by
      rw [zero_smul, add_zero, hnorm]
      exact (radialBump_contDiff.differentiable one_ne_zero r).hasDerivAt
    exact HasDerivAt.comp (h₂ := fun r : ℝ => radialBump r) (0 : ℝ) hR h1
  have h5 := h4.mul h3
  have h6 : HasDerivAt (fun t : ℝ => radialExt f (r • (n : E3) + t • a))
      (fderiv ℝ (radialExt f) (r • (n : E3)) a) 0 :=
    ((radialExt_contDiff hf).differentiable one_ne_zero _).hasFDerivAt.hasLineDerivAt a
  have h7 := h6.unique h5
  rw [h7]
  simp only [zero_smul, add_zero, hnorm, map_smul, smul_eq_mul]
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  ring

/-- Integration by parts on the sphere against the gradient of `Ω ↦ a·Ω`. -/
theorem integral_fderiv_tangent_sphereProb {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (a : E3) :
    ∫ Ω : S2, fderiv ℝ f (Ω : E3) (a - ⟪a, (Ω : E3)⟫ • (Ω : E3)) ∂sphereProb =
      2 * ∫ Ω : S2, ⟪a, (Ω : E3)⟫ * f (Ω : E3) ∂sphereProb := by
  have hh := radialExt_contDiff hf
  have hcs := radialExt_hasCompactSupport f
  have hcD : Continuous fun x => fderiv ℝ (radialExt f) x a :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hiD : Integrable fun x => fderiv ℝ (radialExt f) x a :=
    hcD.integrable_of_hasCompactSupport (hcs.fderiv_apply ℝ a)
  have hih : Integrable (radialExt f) := hh.continuous.integrable_of_hasCompactSupport hcs
  -- the integral of a directional derivative vanishes
  have hzero : ∫ x, fderiv ℝ (radialExt f) x a = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
      (f := fun _ : E3 => (1 : ℝ)) (g := radialExt f) (v := a) (by simp) (by simpa using hiD)
      (by simpa using hih) (fun x _ => differentiableAt_const _)
      (fun x _ => hh.differentiable one_ne_zero x)
    simpa using this
  -- it lives in a shell
  have hshell : ∫ x in {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 3 / 2},
      fderiv ℝ (radialExt f) x a = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hzero]
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ fun h => hx ?_, zero_apply]
    have := tsupport_radialExt_subset f h
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [integral_shell_polar (by norm_num) hiD.integrableOn] at hshell
  set A := ∫ Ω : S2, ⟪a, (Ω : E3)⟫ * f (Ω : E3) ∂sphereProb with hA
  set B := ∫ Ω : S2, fderiv ℝ f (Ω : E3) (a - ⟪a, (Ω : E3)⟫ • (Ω : E3)) ∂sphereProb with hB
  have hfc := hf.continuous
  have hf'c : Continuous fun Ω : S2 =>
      fderiv ℝ f (Ω : E3) (a - ⟪a, (Ω : E3)⟫ • (Ω : E3)) :=
    ((hf.continuous_fderiv one_ne_zero).comp continuous_subtypeVal).clm_apply (by fun_prop)
  have hinner : ∀ r ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      r ^ 2 * ∫ n : S2, fderiv ℝ (radialExt f) (r • (n : E3)) a ∂sphereProb =
        A * (r ^ 2 * deriv (fun r : ℝ => radialBump r) r) + B * (r * radialBump r) := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    simp only [fderiv_radialExt hf a _ hr0]
    rw [integral_add, integral_const_mul, integral_const_mul, ← hA, ← hB]
    · field_simp
    · exact integrable_sphereProb_of_continuous (by fun_prop)
    · exact (integrable_sphereProb_of_continuous hf'c).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioo hinner] at hshell
  have hc := radialBump_contDiff.continuous
  have hc' : Continuous (deriv fun r : ℝ => radialBump r) :=
    radialBump_contDiff.continuous_deriv le_rfl
  rw [integral_add, integral_const_mul, integral_const_mul] at hshell
  · have h1 := radialBump_moments
    have h2 := radialBump_integral_pos
    set P := ∫ r in Ioo (1 / 2 : ℝ) (3 / 2), r ^ 2 * deriv (fun r : ℝ => radialBump r) r
    set Q := ∫ r in Ioo (1 / 2 : ℝ) (3 / 2), r * radialBump r
    have h3 := (mul_eq_zero.mp hshell).resolve_left (by positivity)
    have h4 : (B - 2 * A) * Q = 0 := by linear_combination h3 - A * h1
    have h5 := (mul_eq_zero.mp h4).resolve_right h2.ne'
    linarith
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

/-! ### Moments and the hat-box theorem -/

lemma inner_sphere_mem_Icc (a n : S2) : ⟪(a : E3), (n : E3)⟫ ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (a : E3) (n : E3)
  have ha : ‖(a : E3)‖ = 1 := by simp
  have hn : ‖(n : E3)‖ = 1 := by simp
  rw [ha, hn, one_mul] at h
  exact abs_le.mp h

lemma continuous_inner_sphere (a : E3) : Continuous fun Ω : S2 => ⟪a, (Ω : E3)⟫ := by fun_prop

/-- `∫ P(n·Ω) Q(a·Ω) dΩ/(4π)` as a bilinear form in the polynomials `P` and `Q`. -/
def zonalPair (n a : S2) : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun P Q => ∫ Ω : S2, P.eval ⟪(n : E3), (Ω : E3)⟫ * Q.eval ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb)
    (fun P P' Q => by
      simp only [Polynomial.eval_add, add_mul]
      exact integral_add (integrable_sphereProb_of_continuous (by fun_prop))
        (integrable_sphereProb_of_continuous (by fun_prop)))
    (fun c P Q => by
      simp only [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun P Q Q' => by
      simp only [Polynomial.eval_add, mul_add]
      exact integral_add (integrable_sphereProb_of_continuous (by fun_prop))
        (integrable_sphereProb_of_continuous (by fun_prop)))
    (fun c P Q => by
      simp only [Polynomial.eval_smul, smul_eq_mul, mul_left_comm _ c]
      exact integral_const_mul _ _)

lemma zonalPair_apply (n a : S2) (P Q : Polynomial ℝ) :
    zonalPair n a P Q =
      ∫ Ω : S2, P.eval ⟪(n : E3), (Ω : E3)⟫ * Q.eval ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb := rfl

lemma zonalPair_C_mul_left (n a : S2) (c : ℝ) (P Q : Polynomial ℝ) :
    zonalPair n a (Polynomial.C c * P) Q = c * zonalPair n a P Q := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]

lemma zonalPair_C_mul_right (n a : S2) (c : ℝ) (P Q : Polynomial ℝ) :
    zonalPair n a P (Polynomial.C c * Q) = c * zonalPair n a P Q := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Integration by parts for a product of two zonal polynomials, along the axis `a`. -/
lemma zonalPair_by_parts (n a : S2) (P Q : Polynomial ℝ) :
    ⟪(n : E3), (a : E3)⟫ * zonalPair n a (Polynomial.derivative P) Q -
        zonalPair n a (Polynomial.X * Polynomial.derivative P) (Polynomial.X * Q) +
      zonalPair n a P ((1 - Polynomial.X ^ 2) * Polynomial.derivative Q) -
      2 * zonalPair n a P (Polynomial.X * Q) = 0 := by
  have hd : ∀ (m : S2) (R : Polynomial ℝ) (x : E3),
      HasFDerivAt (fun x : E3 => R.eval ⟪(m : E3), x⟫)
        ((Polynomial.derivative R).eval ⟪(m : E3), x⟫ • innerSL ℝ (m : E3)) x := fun m R x =>
    (R.hasDerivAt _).comp_hasFDerivAt x ((innerSL ℝ (m : E3)).hasFDerivAt)
  have hc : ∀ (m : S2) (R : Polynomial ℝ), ContDiff ℝ 1 (fun x : E3 => R.eval ⟪(m : E3), x⟫) := by
    intro m R
    have hR : ContDiff ℝ 1 fun t : ℝ => R.eval t := by
      simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) R 1
    exact hR.comp (innerSL ℝ (m : E3)).contDiff
  have haa : ⟪(a : E3), (a : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖(a : E3)‖ = 1 by simp]; norm_num
  have h := integral_fderiv_tangent_sphereProb ((hc n P).mul (hc a Q)) (a : E3)
  have e : ∀ Ω : S2, fderiv ℝ (fun x : E3 => P.eval ⟪(n : E3), x⟫ *
        Q.eval ⟪(a : E3), x⟫) (Ω : E3)
        ((a : E3) - ⟪(a : E3), (Ω : E3)⟫ • (Ω : E3)) =
      ⟪(n : E3), (a : E3)⟫ * ((Polynomial.derivative P).eval ⟪(n : E3), (Ω : E3)⟫ *
          Q.eval ⟪(a : E3), (Ω : E3)⟫) -
        (Polynomial.X * Polynomial.derivative P).eval ⟪(n : E3), (Ω : E3)⟫ *
          (Polynomial.X * Q).eval ⟪(a : E3), (Ω : E3)⟫ +
        P.eval ⟪(n : E3), (Ω : E3)⟫ *
          ((1 - Polynomial.X ^ 2) * Polynomial.derivative Q).eval ⟪(a : E3), (Ω : E3)⟫ := by
    intro Ω
    rw [((hd n P Ω).fun_mul (hd a Q Ω)).fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      inner_sub_right, inner_smul_right, haa, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
    ring
  have e2 : ∀ Ω : S2, ⟪(a : E3), (Ω : E3)⟫ * (P.eval ⟪(n : E3), (Ω : E3)⟫ *
        Q.eval ⟪(a : E3), (Ω : E3)⟫) =
      P.eval ⟪(n : E3), (Ω : E3)⟫ * (Polynomial.X * Q).eval ⟪(a : E3), (Ω : E3)⟫ := by
    intro Ω
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  simp only [e, e2] at h
  rw [integral_add, integral_sub, integral_const_mul] at h
  · simp only [← zonalPair_apply] at h
    linarith
  all_goals exact integrable_sphereProb_of_continuous (by fun_prop)

/-- The hat-box theorem for polynomials. -/
lemma integral_eval_inner_sphereProb (a : S2) (p : Polynomial ℝ) :
    ∫ Ω : S2, p.eval ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb = polyMean p := by
  have h : zonalPair a a 1 = polyMean := by
    refine eq_polyMean ?_ fun q => ?_
    · simp [zonalPair_apply]
    · have h := zonalPair_by_parts a a 1 q
      simp only [Polynomial.derivative_one, mul_zero, map_zero, LinearMap.zero_apply] at h
      rw [map_sub, zonalPair_C_mul_right]
      linarith
  rw [← h, zonalPair_apply]
  simp

/-- The hat-box theorem for continuous functions. -/
lemma integral_continuous_inner_sphereProb (a : S2) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ Ω : S2, f ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb = (1 / 2) * ∫ t in (-1 : ℝ)..1, f t := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn (ε / 2)
    (half_pos hε)
  have h1 : |(∫ Ω : S2, f ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb) - polyMean p| ≤ ε / 2 := by
    rw [← integral_eval_inner_sphereProb a p, ← integral_sub
      (integrable_sphereProb_of_continuous (by fun_prop))
      (integrable_sphereProb_of_continuous (by fun_prop))]
    have := norm_integral_le_of_norm_le_const (μ := sphereProb) (C := ε / 2)
      (f := fun Ω : S2 => f ⟪(a : E3), (Ω : E3)⟫ - p.eval ⟪(a : E3), (Ω : E3)⟫)
      (.of_forall fun Ω => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp _ (inner_sphere_mem_Icc a Ω)).le)
    simpa using this
  have h2 : |(1 / 2) * (∫ t in (-1 : ℝ)..1, f t) - polyMean p| ≤ ε / 2 := by
    rw [polyMean_apply, ← mul_sub, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (p.continuous.intervalIntegrable _ _), abs_mul]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := ε / 2) (f := fun t => f t - p.eval t) (fun t ht => by
        rw [uIoc_of_le (by norm_num)] at ht
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hp t ⟨ht.1.le, ht.2⟩).le)
    rw [Real.norm_eq_abs] at this
    norm_num at this ⊢
    linarith
  rw [Real.dist_eq]
  calc _ = |((∫ Ω : S2, f ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb) - polyMean p) -
          ((1 / 2) * (∫ t in (-1 : ℝ)..1, f t) - polyMean p)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ ε := by linarith

/-- The hat-box theorem: `Ω ↦ a·Ω` is uniformly distributed on `[-1, 1]`. -/
theorem map_inner_sphereProb (a : S2) :
    sphereProb.map (fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫) =
      ENNReal.ofReal (1 / 2) • volume.restrict (Ioc (-1 : ℝ) 1) := by
  have hm : Measurable fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫ := (continuous_inner_sphere a).measurable
  have : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • volume.restrict (Ioc (-1 : ℝ) 1)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_continuous_inner_sphereProb a f.continuous, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, intervalIntegral.integral_of_le (by norm_num)]

/-- `∫ f(a·Ω) dΩ/(4π) = ½ ∫_{-1}^{1} f(t) dt`. -/
theorem integral_inner_sphereProb (a : S2) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc (-1 : ℝ) 1))) :
    ∫ Ω : S2, f ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb = (1 / 2) * ∫ t in (-1 : ℝ)..1, f t := by
  have hm : Measurable fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫ := (continuous_inner_sphere a).measurable
  have hf' : AEStronglyMeasurable f (sphereProb.map fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫) := by
    rw [map_inner_sphereProb]
    exact hf.smul_measure _
  rw [← integral_map hm.aemeasurable hf', map_inner_sphereProb, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, intervalIntegral.integral_of_le (by norm_num)]

/-- `Ω ↦ f(a·Ω)` is integrable if `f` is integrable on `[-1, 1]`. -/
lemma integrable_inner_sphereProb (a : S2) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    Integrable (fun Ω : S2 => f ⟪(a : E3), (Ω : E3)⟫) sphereProb := by
  have hm : Measurable fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫ := (continuous_inner_sphere a).measurable
  have h : Integrable f (sphereProb.map fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫) := by
    rw [map_inner_sphereProb]
    exact hf.1.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).mp h

open scoped Pointwise in
/-- The measure on directions is invariant under `Ω ↦ -Ω`. -/
theorem measurePreserving_neg_sphereProb :
    MeasurePreserving (fun Ω : S2 => -Ω) sphereProb sphereProb := by
  have hm : Measurable (fun Ω : S2 => -Ω) := continuous_neg.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, sphereProb, smul_apply, smul_apply,
    Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    ← Measure.measure_neg (volume : Measure E3) (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 3
  ext x
  rw [Set.mem_neg]
  constructor
  · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨-n, hn, rfl⟩, by simp⟩
  · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, hx⟩
    refine ⟨r, hr, _, ⟨-n, by simpa using hn, rfl⟩, ?_⟩
    have hx' : r • (n : E3) = -x := hx
    simp [hx']

/-- Every non-zero vector is its norm times a direction. -/
lemma exists_direction {v : E3} (hv : v ≠ 0) : ∃ a : S2, v = ‖v‖ • (a : E3) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  exact ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, hn]⟩, by simp [smul_smul, hn]⟩

/-- `∫ (v·Ω)² dΩ/(4π) = |v|²/3`. -/
theorem integral_inner_sq_sphereProb (v : E3) :
    ∫ Ω : S2, ⟪v, (Ω : E3)⟫ ^ 2 ∂sphereProb = ‖v‖ ^ 2 / 3 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · obtain ⟨a, ha⟩ := exists_direction hv
    have h := integral_continuous_inner_sphereProb a (continuous_pow 2)
    rw [integral_pow] at h
    have e : ∀ Ω : S2, ⟪v, (Ω : E3)⟫ ^ 2 = ‖v‖ ^ 2 * ⟪(a : E3), (Ω : E3)⟫ ^ 2 := by
      intro Ω
      conv_lhs => rw [ha, real_inner_smul_left]
      ring
    simp only [e]
    rw [integral_const_mul, h]
    norm_num
    ring

/-- `∫_{a·Ω>0} a·Ω dΩ/(4π) = 1/4`. -/
theorem integral_max_inner_sphereProb (a : S2) :
    ∫ Ω : S2, max ⟪(a : E3), (Ω : E3)⟫ 0 ∂sphereProb = 1 / 4 := by
  have hc : Continuous fun t : ℝ => max t 0 := by fun_prop
  rw [integral_continuous_inner_sphereProb a hc,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := -1) (b := 0) (fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact max_eq_right ht.2),
    intervalIntegral.integral_congr (g := fun t => t) (a := 0) (b := 1) (fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact max_eq_left ht.1)]
  simp
  norm_num

/-! ### Legendre polynomials and the Funk-Hecke formula -/

/-- `P_ℓ(1) = 1`. -/
theorem legendreP_eval_one (l : ℕ) : (legendreP l).eval 1 = 1 := by
  induction l using Nat.twoStepInduction with
  | zero => simp [legendreP_zero]
  | one => simp [legendreP_one]
  | more l ih0 ih1 =>
    have hl : (l : ℝ) + 2 ≠ 0 := by positivity
    have h := congrArg (Polynomial.eval 1) (legendreP_bonnet l)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      ih0, ih1] at h
    apply mul_left_cancel₀ hl
    linarith

/-- `P_ℓ(-t) = (-1)^ℓ P_ℓ(t)`. -/
theorem legendreP_eval_neg (l : ℕ) (t : ℝ) :
    (legendreP l).eval (-t) = (-1) ^ l * (legendreP l).eval t := by
  induction l using Nat.twoStepInduction with
  | zero => simp [legendreP_zero]
  | one => simp [legendreP_one]
  | more l ih0 ih1 =>
    have hl : (l : ℝ) + 2 ≠ 0 := by positivity
    have h := congrArg (Polynomial.eval (-t)) (legendreP_bonnet l)
    have h' := congrArg (Polynomial.eval t) (legendreP_bonnet l)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      ih0, ih1] at h h'
    apply mul_left_cancel₀ hl
    rw [h]
    linear_combination (-(-1) ^ l) * h'

/-- Orthogonality: `½ ∫_{-1}^{1} P_k P_ℓ = δ_{kℓ}/(2ℓ+1)`. -/
theorem integral_legendreP_mul (k l : ℕ) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, (legendreP k).eval t * (legendreP l).eval t =
      if k = l then 1 / (2 * (l : ℝ) + 1) else 0 := by
  simp only [← Polynomial.eval_mul]
  rw [← polyMean_apply]
  split_ifs with h
  · rw [h, polyMean_legendreP_sq]
  · exact polyMean_legendreP_mul_of_ne h

/-- `P_ℓ` has degree `ℓ`. -/
theorem natDegree_legendreP (l : ℕ) : (legendreP l).natDegree = l := by
  induction l using Nat.twoStepInduction with
  | zero => simp [legendreP_zero]
  | one => simp [legendreP_one]
  | more l ih0 ih1 =>
    have hc : (2 * (l : ℝ) + 3) / ((l : ℝ) + 2) ≠ 0 := by positivity
    have hne : legendreP (l + 1) ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at ih1
      omega
    have h1 : (Polynomial.C ((2 * (l : ℝ) + 3) / ((l : ℝ) + 2)) * Polynomial.X *
        legendreP (l + 1)).natDegree = l + 2 := by
      rw [mul_assoc, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_mul hne, ih1]
    have h2 : (Polynomial.C (((l : ℝ) + 1) / ((l : ℝ) + 2)) * legendreP l).natDegree ≤ l :=
      (Polynomial.natDegree_C_mul_le _ _).trans ih0.le
    rw [legendreP, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]

/-- The recursion behind the Funk-Hecke formula, for `Q = t^k`. -/
lemma zonalPair_legendreP_rel (n a : S2) (l : ℕ) (k : ℝ) (Q : Polynomial ℝ)
    (hQ : Polynomial.X * Polynomial.derivative Q = Polynomial.C k * Q) :
    ⟪(n : E3), (a : E3)⟫ * zonalPair n a (Polynomial.derivative Q) (legendreP l) =
      ((l : ℝ) + 1) * zonalPair n a Q (legendreP (l + 1)) +
        (k + 1 - l) * zonalPair n a Q (Polynomial.X * legendreP l) := by
  have h := zonalPair_by_parts n a Q (legendreP l)
  rw [hQ, one_sub_sq_mul_derivative_legendreP, zonalPair_C_mul_left, zonalPair_C_mul_right,
    map_sub] at h
  linarith

/-- The Funk-Hecke formula for a polynomial kernel. -/
lemma zonalPair_legendreP (n a : S2) (l : ℕ) : ∀ P : Polynomial ℝ,
    zonalPair n a P (legendreP l) =
      polyMean (P * legendreP l) * (legendreP l).eval ⟪(n : E3), (a : E3)⟫ := by
  -- it is enough to look at monomials
  have red : ∀ l : ℕ, (∀ k : ℕ, zonalPair n a (Polynomial.X ^ k) (legendreP l) =
      polyMean (Polynomial.X ^ k * legendreP l) * (legendreP l).eval ⟪(n : E3), (a : E3)⟫) →
      ∀ P : Polynomial ℝ, zonalPair n a P (legendreP l) =
        polyMean (P * legendreP l) * (legendreP l).eval ⟪(n : E3), (a : E3)⟫ := by
    intro l h P
    have hL : (zonalPair n a).flip (legendreP l) =
        (legendreP l).eval ⟪(n : E3), (a : E3)⟫ •
          polyMean.comp (LinearMap.mulRight ℝ (legendreP l)) := by
      refine polyLinear_ext fun k => ?_
      simp only [LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, smul_eq_mul]
      rw [h k, mul_comm]
    have := congrArg (fun L : Polynomial ℝ →ₗ[ℝ] ℝ => L P) hL
    simp only [LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hX : ∀ k : ℕ, Polynomial.X * Polynomial.derivative (Polynomial.X ^ k : Polynomial ℝ) =
      Polynomial.C (k : ℝ) * Polynomial.X ^ k := by
    intro k
    rcases k with _ | k
    · simp
    · rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel]
      ring
  induction l using Nat.twoStepInduction with
  | zero =>
    intro P
    rw [legendreP_zero, zonalPair_apply, mul_one, ← integral_eval_inner_sphereProb n P]
    simp
  | one =>
    refine red 1 fun k => ?_
    have h1 := zonalPair_legendreP_rel n a 0 k (Polynomial.X ^ k) (hX k)
    have h2 := polyMean_legendreP_rec 0 k (Polynomial.X ^ k) (Nat.cast_nonneg k) (hX k)
    have h3 : zonalPair n a (Polynomial.derivative (Polynomial.X ^ k)) (legendreP 0) =
        polyMean (Polynomial.derivative (Polynomial.X ^ k) * legendreP 0) := by
      rw [legendreP_zero, zonalPair_apply, mul_one, ← integral_eval_inner_sphereProb n]
      simp
    rw [h3, h2] at h1
    simp only [legendreP_zero, legendreP_one, mul_one, Nat.cast_zero, zero_add, sub_zero,
      one_mul, Polynomial.eval_X] at h1 ⊢
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk
    linear_combination -h1
  | more l ih0 ih1 =>
    refine red (l + 2) fun k => ?_
    set Q : Polynomial ℝ := Polynomial.X ^ k
    have h1 := zonalPair_legendreP_rel n a (l + 1) k Q (hX k)
    have hrec := polyMean_legendreP_rec (l + 1) k Q (Nat.cast_nonneg k) (hX k)
    have hrel := polyMean_legendreP_rel (l + 1) k Q (hX k)
    rw [ih1, hrec] at h1
    rw [hrec] at hrel
    have h2 : (2 * (l : ℝ) + 3) * zonalPair n a Q (Polynomial.X * legendreP (l + 1)) =
        ((l : ℝ) + 2) * zonalPair n a Q (legendreP (l + 2)) +
          ((l : ℝ) + 1) * (polyMean (Q * legendreP l) *
            (legendreP l).eval ⟪(n : E3), (a : E3)⟫) := by
      rw [← ih0, ← zonalPair_C_mul_right, ← zonalPair_C_mul_right, ← zonalPair_C_mul_right,
        ← map_add]
      congr 1
      linear_combination -legendreP_bonnet l
    have h5 : (2 * (l : ℝ) + 3) * polyMean (Q * (Polynomial.X * legendreP (l + 1))) =
        ((l : ℝ) + 2) * polyMean (Q * legendreP (l + 2)) +
          ((l : ℝ) + 1) * polyMean (Q * legendreP l) := by
      rw [← polyMean_C_mul, ← polyMean_C_mul, ← polyMean_C_mul, ← map_add]
      congr 1
      linear_combination (-Q) * legendreP_bonnet l
    have h3 := congrArg (Polynomial.eval ⟪(n : E3), (a : E3)⟫) (legendreP_bonnet l)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X] at h3
    push_cast at h1 hrel
    have hne : ((l : ℝ) + 2) * ((l : ℝ) + k + 3) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    linear_combination (-(2 * (l : ℝ) + 3)) * h1 - ((k : ℝ) - l) * h2 -
      ((l : ℝ) + k + 3) * polyMean (Q * legendreP (l + 2)) * h3 +
      (legendreP l).eval ⟪(n : E3), (a : E3)⟫ * (2 * (l : ℝ) + 3) * hrel +
      (legendreP l).eval ⟪(n : E3), (a : E3)⟫ * ((k : ℝ) - l) * h5

/-- Every number in `[-1, 1]` is the cosine of the angle of two directions. -/
lemma exists_inner_eq {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ n a : S2, ⟪(n : E3), (a : E3)⟫ = t := by
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ⟨⟨!₂[1, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩,
    ⟨!₂[t, √(1 - t ^ 2), 0], ?_⟩, ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt h0]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- Legendre polynomials are bounded by `1` on `[-1, 1]`. -/
theorem abs_legendreP_le_one (l : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(legendreP l).eval t| ≤ 1 := by
  obtain ⟨n, a, hna⟩ := exists_inner_eq ht
  have h := zonalPair_legendreP n a l (legendreP l)
  rw [hna, polyMean_legendreP_sq, zonalPair_apply] at h
  have hsq : ∀ m : S2, ∫ Ω : S2, (legendreP l).eval ⟪(m : E3), (Ω : E3)⟫ ^ 2 ∂sphereProb =
      1 / (2 * (l : ℝ) + 1) := by
    intro m
    rw [← polyMean_legendreP_sq, ← integral_eval_inner_sphereProb m]
    simp only [Polynomial.eval_mul, sq]
  have hle : |∫ Ω : S2, (legendreP l).eval ⟪(n : E3), (Ω : E3)⟫ *
      (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb| ≤ 1 / (2 * (l : ℝ) + 1) := by
    calc _ ≤ ∫ Ω : S2, |(legendreP l).eval ⟪(n : E3), (Ω : E3)⟫ *
          (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫| ∂sphereProb := abs_integral_le_integral_abs
      _ ≤ ∫ Ω : S2, (1 / 2 * (legendreP l).eval ⟪(n : E3), (Ω : E3)⟫ ^ 2 +
          1 / 2 * (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫ ^ 2) ∂sphereProb := by
        refine integral_mono (integrable_sphereProb_of_continuous (by fun_prop))
          (integrable_sphereProb_of_continuous (by fun_prop)) fun Ω => ?_
        simp only [abs_mul]
        nlinarith [sq_nonneg (|(legendreP l).eval ⟪(n : E3), (Ω : E3)⟫| -
          |(legendreP l).eval ⟪(a : E3), (Ω : E3)⟫|),
          sq_abs ((legendreP l).eval ⟪(n : E3), (Ω : E3)⟫),
          sq_abs ((legendreP l).eval ⟪(a : E3), (Ω : E3)⟫)]
      _ = 1 / (2 * (l : ℝ) + 1) := by
        rw [integral_add (integrable_sphereProb_of_continuous (by fun_prop))
          (integrable_sphereProb_of_continuous (by fun_prop)), integral_const_mul,
          integral_const_mul, hsq, hsq]
        ring
  have hl : 0 < 1 / (2 * (l : ℝ) + 1) := by positivity
  rw [h, abs_mul, abs_of_pos hl] at hle
  exact le_of_mul_le_mul_left (by linarith) hl

/-- Polynomials are dense in `L¹[-1, 1]`. -/
lemma exists_polynomial_integral_abs_sub_le {K : ℝ → ℝ}
    (hK : IntervalIntegrable K volume (-1) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∫ t in (-1 : ℝ)..1, |K t - p.eval t| ≤ ε := by
  have : (volume.restrict (Ioc (-1 : ℝ) 1)).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (by simp)
  obtain ⟨g, -, hKg, hg, -⟩ :=
    Integrable.exists_hasCompactSupport_integral_sub_le hK.1 (half_pos hε)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn (ε / 4)
    (by positivity)
  refine ⟨p, ?_⟩
  have hgi : IntervalIntegrable g volume (-1) 1 := hg.intervalIntegrable _ _
  have hpi : IntervalIntegrable (fun t => p.eval t) volume (-1) 1 :=
    p.continuous.intervalIntegrable _ _
  have h1 : ∫ t in (-1 : ℝ)..1, |K t - g t| ≤ ε / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    simpa only [Real.norm_eq_abs] using hKg
  have h2 : ∫ t in (-1 : ℝ)..1, |g t - p.eval t| ≤ ε / 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := ε / 4) (f := fun t => |g t - p.eval t|) (fun t ht => by
        rw [uIoc_of_le (by norm_num)] at ht
        rw [Real.norm_eq_abs, abs_abs, abs_sub_comm]
        exact (hp t ⟨ht.1.le, ht.2⟩).le)
    have h3 := (le_abs_self _).trans this
    norm_num at h3
    linarith
  calc ∫ t in (-1 : ℝ)..1, |K t - p.eval t|
      ≤ ∫ t in (-1 : ℝ)..1, (|K t - g t| + |g t - p.eval t|) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (hK.sub hpi).abs
          ((hK.sub hgi).abs.add (hgi.sub hpi).abs) fun t _ => abs_sub_le _ _ _
    _ = _ := intervalIntegral.integral_add (hK.sub hgi).abs (hgi.sub hpi).abs
    _ ≤ ε := by linarith

/-- The Funk-Hecke formula for Legendre polynomials. -/
theorem funkHecke_legendreP (l : ℕ) (n a : S2) {K : ℝ → ℝ}
    (hK : IntervalIntegrable K volume (-1) 1) :
    ∫ Ω : S2, K ⟪(n : E3), (Ω : E3)⟫ * (legendreP l).eval ⟪(Ω : E3), (a : E3)⟫ ∂sphereProb =
      ((1 / 2) * ∫ t in (-1 : ℝ)..1, K t * (legendreP l).eval t) *
        (legendreP l).eval ⟪(n : E3), (a : E3)⟫ := by
  simp only [real_inner_comm (a : E3) _]
  rw [real_inner_comm (n : E3) (a : E3)]
  set c := (legendreP l).eval ⟪(n : E3), (a : E3)⟫ with hc
  have hc1 : |c| ≤ 1 := abs_legendreP_le_one l (inner_sphere_mem_Icc n a)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_integral_abs_sub_le hK hε
  have hpi : IntervalIntegrable (fun t => p.eval t) volume (-1) 1 :=
    p.continuous.intervalIntegrable _ _
  have hKp : IntervalIntegrable (fun t => K t - p.eval t) volume (-1) 1 := hK.sub hpi
  have hpoly := zonalPair_legendreP n a l p
  rw [zonalPair_apply, polyMean_apply] at hpoly
  simp only [Polynomial.eval_mul] at hpoly
  -- both sides are continuous in the `L¹` norm of the kernel
  have hmul : ∀ {k : ℝ → ℝ}, IntervalIntegrable k volume (-1) 1 →
      Integrable (fun Ω : S2 => k ⟪(n : E3), (Ω : E3)⟫ *
        (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫) sphereProb := by
    intro k hk
    refine (integrable_inner_sphereProb n hk).mul_bdd (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun Ω => ?_)
    exact abs_legendreP_le_one l (inner_sphere_mem_Icc a Ω)
  have hmul' : ∀ {k : ℝ → ℝ}, IntervalIntegrable k volume (-1) 1 →
      IntervalIntegrable (fun t => k t * (legendreP l).eval t) volume (-1) 1 := fun hk =>
    hk.mul_continuousOn (legendreP l).continuous.continuousOn
  have h1 : |(∫ Ω : S2, K ⟪(n : E3), (Ω : E3)⟫ *
      (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb) -
      ∫ Ω : S2, p.eval ⟪(n : E3), (Ω : E3)⟫ *
        (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫ ∂sphereProb| ≤ ε / 2 := by
    rw [← integral_sub (hmul hK) (hmul hpi)]
    calc _ ≤ ∫ Ω : S2, |K ⟪(n : E3), (Ω : E3)⟫ * (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫ -
          p.eval ⟪(n : E3), (Ω : E3)⟫ * (legendreP l).eval ⟪(a : E3), (Ω : E3)⟫| ∂sphereProb :=
          abs_integral_le_integral_abs
      _ ≤ ∫ Ω : S2, |K ⟪(n : E3), (Ω : E3)⟫ - p.eval ⟪(n : E3), (Ω : E3)⟫| ∂sphereProb := by
        refine integral_mono ((hmul hK).sub (hmul hpi)).abs
          (integrable_inner_sphereProb n hKp.abs) fun Ω => ?_
        simp only [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_legendreP_le_one l (inner_sphere_mem_Icc a Ω))
      _ = (1 / 2) * ∫ t in (-1 : ℝ)..1, |K t - p.eval t| :=
        integral_inner_sphereProb n (f := fun t => |K t - p.eval t|) hKp.abs.1.aestronglyMeasurable
      _ ≤ ε / 2 := by linarith
  have h2 : |(1 / 2) * (∫ t in (-1 : ℝ)..1, K t * (legendreP l).eval t) -
      (1 / 2) * ∫ t in (-1 : ℝ)..1, p.eval t * (legendreP l).eval t| ≤ ε / 2 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hmul' hK) (hmul' hpi), abs_mul]
    have : |∫ t in (-1 : ℝ)..1, (K t * (legendreP l).eval t - p.eval t * (legendreP l).eval t)| ≤
        ∫ t in (-1 : ℝ)..1, |K t - p.eval t| := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num) ((hmul' hK).sub (hmul' hpi)).abs
        hKp.abs fun t ht => ?_
      simp only [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_legendreP_le_one l ht)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  rw [hpoly, ← hc] at h1
  have h3 : |((1 / 2) * (∫ t in (-1 : ℝ)..1, K t * (legendreP l).eval t) -
      (1 / 2) * ∫ t in (-1 : ℝ)..1, p.eval t * (legendreP l).eval t) * c| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc1).trans h2
  rw [Real.dist_eq]
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- The case `ℓ = 1` for an arbitrary vector. -/
theorem funkHecke_linear (n : S2) (v : E3) {K : ℝ → ℝ} (hK : IntervalIntegrable K volume (-1) 1) :
    ∫ Ω : S2, K ⟪(n : E3), (Ω : E3)⟫ * ⟪v, (Ω : E3)⟫ ∂sphereProb =
      ((1 / 2) * ∫ t in (-1 : ℝ)..1, K t * (legendreP 1).eval t) * ⟪v, (n : E3)⟫ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · obtain ⟨a, ha⟩ := exists_direction hv
    have h := funkHecke_legendreP 1 n a hK
    have e : ∀ m : S2, ⟪v, (m : E3)⟫ =
        ‖v‖ * (legendreP 1).eval ⟪(m : E3), (a : E3)⟫ := by
      intro m
      conv_lhs => rw [ha, real_inner_smul_left, real_inner_comm]
      simp [legendreP_one]
    simp only [e, mul_left_comm _ ‖v‖]
    rw [integral_const_mul, h]

end RadiativeBounds
