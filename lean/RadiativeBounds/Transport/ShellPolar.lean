-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellSystem

/-!
# Polar coordinates for the redshifted position measure

`dm = (B/N²) dx = 4π (B r²/N²) dr dn/(4π)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

namespace StaticMetric

variable (G : StaticMetric)

/-- The radial density `4π r² B/N²` of the redshifted position measure. -/
def polarDensity (r : ℝ) : ℝ := 4 * Real.pi * (r ^ 2 * (G.B r / G.N r ^ 2))

theorem continuousOn_polarDensity : ContinuousOn G.polarDensity (Icc G.Rin G.Rout) := by
  unfold polarDensity
  exact continuousOn_const.mul ((continuousOn_id.pow 2).mul
    (G.contDiffOn_B.continuousOn.div (G.contDiffOn_N.continuousOn.pow 2)
      fun r hr => (pow_pos (G.N_pos r hr) 2).ne'))

theorem polarDensity_pos {r : ℝ} (hr : r ∈ Icc G.Rin G.Rout) : 0 < G.polarDensity r := by
  have h1 := G.pos_of_mem hr
  have h2 := G.N_pos r hr
  have h3 := G.B_pos r hr
  unfold polarDensity
  positivity

/-- `4π r² B/N² = 4π b² B`. -/
theorem polarDensity_eq {r : ℝ} : G.polarDensity r = 4 * Real.pi * (G.b r ^ 2 * G.B r) := by
  unfold polarDensity b
  rw [div_pow]
  ring

theorem aemeasurable_polarDensity :
    AEMeasurable (fun r => ENNReal.ofReal (G.polarDensity r)) (volume.restrict (Ioo G.Rin G.Rout)) :=
  ((G.continuousOn_polarDensity.mono Ioo_subset_Icc_self).aemeasurable
    measurableSet_Ioo).ennreal_ofReal

/-- Polar coordinates for non-negative functions. -/
theorem lintegral_posMeasure {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂G.posMeasure =
      ∫⁻ r in Ioo G.Rin G.Rout, ENNReal.ofReal (G.polarDensity r) *
        ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb := by
  -- a density that is measurable on the whole line
  set ρ : ℝ → ℝ := IccExtend G.Rin_lt_Rout.le
    ((Icc G.Rin G.Rout).domRestrict fun r => G.B r / G.N r ^ 2) with hρ
  have hc : ContinuousOn (fun r => G.B r / G.N r ^ 2) (Icc G.Rin G.Rout) :=
    G.contDiffOn_B.continuousOn.div (G.contDiffOn_N.continuousOn.pow 2)
      fun r hr => (pow_pos (G.N_pos r hr) 2).ne'
  have hρc : Continuous ρ := hc.domRestrict.Icc_extend' (h := G.Rin_lt_Rout.le)
  have hρe : ∀ r ∈ Icc G.Rin G.Rout, ρ r = G.B r / G.N r ^ 2 := fun r hr => by
    rw [hρ, IccExtend_of_mem _ _ hr, domRestrict_apply]
  have hm : G.posMeasure =
      (volume.restrict G.region).withDensity fun x => ENNReal.ofReal (ρ ‖x‖) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem G.measurableSet_openShell] with x hx
    rw [hρe _ (G.region_subset_closedRegion hx)]
  have hρm : Measurable fun x : E3 => ENNReal.ofReal (ρ ‖x‖) :=
    (hρc.comp continuous_norm).measurable.ennreal_ofReal
  have hinner : Measurable (fun r : ℝ => ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb) :=
    Measurable.lintegral_prod_left' (f := fun p : S2 × ℝ => f (p.2 • (p.1 : E3)))
      (hf.comp measurable_smul_sphere)
  rw [hm, lintegral_withDensity_eq_lintegral_mul _ hρm hf]
  have h1 := lintegral_shell_polar (r₂ := G.Rout) G.Rin_pos.le (hρm.mul hf)
  refine h1.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr' : r ∈ Icc G.Rin G.Rout := Ioo_subset_Icc_self hr
  have hr0 := G.pos_of_mem hr'
  have h2 : ∀ n : S2, ((fun x : E3 => ENNReal.ofReal (ρ ‖x‖)) * f) (r • (n : E3)) =
      ENNReal.ofReal (G.B r / G.N r ^ 2) * f (r • (n : E3)) := by
    intro n
    simp only [Pi.mul_apply, norm_smul_sphere hr0, hρe r hr']
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, polarDensity,
    ENNReal.ofReal_mul (p := 4 * Real.pi) (by positivity),
    ENNReal.ofReal_mul (p := r ^ 2) (by positivity)]
  ring

/-- The redshifted position measure is the image of a product measure. -/
theorem posMeasure_eq_map :
    G.posMeasure = (sphereProb.prod ((volume.restrict (Ioo G.Rin G.Rout)).withDensity
      fun r => ENNReal.ofReal (G.polarDensity r))).map fun p : S2 × ℝ => p.2 • (p.1 : E3) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hcomp : Measurable fun p : S2 × ℝ => f (p.2 • (p.1 : E3)) := hf.comp measurable_smul_sphere
  have hinner : Measurable (fun r : ℝ => ∫⁻ n : S2, f (r • (n : E3)) ∂sphereProb) :=
    Measurable.lintegral_prod_left' hcomp
  rw [G.lintegral_posMeasure hf, lintegral_map hf measurable_smul_sphere,
    lintegral_prod_symm' _ hcomp,
    lintegral_withDensity_eq_lintegral_mul₀ G.aemeasurable_polarDensity hinner.aemeasurable]
  rfl

/-- Polar coordinates for integrable functions. -/
theorem integral_posMeasure {f : E3 → ℝ} (hf : Integrable f G.posMeasure) :
    ∫ x, f x ∂G.posMeasure =
      ∫ r in Ioo G.Rin G.Rout, G.polarDensity r * ∫ n : S2, f (r • (n : E3)) ∂sphereProb := by
  rw [G.posMeasure_eq_map] at hf ⊢
  have hf' := (integrable_map_measure hf.aestronglyMeasurable
    measurable_smul_sphere.aemeasurable).mp hf
  rw [integral_map measurable_smul_sphere.aemeasurable hf.aestronglyMeasurable]
  refine (integral_prod_symm _ hf').trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul₀ G.aemeasurable_polarDensity
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (G.polarDensity_pos (Ioo_subset_Icc_self hr)).le]
  rfl

/-- Integrals of functions of the radius. -/
theorem integral_posMeasure_radial {φ : ℝ → ℝ}
    (hf : Integrable (fun x : E3 => φ ‖x‖) G.posMeasure) :
    ∫ x, φ ‖x‖ ∂G.posMeasure = ∫ r in Ioo G.Rin G.Rout, G.polarDensity r * φ r := by
  rw [G.integral_posMeasure hf]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 := G.pos_of_mem (Ioo_subset_Icc_self hr)
  simp only [norm_smul_sphere hr0, integral_const, probReal_univ, one_smul]

/-- A property that holds for almost every radius and direction holds almost everywhere. -/
theorem ae_posMeasure_of_polar {p : E3 → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ r ∈ Ioo G.Rin G.Rout, ∀ᵐ n : S2 ∂sphereProb, p (r • (n : E3))) :
    ∀ᵐ x ∂G.posMeasure, p x := by
  have h1 : ∫⁻ x, {x | p x}ᶜ.indicator 1 x ∂G.posMeasure = 0 := by
    rw [G.lintegral_posMeasure (measurable_one.indicator hp.compl)]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).trans lintegral_zero
    have h2 : ∫⁻ n : S2, {x | p x}ᶜ.indicator 1 (r • (n : E3)) ∂sphereProb = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [h r hr] with n hn
      exact indicator_of_notMem (notMem_compl_iff.2 hn) _
    rw [h2, mul_zero]
  rw [lintegral_indicator_one hp.compl] at h1
  exact h1

/-- Integration over the directions: a function of the position times a function of `μ`. -/
theorem integral_phase_mul_mu {Φ : E3 → ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc (-1 : ℝ) 1)))
    (hi : Integrable (fun q : E3 × S2 => Φ q.1 * g (radialMu q.1 q.2)) G.phase) :
    ∫ q, Φ q.1 * g (radialMu q.1 q.2) ∂G.phase =
      (∫ x, Φ x ∂G.posMeasure) * ((1 / 2) * ∫ t in (-1 : ℝ)..1, g t) := by
  have := G.isFiniteMeasure_posMeasure
  refine (integral_prod _ hi).trans ?_
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [G.ae_mem_region] with x hx
  have hr0 : ‖x‖ ≠ 0 := (G.Rin_pos.trans hx.1).ne'
  have hn : ‖unitVec x‖ = 1 := by
    rw [unitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0]
  have h := integral_inner_sphereProb ⟨unitVec x, mem_sphere_zero_iff_norm.2 hn⟩ hg
  rw [integral_const_mul]
  congr 1

/-- Integrals over phase space of a function of the radius times a function of `μ`. -/
theorem integral_phase_radial {φ g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc (-1 : ℝ) 1)))
    (hφ : Integrable (fun x : E3 => φ ‖x‖) G.posMeasure)
    (hi : Integrable (fun q : E3 × S2 => φ ‖q.1‖ * g (radialMu q.1 q.2)) G.phase) :
    ∫ q, φ ‖q.1‖ * g (radialMu q.1 q.2) ∂G.phase =
      (∫ r in Ioo G.Rin G.Rout, G.polarDensity r * φ r) *
        ((1 / 2) * ∫ t in (-1 : ℝ)..1, g t) := by
  rw [G.integral_phase_mul_mu (Φ := fun x => φ ‖x‖) hg hi, G.integral_posMeasure_radial hφ]

/-- A function of the radius that is continuous on the closed shell is measurable there. -/
theorem aestronglyMeasurable_radial {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc G.Rin G.Rout)) :
    AEStronglyMeasurable (fun x : E3 => φ ‖x‖) G.posMeasure := by
  have h1 : ContinuousOn (fun x : E3 => φ ‖x‖) G.region :=
    hφ.comp continuous_norm.continuousOn fun x hx => G.region_subset_closedRegion hx
  exact (h1.aestronglyMeasurable G.measurableSet_openShell).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- Such a function is square integrable. -/
theorem memLp_radial {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc G.Rin G.Rout)) (p : ℝ≥0∞) :
    MemLp (fun x : E3 => φ ‖x‖) p G.posMeasure := by
  have := G.isFiniteMeasure_posMeasure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine MemLp.of_bound (G.aestronglyMeasurable_radial hφ) C ?_
  filter_upwards [G.ae_mem_region] with x hx
  exact hC _ (G.region_subset_closedRegion hx)

end StaticMetric

end RadiativeBounds
