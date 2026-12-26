-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Two tools for the uniqueness of weak solutions of transport equations

* `ae_eq_zero_of_integral_comp`: a function that is orthogonal to all `G ∘ e`, with `G` smooth and
  compactly supported and `e` injective, vanishes almost everywhere.
* `rayIntegral f B p = ∫₀^∞ e^{-s} f(p + s B p) ds`: for a bounded `C¹` function `f` with bounded
  derivative and a linear `B` with `B² = 0` it is `C¹` and solves `φ - Dφ(p)(B p) = f`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff

namespace RadiativeBounds

section Density

variable {X V : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- A function that is orthogonal to all `G ∘ e`, with `G` smooth and compactly supported in an
open set `U` and `e` injective with values in `U`, vanishes almost everywhere. -/
theorem ae_eq_zero_of_integral_comp {P : Measure X} {s : Set X} (hs : MeasurableSet s)
    (hPs : ∀ᵐ x ∂P, x ∈ s) {e : X → V} (he : Measurable e) (hinj : InjOn e s) {U : Set V}
    (hU : IsOpen U) (heU : ∀ x ∈ s, e x ∈ U) {u : X → ℝ}
    (hu : ∀ K : Set V, IsCompact K → IntegrableOn u (e ⁻¹' K) P)
    (h : ∀ G : V → ℝ, ContDiff ℝ ∞ G → HasCompactSupport G → tsupport G ⊆ U →
      ∫ x, u x * G (e x) ∂P = 0) : ∀ᵐ x ∂P, u x = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Eventually.of_forall fun x => (hX.false x).elim
  have : StandardBorelSpace s := hs.standardBorel
  have hemb : MeasurableEmbedding (fun x : s => e x) :=
    (he.comp measurable_subtypeVal).measurableEmbedding (injOn_iff_injective.1 hinj)
  obtain ⟨r, hr, hre⟩ := hemb.exists_measurable_extend (g := fun x : s => (x : X))
    measurable_subtypeVal (fun _ => hX)
  have hre' : ∀ x ∈ s, r (e x) = x := fun x hx => congrFun hre ⟨x, hx⟩
  have hmap : (P.map e).map r = P := by
    rw [Measure.map_map hr he]
    conv_rhs => rw [← Measure.map_id (μ := P)]
    exact Measure.map_congr (hPs.mono fun x hx => hre' x hx)
  have hloc : LocallyIntegrable (u ∘ r) (P.map e) := by
    rw [locallyIntegrable_iff]
    intro K hK
    have h1 : IntegrableOn (fun x => (u ∘ r) (e x)) (e ⁻¹' K) P := by
      refine (hu K hK).congr ?_
      filter_upwards [ae_restrict_of_ae hPs] with x hx
      simp [hre' x hx]
    have h2 : AEStronglyMeasurable (u ∘ r) ((P.map e).restrict K) := by
      have h3 : AEStronglyMeasurable u (((P.map e).restrict K).map r) := by
        have h4 : ((P.map e).restrict K).map r = P.restrict (e ⁻¹' K) := by
          rw [Measure.restrict_map he hK.measurableSet, Measure.map_map hr he]
          conv_rhs => rw [← Measure.map_id (μ := P.restrict (e ⁻¹' K))]
          exact Measure.map_congr ((ae_restrict_of_ae hPs).mono fun x hx => hre' x hx)
        rw [h4]
        exact (hu K hK).aestronglyMeasurable
      exact h3.comp_measurable hr
    rw [IntegrableOn] at h1 ⊢
    rw [Measure.restrict_map he hK.measurableSet] at h2 ⊢
    exact (integrable_map_measure h2 he.aemeasurable).2 h1
  have key : ∀ᵐ y ∂(P.map e), y ∈ U → (u ∘ r) y = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn U)
      (fun G hG hGc hGU => ?_)
    have hGm : AEStronglyMeasurable (fun y => G y • (u ∘ r) y) (P.map e) :=
      hG.continuous.aestronglyMeasurable.smul hloc.aestronglyMeasurable
    rw [integral_map he.aemeasurable hGm, ← h G hG hGc hGU]
    refine integral_congr_ae ?_
    filter_upwards [hPs] with x hx
    simp [hre' x hx, mul_comm]
  have h5 := ae_of_ae_map he.aemeasurable key
  filter_upwards [h5, hPs] with x hx hxs
  simpa [hre' x hxs] using hx (heU x hxs)

end Density

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral of `f` along the ray from `p` in the direction `B p`, with the weight `e^{-s}`. -/
def rayIntegral (f : E → ℝ) (B : E →L[ℝ] E) (p : E) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-s) * f (p + s • B p)

theorem integrableOn_exp_neg_mul_linear (a b : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * (a + s * b)) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have h2 : IntegrableOn (fun s : ℝ => Real.exp (-s) * s) (Ioi 0) := by
    refine (Real.GammaIntegral_convergent (s := 2) two_pos).congr_fun (fun s _ => ?_)
      measurableSet_Ioi
    norm_num
  refine IntegrableOn.congr_fun ((h1.mul_const a).add (h2.mul_const b)) (fun s _ => ?_)
    measurableSet_Ioi
  simp only [Pi.add_apply]
  ring

variable {f : E → ℝ} {B : E →L[ℝ] E} {C : ℝ}

theorem integrableOn_ray (hf : Continuous f) (hC : ∀ p, |f p| ≤ C) (p : E) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * f (p + s • B p)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).mul_const C).mono'
    (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le

theorem abs_rayIntegral_le (hC : ∀ p, |f p| ≤ C) (p : E) : |rayIntegral f B p| ≤ C := by
  have h1 : ∫ s in Ioi (0 : ℝ), Real.exp (-s) * C = C := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).mul_const C)
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le

/-- The derivative of the integrand. -/
theorem hasFDerivAt_ray (hf : ContDiff ℝ 1 f) (s : ℝ) (p : E) :
    HasFDerivAt (fun p => Real.exp (-s) * f (p + s • B p))
      (Real.exp (-s) • (fderiv ℝ f (p + s • B p)).comp (ContinuousLinearMap.id ℝ E + s • B)) p := by
  have h1 : HasFDerivAt (fun p => p + s • B p) (ContinuousLinearMap.id ℝ E + s • B) p :=
    (ContinuousLinearMap.id ℝ E + s • B).hasFDerivAt
  have h2 := (hf.differentiable one_ne_zero (p + s • B p)).hasFDerivAt
  exact (h2.comp p h1).const_mul _

theorem norm_ray_deriv_le (hC : ∀ p, ‖fderiv ℝ f p‖ ≤ C) {s : ℝ} (hs : 0 < s) (p : E) :
    ‖Real.exp (-s) • (fderiv ℝ f (p + s • B p)).comp (ContinuousLinearMap.id ℝ E + s • B)‖ ≤
      Real.exp (-s) * (C + s * (C * ‖B‖)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC p)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.id ℝ E + s • B‖ ≤ 1 + s * ‖B‖ := by
    refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  calc _ ≤ C * (1 + s * ‖B‖) := mul_le_mul (hC _) h1 (norm_nonneg _) hC0
    _ = _ := by ring

theorem continuous_ray_deriv (hf : ContDiff ℝ 1 f) :
    Continuous fun q : E × ℝ => Real.exp (-q.2) •
      (fderiv ℝ f (q.1 + q.2 • B q.1)).comp (ContinuousLinearMap.id ℝ E + q.2 • B) := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have h2 : Continuous fun q : E × ℝ => fderiv ℝ f (q.1 + q.2 • B q.1) := h1.comp (by fun_prop)
  have h3 : Continuous fun q : E × ℝ => ContinuousLinearMap.id ℝ E + q.2 • B := by fun_prop
  exact (by fun_prop : Continuous fun q : E × ℝ => Real.exp (-q.2)).smul (h2.clm_comp h3)

theorem hasFDerivAt_rayIntegral (hf : ContDiff ℝ 1 f) (hC : ∀ p, |f p| ≤ C)
    (hC' : ∀ p, ‖fderiv ℝ f p‖ ≤ C) (p : E) :
    HasFDerivAt (rayIntegral f B) (∫ s in Ioi (0 : ℝ), Real.exp (-s) •
      (fderiv ℝ f (p + s • B p)).comp (ContinuousLinearMap.id ℝ E + s • B)) p := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun p s => Real.exp (-s) * f (p + s • B p))
    (F' := fun p s => Real.exp (-s) •
      (fderiv ℝ f (p + s • B p)).comp (ContinuousLinearMap.id ℝ E + s • B))
    (bound := fun s => Real.exp (-s) * (C + s * (C * ‖B‖))) univ_mem
    (Eventually.of_forall fun q => (integrableOn_ray (B := B) hf.continuous hC q).aestronglyMeasurable)
    (integrableOn_ray (B := B) hf.continuous hC p) ?_ ?_ (integrableOn_exp_neg_mul_linear _ _) ?_
  · exact ((continuous_ray_deriv hf).comp (by fun_prop : Continuous fun s : ℝ => (p, s))
      ).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs q _
    exact norm_ray_deriv_le hC' hs q
  · exact Eventually.of_forall fun s q _ => hasFDerivAt_ray hf s q

theorem contDiff_rayIntegral (hf : ContDiff ℝ 1 f) (hC : ∀ p, |f p| ≤ C)
    (hC' : ∀ p, ‖fderiv ℝ f p‖ ≤ C) : ContDiff ℝ 1 (rayIntegral f B) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (hasFDerivAt_rayIntegral hf hC hC' p).differentiableAt, ?_⟩
  have h1 : fderiv ℝ (rayIntegral f B) = fun p => ∫ s in Ioi (0 : ℝ), Real.exp (-s) •
      (fderiv ℝ f (p + s • B p)).comp (ContinuousLinearMap.id ℝ E + s • B) :=
    funext fun p => (hasFDerivAt_rayIntegral hf hC hC' p).fderiv
  rw [h1]
  refine continuous_of_dominated (bound := fun s => Real.exp (-s) * (C + s * (C * ‖B‖)))
    (fun p => ?_) (fun p => ?_) (integrableOn_exp_neg_mul_linear _ _) ?_
  · exact ((continuous_ray_deriv hf).comp (by fun_prop : Continuous fun s : ℝ => (p, s))
      ).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_ray_deriv_le hC' hs p
  · exact Eventually.of_forall fun s =>
      (continuous_ray_deriv hf).comp (by fun_prop : Continuous fun p : E => (p, s))

/-- The ray integral solves the transport equation `φ - Dφ(p)(B p) = f`. -/
theorem fderiv_rayIntegral_apply (hf : ContDiff ℝ 1 f) (hC : ∀ p, |f p| ≤ C)
    (hC' : ∀ p, ‖fderiv ℝ f p‖ ≤ C) (hB : ∀ p, B (B p) = 0) (p : E) :
    fderiv ℝ (rayIntegral f B) p (B p) = rayIntegral f B p - f p := by
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-s) •
      (fderiv ℝ f (p + s • B p)).comp (ContinuousLinearMap.id ℝ E + s • B)) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_linear C (C * ‖B‖)).mono' ?_ ?_
    · exact ((continuous_ray_deriv hf).comp (by fun_prop : Continuous fun s : ℝ => (p, s))
        ).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact norm_ray_deriv_le hC' hs p
  rw [(hasFDerivAt_rayIntegral hf hC hC' p).fderiv, ContinuousLinearMap.integral_apply hint]
  have h1 : ∀ s : ℝ, (Real.exp (-s) •
      (fderiv ℝ f (p + s • B p)).comp (ContinuousLinearMap.id ℝ E + s • B)) (B p) =
      Real.exp (-s) * fderiv ℝ f (p + s • B p) (B p) := fun s => by simp [hB]
  have hint1 : IntegrableOn (fun s : ℝ => Real.exp (-s) * fderiv ℝ f (p + s • B p) (B p))
      (Ioi 0) := IntegrableOn.congr_fun (hint.apply_continuousLinearMap (B p)) (fun s _ => h1 s)
        measurableSet_Ioi
  have hint2 := integrableOn_ray (B := B) hf.continuous hC p
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ => Real.exp (-s) * f (p + s • B p))
      (Real.exp (-s) * fderiv ℝ f (p + s • B p) (B p) - Real.exp (-s) * f (p + s • B p)) s := by
    intro s _
    have h2 : HasDerivAt (fun s : ℝ => p + s • B p) (B p) s := by
      simpa using ((hasDerivAt_id s).smul_const (B p)).const_add p
    have h3 := (hf.differentiable one_ne_zero (p + s • B p)).hasFDerivAt.comp_hasDerivAt s h2
    have h4 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    refine (h4.mul h3).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hlim : Tendsto (fun s : ℝ => Real.exp (-s) * f (p + s • B p)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun s : ℝ => Real.exp (-s) * C) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const C
    refine squeeze_zero_norm (fun s => ?_) h5
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le
  have h6 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) hlim
  rw [integral_sub hint1 hint2] at h6
  simp only [neg_zero, Real.exp_zero, one_mul, zero_smul, add_zero, zero_sub] at h6
  simp_rw [h1]
  rw [rayIntegral]
  linarith

end Ray

end RadiativeBounds
