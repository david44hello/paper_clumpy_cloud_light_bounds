-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Sphere.Facts

/-!
# The geodesic derivative in a curved shell

Regularity of the geodesic derivative of a `C¹` function up to the boundary, finiteness of the
redshifted measure, and the divergence identity. In polar coordinates `x = r n` the integral of
the geodesic derivative over the two spheres at fixed `r` is `(1/B) M'(r) + 2 κ(r) M(r)`, with
`M(r) = ∫∫ μ v(r n, Ω)`. With the density `r² B/N²` this is the derivative of `(r/N)² M(r)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

theorem continuous_faceMu : Continuous faceMu := by
  unfold faceMu
  fun_prop

theorem abs_faceMu_le_one (q : S2 × S2) : |faceMu q| ≤ 1 := by
  have h := abs_real_inner_le_norm (q.1 : E3) (q.2 : E3)
  have h1 : ‖(q.1 : E3)‖ = 1 := by simp
  have h2 : ‖(q.2 : E3)‖ = 1 := by simp
  rw [h1, h2] at h
  simpa [faceMu] using h

instance isProbabilityMeasure_sphereFaceProb : IsProbabilityMeasure sphereFaceProb := by
  unfold sphereFaceProb
  infer_instance

/-- A continuous function on the product of two spheres is integrable. -/
theorem integrable_sphereFaceProb_of_continuous {f : S2 × S2 → ℝ} (hf : Continuous f) :
    Integrable f sphereFaceProb :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem Shell.isOpen_region (D : Shell) : IsOpen D.region :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem Shell.measurableSet_openShell (D : Shell) : MeasurableSet D.region :=
  D.isOpen_region.measurableSet

theorem Shell.Rout_pos (D : Shell) : 0 < D.Rout := D.Rin_pos.trans D.Rin_lt_Rout

theorem Shell.volume_region_lt_top (D : Shell) : volume D.region < ∞ := by
  refine lt_of_le_of_lt (measure_mono (fun x hx => ?_))
    (measure_closedBall_lt_top (x := (0 : E3)) (r := D.Rout))
  simpa using hx.2.le

theorem unitVec_smul {r : ℝ} (hr : 0 < r) (n : S2) : unitVec (r • (n : E3)) = n := by
  have h : ‖(n : E3)‖ = 1 := by simp
  rw [unitVec, norm_smul, h, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

theorem norm_smul_sphere {r : ℝ} (hr : 0 < r) (n : S2) : ‖r • (n : E3)‖ = r := by
  have h : ‖(n : E3)‖ = 1 := by simp
  rw [norm_smul, h, mul_one, Real.norm_of_nonneg hr.le]

namespace StaticMetric

variable (G : StaticMetric)

/-- `κ` with the one-sided derivative of `N`. It equals `κ` inside and is continuous up to the
boundary. -/
def kappaW (r : ℝ) : ℝ :=
  (1 / G.B r) * (1 / r - derivWithin G.N (Icc G.Rin G.Rout) r / G.N r)

theorem kappa_eq_kappaW {r : ℝ} (hr : r ∈ Ioo G.Rin G.Rout) : G.kappa r = G.kappaW r := by
  rw [kappa, kappaW, derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]

theorem pos_of_mem {r : ℝ} (hr : r ∈ Icc G.Rin G.Rout) : 0 < r := G.Rin_pos.trans_le hr.1

theorem continuousOn_kappaW : ContinuousOn G.kappaW (Icc G.Rin G.Rout) := by
  have hN := G.contDiffOn_N.continuousOn
  have hB := G.contDiffOn_B.continuousOn
  have hN' : ContinuousOn (derivWithin G.N (Icc G.Rin G.Rout)) (Icc G.Rin G.Rout) :=
    G.contDiffOn_N.continuousOn_derivWithin (uniqueDiffOn_Icc G.Rin_lt_Rout) (by norm_num)
  unfold kappaW
  refine ContinuousOn.mul (continuousOn_const.div hB fun r hr => (G.B_pos r hr).ne') ?_
  exact (continuousOn_const.div continuousOn_id fun r hr => (G.pos_of_mem hr).ne').sub
    (hN'.div hN fun r hr => (G.N_pos r hr).ne')

/-- The closed shell. -/
def closedRegion : Set E3 := {x | ‖x‖ ∈ Icc G.Rin G.Rout}

theorem isCompact_closedRegion : IsCompact G.closedRegion := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm) ?_
  refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := G.Rout)).subset fun x hx => ?_
  simpa using hx.2

theorem region_subset_closedRegion : G.region ⊆ G.closedRegion := fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- The geodesic derivative with `kappaW` in the place of `κ`. -/
def geodesicStreamW (v : E3 × E3 → ℝ) (q : E3 × S2) : ℝ :=
  fderiv ℝ v (q.1, (q.2 : E3))
    ((radialMu q.1 q.2 / G.B ‖q.1‖) • unitVec q.1
        + ((q.2 : E3) - radialMu q.1 q.2 • unitVec q.1),
      (G.kappaW ‖q.1‖ - 1 / ‖q.1‖) • (unitVec q.1 - radialMu q.1 q.2 • (q.2 : E3)))

theorem geodesicStream_eq_geodesicStreamW (v : E3 × E3 → ℝ) {q : E3 × S2}
    (hq : q.1 ∈ G.region) : G.geodesicStream v q = G.geodesicStreamW v q := by
  rw [geodesicStream, geodesicStreamW, G.kappa_eq_kappaW hq]

theorem continuousOn_geodesicStreamW {t : E3 × E3 → ℝ} (ht : ContDiff ℝ 1 t) :
    ContinuousOn (G.geodesicStreamW t) (G.closedRegion ×ˢ univ) := by
  have hnorm : ContinuousOn (fun q : E3 × S2 => ‖q.1‖) (G.closedRegion ×ˢ univ) := by fun_prop
  have hmaps : MapsTo (fun q : E3 × S2 => ‖q.1‖) (G.closedRegion ×ˢ univ) (Icc G.Rin G.Rout) :=
    fun q hq => hq.1
  have hpos : ∀ q ∈ (G.closedRegion ×ˢ univ : Set (E3 × S2)), ‖q.1‖ ≠ 0 :=
    fun q hq => (G.pos_of_mem hq.1).ne'
  have hB : ContinuousOn (fun q : E3 × S2 => G.B ‖q.1‖) (G.closedRegion ×ˢ univ) :=
    G.contDiffOn_B.continuousOn.comp hnorm hmaps
  have hk : ContinuousOn (fun q : E3 × S2 => G.kappaW ‖q.1‖) (G.closedRegion ×ˢ univ) :=
    G.continuousOn_kappaW.comp hnorm hmaps
  have hn : ContinuousOn (fun q : E3 × S2 => unitVec q.1) (G.closedRegion ×ˢ univ) := by
    unfold unitVec
    exact (hnorm.inv₀ hpos).smul continuous_fst.continuousOn
  have hO : ContinuousOn (fun q : E3 × S2 => (q.2 : E3)) (G.closedRegion ×ˢ univ) := by
    fun_prop
  have hmu : ContinuousOn (fun q : E3 × S2 => radialMu q.1 q.2) (G.closedRegion ×ˢ univ) := by
    unfold radialMu
    exact ContinuousOn.inner (𝕜 := ℝ) hn hO
  have hd : ContinuousOn (fun q : E3 × S2 => fderiv ℝ t (q.1, (q.2 : E3)))
      (G.closedRegion ×ˢ univ) := by
    refine ((ht.continuous_fderiv one_ne_zero).comp ?_).continuousOn
    fun_prop
  unfold geodesicStreamW
  refine hd.clm_apply (ContinuousOn.prodMk ?_ ?_)
  · exact ((hmu.div hB fun q hq => (G.B_pos _ hq.1).ne').smul hn).add (hO.sub (hmu.smul hn))
  · exact (hk.sub (continuousOn_const.div hnorm hpos)).smul (hn.sub (hmu.smul hO))

theorem exists_bound_geodesicStream {t : E3 × E3 → ℝ} (ht : ContDiff ℝ 1 t) :
    ∃ C : ℝ, ∀ q : E3 × S2, q.1 ∈ G.region → |G.geodesicStream t q| ≤ C := by
  obtain ⟨C, hC⟩ := (G.isCompact_closedRegion.prod (isCompact_univ (X := S2)))
    |>.exists_bound_of_continuousOn (G.continuousOn_geodesicStreamW ht)
  refine ⟨C, fun q hq => ?_⟩
  rw [G.geodesicStream_eq_geodesicStreamW t hq]
  exact hC q ⟨G.region_subset_closedRegion hq, mem_univ _⟩

theorem exists_bound_core {t : E3 × E3 → ℝ} (ht : Continuous t) :
    ∃ C : ℝ, ∀ x : E3, ‖x‖ ≤ G.Rout → ∀ Ω : S2, |t (x, (Ω : E3))| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E3) G.Rout).prod (isCompact_univ (X := S2)))
    |>.exists_bound_of_continuousOn (f := fun q : E3 × S2 => t (q.1, (q.2 : E3)))
      (by fun_prop)
  exact ⟨C, fun x hx Ω => hC (x, Ω) ⟨by simpa using hx, mem_univ _⟩⟩

/-! ### The redshifted measure -/

theorem continuousOn_density :
    ContinuousOn (fun x : E3 => G.B ‖x‖ / G.N ‖x‖ ^ 2) G.closedRegion := by
  have hmaps : MapsTo (fun x : E3 => ‖x‖) G.closedRegion (Icc G.Rin G.Rout) := fun x hx => hx
  refine (G.contDiffOn_B.continuousOn.comp continuous_norm.continuousOn hmaps).div
    ((G.contDiffOn_N.continuousOn.comp continuous_norm.continuousOn hmaps).pow 2) fun x hx => ?_
  exact (pow_pos (G.N_pos _ hx) 2).ne'

theorem aemeasurable_density :
    AEMeasurable (fun x : E3 => ENNReal.ofReal (G.B ‖x‖ / G.N ‖x‖ ^ 2))
      (volume.restrict G.region) :=
  ((G.continuousOn_density.mono G.region_subset_closedRegion).aemeasurable
    G.measurableSet_openShell).ennreal_ofReal

theorem ae_mem_region : ∀ᵐ x ∂G.posMeasure, x ∈ G.region :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem G.measurableSet_openShell)

theorem isFiniteMeasure_posMeasure_aux : IsFiniteMeasure G.posMeasure := by
  obtain ⟨C, hC⟩ := G.isCompact_closedRegion.exists_bound_of_continuousOn G.continuousOn_density
  refine ⟨?_⟩
  rw [posMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ x in G.region, ENNReal.ofReal (G.B ‖x‖ / G.N ‖x‖ ^ 2)
      ≤ ∫⁻ _ in G.region, ENNReal.ofReal C := by
        refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
        exact (le_abs_self _).trans (hC x (G.region_subset_closedRegion hx))
    _ = ENNReal.ofReal C * volume G.region := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.volume_region_lt_top

theorem ae_phase_mem_region : ∀ᵐ q ∂G.phase, q.1 ∈ G.region := by
  have := G.isFiniteMeasure_posMeasure_aux
  exact Measure.quasiMeasurePreserving_fst.ae G.ae_mem_region

theorem isFiniteMeasure_phase : IsFiniteMeasure G.phase := by
  have := G.isFiniteMeasure_posMeasure_aux
  unfold phase
  infer_instance

theorem aestronglyMeasurable_geodesicStream {t : E3 × E3 → ℝ} (ht : ContDiff ℝ 1 t) :
    AEStronglyMeasurable (G.geodesicStream t) G.phase := by
  have hset : MeasurableSet (G.region ×ˢ univ : Set (E3 × S2)) :=
    G.measurableSet_openShell.prod MeasurableSet.univ
  have hres : G.phase.restrict (G.region ×ˢ univ) = G.phase :=
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [G.ae_phase_mem_region] with q hq using ⟨hq, mem_univ _⟩)
  have h1 : ContinuousOn (G.geodesicStream t) (G.region ×ˢ univ) :=
    ((G.continuousOn_geodesicStreamW ht).mono
      (prod_mono G.region_subset_closedRegion subset_rfl)).congr
        fun q hq => G.geodesicStream_eq_geodesicStreamW t hq.1
  rw [← hres]
  exact h1.aestronglyMeasurable hset

theorem integrable_geodesicStream {t : E3 × E3 → ℝ} (ht : ContDiff ℝ 1 t) :
    Integrable (G.geodesicStream t) G.phase := by
  have := G.isFiniteMeasure_phase
  obtain ⟨C, hC⟩ := G.exists_bound_geodesicStream ht
  refine Integrable.of_bound (G.aestronglyMeasurable_geodesicStream ht) C ?_
  filter_upwards [G.ae_phase_mem_region] with q hq using hC q hq

end StaticMetric

/-! ### The two spheres at fixed radius -/

/-- `M(r) = ∫∫ μ v(r n, Ω)`. -/
def shellFlux (t : E3 × E3 → ℝ) (r : ℝ) : ℝ :=
  ∫ q, faceMu q * t (r • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb

/-- `∫∫ μ ∂_r v(r n, Ω)`. -/
def shellFluxDeriv (t : E3 × E3 → ℝ) (r : ℝ) : ℝ :=
  ∫ q, faceMu q * fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.1 : E3), 0) ∂sphereFaceProb

section Flux

variable {t : E3 × E3 → ℝ}

theorem continuous_fderiv_shell (ht : ContDiff ℝ 1 t) {Z : Type*} [TopologicalSpace Z]
    {x y a b : Z → E3} (hx : Continuous x) (hy : Continuous y) (ha : Continuous a)
    (hb : Continuous b) : Continuous fun z => fderiv ℝ t (x z, y z) (a z, b z) :=
  ((ht.continuous_fderiv one_ne_zero).comp (hx.prodMk hy)).clm_apply (ha.prodMk hb)

theorem hasDerivAt_shellFlux (ht : ContDiff ℝ 1 t) (r : ℝ) :
    HasDerivAt (shellFlux t) (shellFluxDeriv t r) r := by
  have hcont : Continuous fun p : ℝ × (S2 × S2) =>
      faceMu p.2 * fderiv ℝ t (p.1 • (p.2.1 : E3), (p.2.2 : E3)) ((p.2.1 : E3), 0) :=
    (continuous_faceMu.comp continuous_snd).mul
      (continuous_fderiv_shell ht (by fun_prop) (by fun_prop) (by fun_prop) continuous_const)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod (isCompact_univ (X := S2 × S2)))
    |>.exists_bound_of_continuousOn hcont.continuousOn
  have htc := ht.continuous
  have hμ := continuous_faceMu
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphereFaceProb)
    (F := fun s q => faceMu q * t (s • (q.1 : E3), (q.2 : E3)))
    (F' := fun s q => faceMu q * fderiv ℝ t (s • (q.1 : E3), (q.2 : E3)) ((q.1 : E3), 0))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds r one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s =>
      (hμ.mul (htc.comp (by fun_prop))).aestronglyMeasurable
  · exact integrable_sphereFaceProb_of_continuous (hμ.mul (htc.comp (by fun_prop)))
  · exact (hcont.comp (Continuous.prodMk_right r)).aestronglyMeasurable
  · exact Eventually.of_forall fun q s hs => hC (s, q) ⟨hs, mem_univ _⟩
  · exact integrable_const C
  · refine Eventually.of_forall fun q s _ => HasDerivAt.const_mul _ ?_
    have h1 : HasDerivAt (fun s : ℝ => (s • (q.1 : E3), (q.2 : E3))) ((q.1 : E3), 0) s := by
      have := (hasDerivAt_id s).smul_const (q.1 : E3)
      simp only [id_eq, one_smul] at this
      exact this.prodMk (hasDerivAt_const s (q.2 : E3))
    exact ((ht.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s h1

theorem continuous_shellFlux (ht : ContDiff ℝ 1 t) : Continuous (shellFlux t) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_shellFlux ht r).continuousAt

theorem continuous_shellFluxDeriv (ht : ContDiff ℝ 1 t) : Continuous (shellFluxDeriv t) := by
  have hcont : Continuous fun p : ℝ × (S2 × S2) =>
      faceMu p.2 * fderiv ℝ t (p.1 • (p.2.1 : E3), (p.2.2 : E3)) ((p.2.1 : E3), 0) :=
    (continuous_faceMu.comp continuous_snd).mul
      (continuous_fderiv_shell ht (by fun_prop) (by fun_prop) (by fun_prop) continuous_const)
  have h := continuousOn_integral_of_compact_support (μ := sphereFaceProb)
    (f := fun (r : ℝ) (q : S2 × S2) =>
      faceMu q * fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.1 : E3), 0))
    (s := univ) (k := univ) isCompact_univ hcont.continuousOn
    (fun p x _ hx => absurd (mem_univ x) hx)
  exact continuousOn_univ.1 h

/-- Integration by parts in the direction, at fixed position. -/
theorem integral_fderiv_direction (ht : ContDiff ℝ 1 t) (x : E3) (n : S2) :
    ∫ Ω : S2, fderiv ℝ t (x, (Ω : E3)) (0, (n : E3) - faceMu (n, Ω) • (Ω : E3)) ∂sphereProb =
      2 * ∫ Ω : S2, faceMu (n, Ω) * t (x, (Ω : E3)) ∂sphereProb := by
  have hf : ContDiff ℝ 1 fun y : E3 => t (x, y) := ht.comp (contDiff_const.prodMk contDiff_id)
  have key := integral_fderiv_tangent_sphereProb hf (n : E3)
  simp only [faceMu]
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun Ω => ?_)
  have h1 : HasFDerivAt (fun y : E3 => (x, y)) (ContinuousLinearMap.inr ℝ E3 E3) (Ω : E3) :=
    hasFDerivAt_prodMk_right x (Ω : E3)
  have h2 := ((ht.differentiable one_ne_zero (x, (Ω : E3))).hasFDerivAt).comp (Ω : E3) h1
  have h3 : fderiv ℝ (fun y : E3 => t (x, y)) (Ω : E3) =
      (fderiv ℝ t (x, (Ω : E3))).comp (ContinuousLinearMap.inr ℝ E3 E3) := h2.fderiv
  simp [h3]

/-- Integration by parts in the angular position, at fixed direction. -/
theorem integral_fderiv_position (ht : ContDiff ℝ 1 t) {r : ℝ} (hr : 0 < r) (Ω : S2) :
    ∫ n : S2, fderiv ℝ t (r • (n : E3), (Ω : E3))
        ((Ω : E3) - faceMu (n, Ω) • (n : E3), 0) ∂sphereProb =
      1 / r * (2 * ∫ n : S2, faceMu (n, Ω) * t (r • (n : E3), (Ω : E3)) ∂sphereProb) := by
  have hf : ContDiff ℝ 1 fun y : E3 => t (r • y, (Ω : E3)) :=
    ht.comp ((contDiff_id.const_smul r).prodMk contDiff_const)
  have key := integral_fderiv_tangent_sphereProb hf (Ω : E3)
  have e1 : ∀ n : S2, faceMu (n, Ω) = ⟪(Ω : E3), (n : E3)⟫ := fun n => real_inner_comm _ _
  simp only [e1]
  rw [← key, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  have h1 : HasFDerivAt (fun y : E3 => (r • y, (Ω : E3)))
      ((r • ContinuousLinearMap.id ℝ E3).prod 0) (n : E3) :=
    ((hasFDerivAt_id (n : E3)).const_smul r).prodMk (hasFDerivAt_const (Ω : E3) (n : E3))
  have h2 := ((ht.differentiable one_ne_zero (r • (n : E3), (Ω : E3))).hasFDerivAt).comp
    (n : E3) h1
  have h3 : fderiv ℝ (fun y : E3 => t (r • y, (Ω : E3))) (n : E3) =
      (fderiv ℝ t (r • (n : E3), (Ω : E3))).comp
        ((r • ContinuousLinearMap.id ℝ E3).prod 0) := h2.fderiv
  have h4 : ∀ w : E3, ((r • w, (0 : E3)) : E3 × E3) = r • ((w, 0) : E3 × E3) := by
    intro w; simp
  have h5 : ∀ w : E3, fderiv ℝ (fun y : E3 => t (r • y, (Ω : E3))) (n : E3) w =
      r * fderiv ℝ t (r • (n : E3), (Ω : E3)) (w, 0) := by
    intro w
    rw [h3, ← smul_eq_mul, ← map_smul, ← h4]
    rfl
  simp only [h5]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hr.ne', one_mul]

end Flux

namespace StaticMetric

variable (G : StaticMetric) {t : E3 × E3 → ℝ}

/-- The geodesic derivative in polar coordinates. -/
theorem geodesicStream_polar (t : E3 × E3 → ℝ) {r : ℝ} (hr : 0 < r) (q : S2 × S2) :
    G.geodesicStream t (r • (q.1 : E3), q.2) =
      1 / G.B r * (faceMu q * fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.1 : E3), 0))
        + fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.2 : E3) - faceMu q • (q.1 : E3), 0)
        + (G.kappa r - 1 / r) *
          fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) (0, (q.1 : E3) - faceMu q • (q.2 : E3)) := by
  have h1 : radialMu (r • (q.1 : E3)) q.2 = faceMu q := by
    rw [radialMu, unitVec_smul hr, faceMu]
  have h2 : ∀ (a b : ℝ) (u v w : E3), ((a • u + v, b • w) : E3 × E3) =
      a • ((u, 0) : E3 × E3) + ((v, 0) : E3 × E3) + b • ((0, w) : E3 × E3) := by
    intro a b u v w; simp
  simp only [geodesicStream, h1, unitVec_smul hr, norm_smul_sphere hr]
  rw [h2, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The integral of the geodesic derivative over the two spheres at fixed radius. -/
theorem integral_geodesicStream_sphere (ht : ContDiff ℝ 1 t) {r : ℝ} (hr : 0 < r) :
    ∫ n : S2, ∫ Ω : S2, G.geodesicStream t (r • (n : E3), Ω) ∂sphereProb ∂sphereProb =
      1 / G.B r * shellFluxDeriv t r + 2 * G.kappa r * shellFlux t r := by
  have hμ := continuous_faceMu
  have htc := ht.continuous
  have c1 : Continuous fun q : S2 × S2 =>
      faceMu q * fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.1 : E3), 0) :=
    hμ.mul (continuous_fderiv_shell ht (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have c2 : Continuous fun q : S2 × S2 =>
      fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.2 : E3) - faceMu q • (q.1 : E3), 0) :=
    continuous_fderiv_shell ht (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c3 : Continuous fun q : S2 × S2 =>
      fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) (0, (q.1 : E3) - faceMu q • (q.2 : E3)) :=
    continuous_fderiv_shell ht (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c4 : Continuous fun q : S2 × S2 => faceMu q * t (r • (q.1 : E3), (q.2 : E3)) :=
    hμ.mul (htc.comp (by fun_prop))
  have i1 := integrable_sphereFaceProb_of_continuous c1
  have i2 := integrable_sphereFaceProb_of_continuous c2
  have i3 := integrable_sphereFaceProb_of_continuous c3
  have i4 := integrable_sphereFaceProb_of_continuous c4
  have hall : Integrable (fun q : S2 × S2 => G.geodesicStream t (r • (q.1 : E3), q.2))
      sphereFaceProb := by
    simp only [G.geodesicStream_polar t hr]
    exact ((i1.const_mul _).add i2).add (i3.const_mul _)
  have e2 : ∫ q : S2 × S2,
      fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.2 : E3) - faceMu q • (q.1 : E3), 0)
        ∂sphereFaceProb = 1 / r * (2 * shellFlux t r) := by
    rw [shellFlux, sphereFaceProb, integral_prod_symm _ i2, integral_prod_symm _ i4,
      ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun Ω => integral_fderiv_position ht hr Ω)
  have e3 : ∫ q : S2 × S2,
      fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) (0, (q.1 : E3) - faceMu q • (q.2 : E3))
        ∂sphereFaceProb = 2 * shellFlux t r := by
    rw [shellFlux, sphereFaceProb, integral_prod _ i3, integral_prod _ i4, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun n =>
      integral_fderiv_direction ht (r • (n : E3)) n)
  have e0 : ∫ n : S2, ∫ Ω : S2, G.geodesicStream t (r • (n : E3), Ω) ∂sphereProb ∂sphereProb =
      ∫ q : S2 × S2, G.geodesicStream t (r • (q.1 : E3), q.2) ∂sphereFaceProb :=
    (integral_prod _ hall).symm
  rw [e0]
  simp only [G.geodesicStream_polar t hr]
  have i12 : Integrable (fun q : S2 × S2 =>
      1 / G.B r * (faceMu q * fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.1 : E3), 0))
        + fderiv ℝ t (r • (q.1 : E3), (q.2 : E3)) ((q.2 : E3) - faceMu q • (q.1 : E3), 0))
      sphereFaceProb := (i1.const_mul _).add i2
  rw [integral_add i12 (i3.const_mul _), integral_add (i1.const_mul _) i2,
    integral_const_mul, integral_const_mul, e2, e3, shellFluxDeriv]
  ring

/-! ### The divergence identity -/

theorem hasDerivAt_N {r : ℝ} (hr : r ∈ Ioo G.Rin G.Rout) : HasDerivAt G.N (deriv G.N r) r :=
  ((G.contDiffOn_N.contDiffAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt (by norm_num)).hasDerivAt

/-- `(b²)' = 2 b² B κ`. -/
theorem hasDerivAt_b_sq {r : ℝ} (hr : r ∈ Ioo G.Rin G.Rout) :
    HasDerivAt (fun s => G.b s ^ 2) (r ^ 2 * (G.B r / G.N r ^ 2) * (2 * G.kappa r)) r := by
  have hr' : r ∈ Icc G.Rin G.Rout := Ioo_subset_Icc_self hr
  have hN := (G.N_pos r hr').ne'
  have hB := (G.B_pos r hr').ne'
  have hr0 := (G.pos_of_mem hr').ne'
  have h := ((hasDerivAt_id r).div (G.hasDerivAt_N hr) hN).pow 2
  refine h.congr_deriv ?_
  simp only [kappa, id_eq, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

theorem continuousOn_b : ContinuousOn G.b (Icc G.Rin G.Rout) :=
  continuousOn_id.div G.contDiffOn_N.continuousOn fun r hr => (G.N_pos r hr).ne'

theorem integral_geodesicStream_aux (ht : ContDiff ℝ 1 t) :
    ∫ q, G.geodesicStream t q ∂G.phase =
      4 * Real.pi * (G.bout ^ 2 * shellFlux t G.Rout - G.bin ^ 2 * shellFlux t G.Rin) := by
  have hfin := G.isFiniteMeasure_posMeasure_aux
  have hint := G.integrable_geodesicStream ht
  have hlt : ∀ᵐ x ∂(volume.restrict G.region),
      ENNReal.ofReal (G.B ‖x‖ / G.N ‖x‖ ^ 2) < ∞ :=
    Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  set F : E3 → ℝ := fun x => ∫ Ω, G.geodesicStream t (x, Ω) ∂sphereProb with hF
  have hFint : Integrable F G.posMeasure := hint.integral_prod_left
  have hnn : ∀ x ∈ G.region, 0 ≤ G.B ‖x‖ / G.N ‖x‖ ^ 2 := fun x hx =>
    div_nonneg (G.B_pos _ (G.region_subset_closedRegion hx)).le (sq_nonneg _)
  have hcongr : (fun x => (ENNReal.ofReal (G.B ‖x‖ / G.N ‖x‖ ^ 2)).toReal • F x)
      =ᵐ[volume.restrict G.region] fun x => G.B ‖x‖ / G.N ‖x‖ ^ 2 * F x := by
    filter_upwards [ae_restrict_mem G.measurableSet_openShell] with x hx
    rw [ENNReal.toReal_ofReal (hnn x hx), smul_eq_mul]
  have hFon : IntegrableOn (fun x => G.B ‖x‖ / G.N ‖x‖ ^ 2 * F x) G.region := by
    have h := (integrable_withDensity_iff_integrable_smul₀' G.aemeasurable_density hlt).1 hFint
    exact h.congr hcongr
  -- the derivative of `b² M`
  set D : ℝ → ℝ := fun r =>
    r ^ 2 * (G.B r / G.N r ^ 2) * (2 * G.kappa r) * shellFlux t r
      + G.b r ^ 2 * shellFluxDeriv t r with hD
  have hderiv : ∀ r ∈ Ioo G.Rin G.Rout,
      HasDerivAt (fun s => G.b s ^ 2 * shellFlux t s) (D r) r := fun r hr =>
    (G.hasDerivAt_b_sq hr).mul (hasDerivAt_shellFlux ht r)
  have hDint : IntervalIntegrable D volume G.Rin G.Rout := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le G.Rin_lt_Rout.le]
    have hc : ContinuousOn (fun r =>
        r ^ 2 * (G.B r / G.N r ^ 2) * (2 * G.kappaW r) * shellFlux t r
          + G.b r ^ 2 * shellFluxDeriv t r) (Icc G.Rin G.Rout) := by
      have hN2 : ContinuousOn (fun r => G.B r / G.N r ^ 2) (Icc G.Rin G.Rout) :=
        G.contDiffOn_B.continuousOn.div (G.contDiffOn_N.continuousOn.pow 2) fun r hr =>
          (pow_pos (G.N_pos r hr) 2).ne'
      exact ((((continuousOn_id.pow 2).mul hN2).mul
        (continuousOn_const.mul G.continuousOn_kappaW)).mul
          (continuous_shellFlux ht).continuousOn).add
        ((G.continuousOn_b.pow 2).mul (continuous_shellFluxDeriv ht).continuousOn)
    refine ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun (fun r hr => ?_)
      measurableSet_Ioo
    simp only [hD, G.kappa_eq_kappaW hr]
  have hftc : ∫ r in G.Rin..G.Rout, D r =
      G.bout ^ 2 * shellFlux t G.Rout - G.bin ^ 2 * shellFlux t G.Rin :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le G.Rin_lt_Rout.le
      ((G.continuousOn_b.pow 2).mul (continuous_shellFlux ht).continuousOn) hderiv hDint
  calc ∫ q, G.geodesicStream t q ∂G.phase = ∫ x, F x ∂G.posMeasure := integral_prod _ hint
    _ = ∫ x in G.region, (ENNReal.ofReal (G.B ‖x‖ / G.N ‖x‖ ^ 2)).toReal • F x :=
        integral_withDensity_eq_integral_toReal_smul₀ G.aemeasurable_density hlt F
    _ = ∫ x in G.region, G.B ‖x‖ / G.N ‖x‖ ^ 2 * F x := integral_congr_ae hcongr
    _ = 4 * Real.pi * ∫ r in Ioo G.Rin G.Rout, r ^ 2 * ∫ n : S2,
          G.B ‖r • (n : E3)‖ / G.N ‖r • (n : E3)‖ ^ 2 * F (r • (n : E3)) ∂sphereProb :=
        integral_shell_polar G.Rin_pos.le hFon
    _ = 4 * Real.pi * ∫ r in Ioo G.Rin G.Rout, D r := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hr' : r ∈ Icc G.Rin G.Rout := Ioo_subset_Icc_self hr
        have hr0 := G.pos_of_mem hr'
        have hN := (G.N_pos r hr').ne'
        have hB := (G.B_pos r hr').ne'
        simp only [norm_smul_sphere hr0]
        rw [integral_const_mul, hF, G.integral_geodesicStream_sphere ht hr0]
        simp only [hD, b]
        field_simp
        ring
    _ = 4 * Real.pi * ∫ r in G.Rin..G.Rout, D r := by
        rw [intervalIntegral.integral_of_le G.Rin_lt_Rout.le, integral_Ioc_eq_integral_Ioo]
    _ = _ := by rw [hftc]

end StaticMetric

end RadiativeBounds
