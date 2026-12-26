-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellTrial
public import RadiativeBounds.Transport.ShellPolar

/-!
# Lipschitz functions of the radius in the transport space

A primitive `a + ∫ g` of a bounded measurable function `g` of the radius belongs to the transport
space of a shell, with the geodesic derivative `(μ/B) g(r)`. For continuous `g` this is a core
function. The general case follows, because Green's identity is continuous in the `L¹` norm of `g`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds.StaticMetric

variable (G : StaticMetric)

/-- A continuous function on the closed interval has a bounded continuous extension. -/
theorem exists_continuous_bounded_eqOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc G.Rin G.Rout)) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∃ C, ∀ r, |F r| ≤ C) ∧ EqOn F f (Icc G.Rin G.Rout) := by
  have hle := G.Rin_lt_Rout.le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨IccExtend hle ((Icc G.Rin G.Rout).domRestrict f), hf.domRestrict.Icc_extend' (h := hle),
    ⟨C, fun r => ?_⟩, fun r hr => ?_⟩
  · exact hC _ (projIcc G.Rin G.Rout hle r).2
  · rw [IccExtend_of_mem _ _ hr, domRestrict_apply]

theorem integrable_of_bounded_measurable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {f : Z → ℝ} (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ᵐ z ∂μ, |f z| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf C hC

/-- The defect in Green's identity is controlled by the `L¹` norm of the radial derivative. -/
theorem radial_defect_le {t : E3 × E3 → ℝ} (ht : ContDiff ℝ 1 t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ r, |h r| ≤ C) →
      |∫ q, ((∫ s in G.Rin..‖q.1‖, h s) * G.geodesicStream t q
          + radialMu q.1 q.2 / G.B ‖q.1‖ * h ‖q.1‖ * t (q.1, (q.2 : E3))) ∂G.phase
        - 4 * Real.pi * G.bout ^ 2 * ∫ q, faceMu q * (∫ s in G.Rin..G.Rout, h s) *
            t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb| ≤
        K * ∫ r in Ioo G.Rin G.Rout, |h r| := by
  have hfin := G.isFiniteMeasure_posMeasure
  have hPfin : IsFiniteMeasure G.phase := G.isFiniteMeasure_phase
  obtain ⟨C₁, hC₁⟩ := G.exists_bound_core ht.continuous
  obtain ⟨C₂, hC₂⟩ := G.exists_bound_geodesicStream ht
  have hdB : ContinuousOn (fun r => G.polarDensity r / G.B r) (Icc G.Rin G.Rout) :=
    G.continuousOn_polarDensity.div G.contDiffOn_B.continuousOn fun r hr => (G.B_pos r hr).ne'
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hdB
  obtain ⟨n₀, -, -⟩ := exists_inner_eq (t := 0) (by norm_num)
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 (by simpa using G.Rout_pos.le) n₀)
  have hC₃0 : 0 ≤ C₃ := (norm_nonneg _).trans (hC₃ G.Rin (left_mem_Icc.2 G.Rin_lt_Rout.le))
  refine ⟨|C₂| * G.phase.real univ + C₁ * C₃ + 4 * Real.pi * G.bout ^ 2 * C₁, by positivity,
    fun h hm ⟨C, hC⟩ => ?_⟩
  set n := ∫ r in Ioo G.Rin G.Rout, |h r| with hn
  have hn0 : 0 ≤ n := integral_nonneg fun r => abs_nonneg _
  have hhi : ∀ a b, IntervalIntegrable h volume a b := fun a b =>
    ⟨integrable_of_bounded_measurable hm.aestronglyMeasurable (Eventually.of_forall hC),
      integrable_of_bounded_measurable hm.aestronglyMeasurable (Eventually.of_forall hC)⟩
  have hprim : ∀ r ∈ Icc G.Rin G.Rout, |∫ s in G.Rin..r, h s| ≤ n := by
    intro r hr
    refine (intervalIntegral.abs_integral_le_integral_abs hr.1).trans ?_
    rw [intervalIntegral.integral_of_le hr.1, hn, ← integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set (hhi G.Rin G.Rout).abs.1
      (Eventually.of_forall fun r => abs_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hr.2))
  have hHc : Continuous fun r => ∫ s in G.Rin..r, h s := intervalIntegral.continuous_primitive hhi _
  have hreg := G.ae_phase_mem_region
  have hBm : AEStronglyMeasurable (fun q : E3 × S2 => (G.B ‖q.1‖)⁻¹) G.phase :=
    (G.aestronglyMeasurable_radial (φ := fun r => (G.B r)⁻¹)
      (G.contDiffOn_B.continuousOn.inv₀ fun r hr => (G.B_pos r hr).ne')).comp_fst
  have hBc : ContinuousOn (fun r => (G.B r)⁻¹) (Icc G.Rin G.Rout) :=
    G.contDiffOn_B.continuousOn.inv₀ fun r hr => (G.B_pos r hr).ne'
  obtain ⟨C₄, hC₄⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hhm : Measurable fun q : E3 × S2 => h ‖q.1‖ :=
    hm.comp (measurable_norm.comp measurable_fst)
  have htm : AEStronglyMeasurable (fun q : E3 × S2 => t (q.1, (q.2 : E3))) G.phase :=
    (ht.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hμ1 : ∀ q : E3 × S2, |radialMu q.1 q.2| ≤ 1 := fun q =>
    (sq_le_one_iff_abs_le_one _).1 (radialMu_sq_le_one q.1 q.2)
  -- the first term
  have b1 : ∀ᵐ q ∂G.phase, ‖(∫ s in G.Rin..‖q.1‖, h s) * G.geodesicStream t q‖ ≤ n * |C₂| := by
    filter_upwards [hreg] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hprim _ (G.region_subset_closedRegion hq))
      ((hC₂ q hq).trans (le_abs_self _)) (abs_nonneg _) hn0
  have i1 : Integrable (fun q : E3 × S2 => (∫ s in G.Rin..‖q.1‖, h s) * G.geodesicStream t q)
      G.phase := by
    refine Integrable.of_bound ?_ _ b1
    exact ((hHc.comp (by fun_prop : Continuous fun q : E3 × S2 => ‖q.1‖)).aestronglyMeasurable).mul
      (G.aestronglyMeasurable_geodesicStream ht)
  have e1 := norm_integral_le_of_norm_le_const b1
  -- the second term
  have p2 : ∀ᵐ q ∂G.phase, ‖radialMu q.1 q.2 / G.B ‖q.1‖ * h ‖q.1‖ * t (q.1, (q.2 : E3))‖ ≤
      C₁ * (|h ‖q.1‖| / G.B ‖q.1‖) := by
    filter_upwards [hreg] with q hq
    have hB := G.B_pos _ (G.region_subset_closedRegion hq)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hB]
    calc |radialMu q.1 q.2| / G.B ‖q.1‖ * |h ‖q.1‖| * |t (q.1, (q.2 : E3))|
        ≤ 1 / G.B ‖q.1‖ * |h ‖q.1‖| * C₁ := by
          gcongr
          · exact hμ1 q
          · exact hC₁ q.1 hq.2.le q.2
      _ = _ := by ring
  have j2 : Integrable (fun x : E3 => |h ‖x‖| / G.B ‖x‖) G.posMeasure := by
    refine integrable_of_bounded_measurable (C := C * C₄) ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (hm.comp measurable_norm).abs.aestronglyMeasurable.mul (G.aestronglyMeasurable_radial hBc)
    · filter_upwards [G.ae_mem_region] with x hx
      rw [div_eq_mul_inv, abs_mul, abs_abs]
      exact mul_le_mul (hC _) (hC₄ _ (G.region_subset_closedRegion hx)) (abs_nonneg _)
        ((abs_nonneg _).trans (hC 0))
  have j2' : Integrable (fun q : E3 × S2 => C₁ * (|h ‖q.1‖| / G.B ‖q.1‖)) G.phase :=
    (j2.comp_fst sphereProb).const_mul _
  have i2 : Integrable (fun q : E3 × S2 =>
      radialMu q.1 q.2 / G.B ‖q.1‖ * h ‖q.1‖ * t (q.1, (q.2 : E3))) G.phase := by
    refine j2'.mono' ?_ p2
    simp only [div_eq_mul_inv]
    exact ((measurable_radialMu.aestronglyMeasurable.mul hBm).mul hhm.aestronglyMeasurable).mul htm
  have e2 : ‖∫ q, radialMu q.1 q.2 / G.B ‖q.1‖ * h ‖q.1‖ * t (q.1, (q.2 : E3)) ∂G.phase‖ ≤
      C₁ * C₃ * n := by
    refine (norm_integral_le_of_norm_le j2' p2).trans ?_
    rw [integral_const_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁0
    have e3 : ∫ q : E3 × S2, |h ‖q.1‖| / G.B ‖q.1‖ ∂G.phase =
        ∫ x : E3, |h ‖x‖| / G.B ‖x‖ ∂G.posMeasure := by
      rw [phase, integral_fun_fst (f := fun x : E3 => |h ‖x‖| / G.B ‖x‖)]
      simp
    have hhn : IntegrableOn (fun r => |h r|) (Ioo G.Rin G.Rout) :=
      ((hhi G.Rin G.Rout).abs.1).mono_set Ioo_subset_Ioc_self
    rw [e3, G.integral_posMeasure_radial (φ := fun r => |h r| / G.B r) j2, hn, ← integral_const_mul]
    refine setIntegral_mono_on ?_ (hhn.const_mul _) measurableSet_Ioo fun r hr => ?_
    · have k1 : IntegrableOn (fun r => (G.polarDensity r / G.B r) * |h r|) (Ioo G.Rin G.Rout) := by
        refine Integrable.bdd_mul (c := C₃) hhn
          ((hdB.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact hC₃ r (Ioo_subset_Icc_self hr)
      exact k1.congr (Eventually.of_forall fun r => by simp only; ring)
    · have k2 := (le_abs_self _).trans (hC₃ r (Ioo_subset_Icc_self hr))
      calc G.polarDensity r * (|h r| / G.B r) = G.polarDensity r / G.B r * |h r| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right k2 (abs_nonneg _)
  -- the boundary term
  have e4 : ‖∫ q, faceMu q * (∫ s in G.Rin..G.Rout, h s) *
      t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb‖ ≤ n * C₁ := by
    have b3 : ∀ᵐ q ∂sphereFaceProb, ‖faceMu q * (∫ s in G.Rin..G.Rout, h s) *
        t (G.Rout • (q.1 : E3), (q.2 : E3))‖ ≤ n * C₁ := by
      refine Eventually.of_forall fun q => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul ?_ (hC₁ _ (norm_smul_sphere G.Rout_pos q.1).le q.2) (abs_nonneg _) hn0
      calc |faceMu q| * |∫ s in G.Rin..G.Rout, h s| ≤ 1 * n :=
            mul_le_mul (abs_faceMu_le_one q) (hprim _ (right_mem_Icc.2 G.Rin_lt_Rout.le))
              (abs_nonneg _) zero_le_one
        _ = n := one_mul n
    simpa using norm_integral_le_of_norm_le_const b3
  rw [integral_add i1 i2]
  rw [Real.norm_eq_abs] at e1 e2 e4
  have e5 : |4 * Real.pi * G.bout ^ 2 * ∫ q, faceMu q * (∫ s in G.Rin..G.Rout, h s) *
      t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb| ≤ 4 * Real.pi * G.bout ^ 2 * (n * C₁) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left e4 (by positivity)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e5).trans (le_of_eq ?_)
  ring

/-- A primitive of a bounded measurable function of the radius belongs to the transport space. -/
theorem W_primitive {g : ℝ → ℝ} (hgm : Measurable g) (hgb : ∃ C, ∀ r, |g r| ≤ C) (a : ℝ) :
    G.data.W (fun q => a + ∫ s in G.Rin..‖q.1‖, g s)
      (fun q => radialMu q.1 q.2 / G.B ‖q.1‖ * g ‖q.1‖) (fun _ => a)
      (fun _ => a + ∫ s in G.Rin..G.Rout, g s) := by
  have hfin := G.isFiniteMeasure_posMeasure
  have hPfin : IsFiniteMeasure G.data.P := G.isFiniteMeasure_phase
  have hFfin := G.valid.isFiniteMeasure_face
  obtain ⟨C, hC⟩ := hgb
  have hgi : ∀ c d, IntervalIntegrable g volume c d := fun c d =>
    ⟨integrable_of_bounded_measurable hgm.aestronglyMeasurable (Eventually.of_forall hC),
      integrable_of_bounded_measurable hgm.aestronglyMeasurable (Eventually.of_forall hC)⟩
  have hBc : ContinuousOn (fun r => (G.B r)⁻¹) (Icc G.Rin G.Rout) :=
    G.contDiffOn_B.continuousOn.inv₀ fun r hr => (G.B_pos r hr).ne'
  obtain ⟨C₄, hC₄⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hHc : Continuous fun r => a + ∫ s in G.Rin..r, g s :=
    continuous_const.add (intervalIntegral.continuous_primitive hgi _)
  have m1 : MemLp (fun q : E3 × S2 => a + ∫ s in G.Rin..‖q.1‖, g s) 2 G.data.P :=
    (G.memLp_radial hHc.continuousOn 2).comp_fst sphereProb
  have m2 : MemLp (fun q : E3 × S2 => radialMu q.1 q.2 / G.B ‖q.1‖ * g ‖q.1‖) 2 G.data.P := by
    refine MemLp.of_bound ?_ (1 * C₄ * C) ?_
    · simp only [div_eq_mul_inv]
      exact (measurable_radialMu.aestronglyMeasurable.mul
        (G.aestronglyMeasurable_radial hBc).comp_fst).mul
          (hgm.comp (measurable_norm.comp measurable_fst)).aestronglyMeasurable
    · filter_upwards [G.ae_region] with q hq
      have h1 := (sq_le_one_iff_abs_le_one _).1 (radialMu_sq_le_one q.1 q.2)
      have h2 := hC₄ _ (G.region_subset_closedRegion hq)
      rw [Real.norm_eq_abs] at h2 ⊢
      rw [abs_mul, div_eq_mul_inv, abs_mul]
      have h3 : 0 ≤ C₄ := (abs_nonneg _).trans h2
      gcongr
      exact hC _
  refine ⟨m1, m2, memLp_const _, memLp_const _, ?_⟩
  rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
  obtain ⟨K, hK0, hK⟩ := G.radial_defect_le ht
  change ∫ q, ((a + ∫ s in G.Rin..‖q.1‖, g s) * G.geodesicStream t q
      + radialMu q.1 q.2 / G.B ‖q.1‖ * g ‖q.1‖ * t (q.1, (q.2 : E3))) ∂G.phase =
    4 * Real.pi * G.bout ^ 2 * (∫ q, faceMu q * (a + ∫ s in G.Rin..G.Rout, g s) *
      t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb)
      - 4 * Real.pi * G.bin ^ 2 * ∫ q, faceMu q * a * t (G.Rin • (q.1 : E3), (q.2 : E3))
        ∂sphereFaceProb
  have hcore := G.valid.core_memLp (T := G.data) ⟨t, ht, rfl, rfl, rfl, rfl⟩
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hgon : Integrable g (volume.restrict (Ioo G.Rin G.Rout)) :=
    integrable_of_bounded_measurable hgm.aestronglyMeasurable (Eventually.of_forall hC)
  obtain ⟨c, hcs, hcg, hcc, -⟩ := hgon.exists_hasCompactSupport_integral_sub_le
    (ε := ε / (K + 1)) (by positivity)
  obtain ⟨Cc, hCc⟩ := hcc.bounded_above_of_compact_support hcs
  have hφ : ContDiff ℝ 1 fun r => a + ∫ s in G.Rin..r, c s := by
    refine contDiff_const.add (contDiff_one_iff_deriv.2 ⟨fun r => ?_, ?_⟩)
    · exact (hcc.integral_hasStrictDerivAt _ r).hasDerivAt.differentiableAt
    · have : deriv (fun r => ∫ s in G.Rin..r, c s) = c :=
        funext fun r => hcc.deriv_integral _ _ r
      rw [this]
      exact hcc
  have hdφ : ∀ r, deriv (fun r => a + ∫ s in G.Rin..r, c s) r = c r := fun r =>
    ((hcc.integral_hasStrictDerivAt G.Rin r).hasDerivAt.const_add a).deriv
  have hcont := G.W_radial hφ
  have hgreen := hcont.green _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
  simp only [hdφ, intervalIntegral.integral_same, add_zero] at hgreen
  change ∫ q, ((a + ∫ s in G.Rin..‖q.1‖, c s) * G.geodesicStream t q
      + radialMu q.1 q.2 / G.B ‖q.1‖ * c ‖q.1‖ * t (q.1, (q.2 : E3))) ∂G.phase =
    4 * Real.pi * G.bout ^ 2 * (∫ q, faceMu q * (a + ∫ s in G.Rin..G.Rout, c s) *
      t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb)
      - 4 * Real.pi * G.bin ^ 2 * ∫ q, faceMu q * a * t (G.Rin • (q.1 : E3), (q.2 : E3))
        ∂sphereFaceProb at hgreen
  have hd := hK (fun r => g r - c r) (hgm.sub hcc.measurable)
    ⟨C + Cc, fun r => (abs_sub _ _).trans (add_le_add (hC r) (hCc r))⟩
  have hsub : ∀ r, ∫ s in G.Rin..r, (g s - c s) =
      (a + ∫ s in G.Rin..r, g s) - (a + ∫ s in G.Rin..r, c s) := fun r => by
    rw [intervalIntegral.integral_sub (hgi _ _) (hcc.intervalIntegrable _ _)]
    ring
  simp only [hsub] at hd
  have hmf : ∀ x : ℝ, Integrable (fun q : S2 × S2 =>
      faceMu q * x * t (G.Rout • (q.1 : E3), (q.2 : E3))) sphereFaceProb := fun x =>
    integrable_sphereFaceProb_of_continuous
      ((continuous_faceMu.mul continuous_const).mul (ht.continuous.comp (by fun_prop)))
  have s1 : ∫ q, faceMu q * ((a + ∫ s in G.Rin..G.Rout, g s) - (a + ∫ s in G.Rin..G.Rout, c s)) *
      t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb =
      ∫ q, faceMu q * (a + ∫ s in G.Rin..G.Rout, g s) *
        t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb -
      ∫ q, faceMu q * (a + ∫ s in G.Rin..G.Rout, c s) *
        t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb := by
    rw [← integral_sub (hmf _) (hmf _)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    ring
  have k1 : Integrable (fun q : E3 × S2 => (a + ∫ s in G.Rin..‖q.1‖, g s) * G.geodesicStream t q
      + radialMu q.1 q.2 / G.B ‖q.1‖ * g ‖q.1‖ * t (q.1, (q.2 : E3))) G.phase :=
    (MemLp.integrable_mul m1 hcore.2.1).add (MemLp.integrable_mul m2 hcore.1)
  have k2 : Integrable (fun q : E3 × S2 => (a + ∫ s in G.Rin..‖q.1‖, c s) * G.geodesicStream t q
      + radialMu q.1 q.2 / G.B ‖q.1‖ * c ‖q.1‖ * t (q.1, (q.2 : E3))) G.phase := by
    have n1 := hcont.memLp
    have n2 := hcont.memLp_deriv
    simp only [hdφ] at n2
    exact (MemLp.integrable_mul n1 hcore.2.1).add (MemLp.integrable_mul n2 hcore.1)
  have s2 : ∫ q, (((a + ∫ s in G.Rin..‖q.1‖, g s) - (a + ∫ s in G.Rin..‖q.1‖, c s))
        * G.geodesicStream t q
      + radialMu q.1 q.2 / G.B ‖q.1‖ * (g ‖q.1‖ - c ‖q.1‖) * t (q.1, (q.2 : E3))) ∂G.phase =
      ∫ q, ((a + ∫ s in G.Rin..‖q.1‖, g s) * G.geodesicStream t q
        + radialMu q.1 q.2 / G.B ‖q.1‖ * g ‖q.1‖ * t (q.1, (q.2 : E3))) ∂G.phase -
      ∫ q, ((a + ∫ s in G.Rin..‖q.1‖, c s) * G.geodesicStream t q
        + radialMu q.1 q.2 / G.B ‖q.1‖ * c ‖q.1‖ * t (q.1, (q.2 : E3))) ∂G.phase := by
    rw [← integral_sub k1 k2]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    ring
  rw [s1, s2, hgreen] at hd
  have hlast : K * ∫ r in Ioo G.Rin G.Rout, |g r - c r| ≤ ε := by
    calc K * ∫ r in Ioo G.Rin G.Rout, |g r - c r| ≤ K * (ε / (K + 1)) :=
          mul_le_mul_of_nonneg_left hcg hK0
      _ ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
  rw [zero_add]
  refine le_trans (le_of_eq ?_) (hd.trans hlast)
  congr 1
  ring

end RadiativeBounds.StaticMetric
