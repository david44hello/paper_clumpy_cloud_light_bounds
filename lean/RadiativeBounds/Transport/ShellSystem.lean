-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellData
public import RadiativeBounds.Transport.ShellUnique
public import RadiativeBounds.Transport.ShellCore

/-!
# Spherical shells as transport systems

The curved shell of a static spherically symmetric spacetime, and the flat shell as its case
`N = B = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

theorem StaticMetric.data_W_iff (G : StaticMetric) {u Du : E3 × S2 → ℝ} {u0 uL : S2 × S2 → ℝ} :
    G.data.W u Du u0 uL ↔ G.W2 u Du u0 uL := by
  constructor
  · intro h
    refine ⟨h.memLp, h.memLp_deriv, h.memLp_trace0, h.memLp_traceL, fun t ht => ?_⟩
    exact h.green _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
  · intro h
    refine ⟨h.memLp, h.memLp_deriv, h.memLp_trace_in, h.memLp_trace_out, ?_⟩
    rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact h.green t ht

theorem StaticMetric.data_solution_iff (G : StaticMetric) {M : Medium E3}
    {I DI : E3 × S2 → ℝ} {I0 IL : S2 × S2 → ℝ} :
    G.data.Solution M 1 0 I DI I0 IL ↔ G.IsSolution M I DI I0 IL :=
  ⟨fun h => ⟨G.data_W_iff.1 h.mem_W, h.transfer, h.incoming0, h.incomingL⟩,
    fun h => ⟨G.data_W_iff.2 h.mem_W2, h.transfer, h.incoming_in, h.incoming_out⟩⟩

/-- The divergence identity: for a function that is `C¹` up to the boundary, the integral of the
geodesic derivative against the redshifted Liouville measure is a boundary term. -/
theorem StaticMetric.integral_geodesicStream (G : StaticMetric) {t : E3 × E3 → ℝ}
    (ht : ContDiff ℝ 1 t) :
    Integrable (G.geodesicStream t) G.phase ∧
    ∫ q, G.geodesicStream t q ∂G.phase =
      4 * Real.pi * G.bout ^ 2 *
          (∫ q, faceMu q * t (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb)
        - 4 * Real.pi * G.bin ^ 2 *
          ∫ q, faceMu q * t (G.Rin • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb := by
  refine ⟨G.integrable_geodesicStream ht, ?_⟩
  rw [G.integral_geodesicStream_aux ht, shellFlux, shellFlux]
  ring

/-- The impact parameter `b_GR = r √(1 - μ²)/N(r)` is constant along null geodesics. -/
theorem StaticMetric.geodesicStream_impact (G : StaticMetric) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {t : E3 × E3 → ℝ}
    (ht : ∀ x, G.Rin < ‖x‖ → ‖x‖ < G.Rout → ∀ Ω : E3,
      t (x, Ω) = h (G.b ‖x‖ ^ 2 * (‖Ω‖ ^ 2 - ⟪unitVec x, Ω⟫ ^ 2)))
    (q : E3 × S2) (hq : q.1 ∈ G.region) : G.geodesicStream t q = 0 :=
  G.geodesicStream_impact_aux hh ht q hq

/-- Uniqueness: a weak solution of `D u = -λ u` with zero incoming trace vanishes. -/
theorem StaticMetric.unique (G : StaticMetric) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ u u0 uL, G.data.W u (fun q => -lam * u q) u0 uL →
      (∀ᵐ q ∂G.data.F, 0 < G.data.c q → u0 q = 0) →
      (∀ᵐ q ∂G.data.F, G.data.c q < 0 → uL q = 0) → u =ᵐ[G.data.P] 0 := by
  exact G.unique_proof

theorem StaticMetric.trace_unique (G : StaticMetric) (u0 uL : S2 × S2 → ℝ)
    (h : G.data.W (fun _ => 0) (fun _ => 0) u0 uL) :
    u0 =ᵐ[ENNReal.ofReal G.data.w0 • G.data.face] 0 ∧
      uL =ᵐ[ENNReal.ofReal G.data.wL • G.data.face] 0 := by
  have h2 : G.W2 (fun _ => 0) (fun _ => 0) u0 uL := G.data_W_iff.1 h
  have hbin : 4 * Real.pi * G.bin ^ 2 ≠ 0 := by
    have h1 : G.bin ≠ 0 :=
      div_ne_zero G.Rin_pos.ne' (G.N_pos _ (left_mem_Icc.2 G.Rin_lt_Rout.le)).ne'
    positivity
  have hbout : 4 * Real.pi * G.bout ^ 2 ≠ 0 := by
    have h1 : G.bout ≠ 0 :=
      div_ne_zero G.Rout_pos.ne' (G.N_pos _ (right_mem_Icc.2 G.Rin_lt_Rout.le)).ne'
    positivity
  constructor
  · refine Measure.ae_smul_measure (trace_ae_eq_zero h2.memLp_trace_in fun w hw => ?_) _
    obtain ⟨v, hv, hv1, hv0⟩ :=
      exists_core_with_trace G.Rin_pos G.Rout_pos G.Rin_lt_Rout.ne hw
    have key := h2.green v hv
    simp only [hv1, hv0, zero_mul, mul_zero, add_zero, integral_zero, zero_sub] at key
    exact (mul_eq_zero.1 (neg_eq_zero.1 key.symm)).resolve_left hbin
  · refine Measure.ae_smul_measure (trace_ae_eq_zero h2.memLp_trace_out fun w hw => ?_) _
    obtain ⟨v, hv, hv1, hv0⟩ :=
      exists_core_with_trace G.Rout_pos G.Rin_pos G.Rin_lt_Rout.ne' hw
    have key := h2.green v hv
    simp only [hv1, hv0, zero_mul, mul_zero, add_zero, integral_zero, sub_zero] at key
    exact (mul_eq_zero.1 key.symm).resolve_left hbout

instance StaticMetric.isFiniteMeasure_posMeasure (G : StaticMetric) :
    IsFiniteMeasure G.posMeasure :=
  G.isFiniteMeasure_posMeasure_aux

/-- The curved shell is a valid transport system. -/
theorem StaticMetric.valid (G : StaticMetric) : G.data.Valid where
  sFinite_m := by
    change SFinite G.posMeasure
    infer_instance
  prob_ν := by
    change IsProbabilityMeasure sphereProb
    infer_instance
  measurable_c := continuous_faceMu.measurable
  c_neg := fun y Ω => by
    change ⟪(y : E3), ((-Ω : S2) : E3)⟫ = -⟪(y : E3), (Ω : E3)⟫
    exact inner_neg_right _ _
  c_abs_le := abs_faceMu_le_one
  c_half := fun y => integral_max_inner_sphereProb y
  w0_nonneg := by
    change 0 ≤ 4 * Real.pi * G.bin ^ 2
    positivity
  wL_nonneg := by
    change 0 ≤ 4 * Real.pi * G.bout ^ 2
    positivity
  core_measurable := by
    rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    have htc := ht.continuous
    refine ⟨?_, G.aestronglyMeasurable_geodesicStream ht, ?_, ?_⟩
    · exact (htc.comp (by fun_prop)).aestronglyMeasurable
    · exact (htc.comp (by fun_prop)).aestronglyMeasurable
    · exact (htc.comp (by fun_prop)).aestronglyMeasurable
  core_bounded := by
    rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    obtain ⟨C₁, hC₁⟩ := G.exists_bound_core ht.continuous
    obtain ⟨C₂, hC₂⟩ := G.exists_bound_geodesicStream ht
    refine ⟨max C₁ C₂, ?_, Eventually.of_forall fun q => ⟨?_, ?_⟩⟩
    · have hae : ∀ᵐ q ∂G.data.P, q.1 ∈ G.region := G.ae_phase_mem_region
      filter_upwards [hae] with q hq
      exact ⟨(hC₁ q.1 hq.2.le q.2).trans (le_max_left _ _), (hC₂ q hq).trans (le_max_right _ _)⟩
    · exact (hC₁ _ ((norm_smul_sphere G.Rin_pos q.1).le.trans G.Rin_lt_Rout.le) q.2).trans
        (le_max_left _ _)
    · exact (hC₁ _ (norm_smul_sphere G.Rout_pos q.1).le q.2).trans (le_max_left _ _)
  core_integrable := by
    rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, G.integrable_geodesicStream ht⟩
    have hfin : IsFiniteMeasure G.data.P := G.isFiniteMeasure_phase
    have htc := ht.continuous
    obtain ⟨C, hC⟩ := G.exists_bound_core htc
    refine Integrable.of_bound (htc.comp (by fun_prop)).aestronglyMeasurable C ?_
    have hae : ∀ᵐ q ∂G.data.P, q.1 ∈ G.region := G.ae_phase_mem_region
    filter_upwards [hae] with q hq using hC q.1 hq.2.le q.2
  core_one := fun _ =>
    ⟨fun _ => 1, contDiff_const, rfl, (G.geodesicStream_const 1).symm, rfl, rfl⟩
  core_add := by
    rintro v Dv v0 vL w Dw w0 wL ⟨t, ht, rfl, rfl, rfl, rfl⟩ ⟨s, hs, rfl, rfl, rfl, rfl⟩
    exact ⟨fun p => t p + s p, ht.add hs, rfl, (G.geodesicStream_add ht hs).symm, rfl, rfl⟩
  core_smul := by
    rintro a v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    refine ⟨fun p => a * t p, contDiff_const.mul ht, rfl, ?_, rfl, rfl⟩
    rw [G.geodesicStream_mul contDiff_const ht, G.geodesicStream_const]
    funext q
    simp
  core_mul := by
    rintro v Dv v0 vL w Dw w0 wL ⟨t, ht, rfl, rfl, rfl, rfl⟩ ⟨s, hs, rfl, rfl, rfl, rfl⟩
    exact ⟨fun p => t p * s p, ht.mul hs, rfl, (G.geodesicStream_mul ht hs).symm, rfl, rfl⟩
  core_comp := by
    rintro g hg - v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨fun p => g (t p), hg.comp ht, rfl, (G.geodesicStream_comp hg ht).symm, rfl, rfl⟩
  core_parity := by
    rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨fun p => t (p.1, -p.2), ht.comp (contDiff_fst.prodMk contDiff_snd.neg), rfl,
      (G.geodesicStream_parity ht).symm, rfl, rfl⟩
  core_div := by
    rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact (G.integral_geodesicStream ht).2
  trace_unique := G.trace_unique
  unique := G.unique
  core_zero := ⟨fun _ => 0, contDiff_const, rfl, (G.geodesicStream_const 0).symm, rfl, rfl⟩

/-- In the flat shell the geodesic derivative is `Ω·∇`. -/
theorem Shell.geodesicStream_flat (D : Shell) {t : E3 × E3 → ℝ} (ht : ContDiff ℝ 1 t)
    (q : E3 × S2) (hq : q.1 ∈ D.region) : D.flat.geodesicStream t q = flatStream t q := by
  have h1 : D.flat.kappa ‖q.1‖ - 1 / ‖q.1‖ = 0 := by
    simp [StaticMetric.kappa, Shell.flat]
  have h2 : D.flat.B ‖q.1‖ = 1 := rfl
  rw [StaticMetric.geodesicStream, flatStream, h1, h2, zero_smul, div_one, add_sub_cancel]

theorem Shell.flat_phase (D : Shell) : D.flat.phase = D.phase := by
  have h : D.flat.posMeasure = (volume : Measure E3).restrict D.region := by
    have h1 : (fun x : E3 => ENNReal.ofReal (D.flat.B ‖x‖ / D.flat.N ‖x‖ ^ 2)) = 1 := by
      funext x
      simp [Shell.flat]
    rw [StaticMetric.posMeasure, h1, withDensity_one]
    rfl
  rw [StaticMetric.phase, Shell.phase, h]

theorem Shell.flat_bin (D : Shell) : D.flat.bin = D.Rin := by
  simp [StaticMetric.bin, StaticMetric.b, Shell.flat]

theorem Shell.flat_bout (D : Shell) : D.flat.bout = D.Rout := by
  simp [StaticMetric.bout, StaticMetric.b, Shell.flat]

/-- The flat transport space is the curved one with `N = B = 1`. -/
theorem Shell.W2_iff_flat (D : Shell) {u Du : E3 × S2 → ℝ} {u0 uL : S2 × S2 → ℝ} :
    D.W2 u Du u0 uL ↔ D.flat.W2 u Du u0 uL := by
  have hint : ∀ v : E3 × E3 → ℝ, ContDiff ℝ 1 v →
      ∫ q, (u q * D.flat.geodesicStream v q + Du q * v (q.1, (q.2 : E3))) ∂D.flat.phase =
        ∫ q, (u q * flatStream v q + Du q * v (q.1, (q.2 : E3))) ∂D.phase := by
    intro v hv
    rw [← D.flat_phase]
    refine integral_congr_ae ?_
    filter_upwards [D.flat.ae_phase_mem_region] with q hq
    rw [D.geodesicStream_flat hv q hq]
  constructor
  · intro h
    refine ⟨D.flat_phase ▸ h.memLp, D.flat_phase ▸ h.memLp_deriv, h.memLp_trace_in,
      h.memLp_trace_out, fun v hv => ?_⟩
    rw [hint v hv, D.flat_bin, D.flat_bout]
    exact h.green v hv
  · intro h
    refine ⟨D.flat_phase ▸ h.memLp, D.flat_phase ▸ h.memLp_deriv, h.memLp_trace_in,
      h.memLp_trace_out, fun v hv => ?_⟩
    rw [← hint v hv, h.green v hv, D.flat_bin, D.flat_bout]
    rfl

theorem Shell.isSolution_iff_flat (D : Shell) {M : Medium E3} {I DI : E3 × S2 → ℝ}
    {I0 IL : S2 × S2 → ℝ} :
    D.IsSolution M I DI I0 IL ↔ D.flat.IsSolution M I DI I0 IL := by
  constructor
  · intro h
    exact ⟨D.W2_iff_flat.1 h.mem_W2, by simpa [Shell.flat_phase] using h.transfer,
      h.incoming_in, h.incoming_out⟩
  · intro h
    exact ⟨D.W2_iff_flat.2 h.mem_W2, by simpa [Shell.flat_phase] using h.transfer,
      h.incoming_in, h.incoming_out⟩

end RadiativeBounds
