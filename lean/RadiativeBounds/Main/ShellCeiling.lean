-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1
public import RadiativeBounds.Transport.ShellTrial
public import RadiativeBounds.Transport.ShellPolar
public import RadiativeBounds.Transport.ShellImpact

/-!
# The phase-space ceiling of the escaped fraction

If `0 ≤ I ≤ 1`, the flux through the sphere `|x| = r` is at most `π b(r)²`. The transfer equation
is tested with a radial cut-off that grows from `0` to `1` near the minimum of `b`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

variable (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}

/-- The outward flux through the outer sphere in terms of the escaped fraction. -/
theorem StaticMetric.flux_out_eq (hI : G.IsSolution M I DI Iin Iout) :
    4 * Real.pi * G.bout ^ 2 * (∫ q, faceMu q * Iout q ∂sphereFaceProb) =
      Real.pi * G.bin ^ 2 * G.escaped Iout := by
  have h1 : ∫ q, faceMu q * Iout q ∂sphereFaceProb =
      ∫ q, max (faceMu q) 0 * Iout q ∂sphereFaceProb := by
    refine integral_congr_ae ?_
    filter_upwards [hI.incoming_out] with q hq
    rcases lt_or_ge (faceMu q) 0 with h | h
    · rw [hq h, mul_zero, mul_zero]
    · rw [max_eq_left h]
  have h2 := G.bin_pos.ne'
  rw [h1, StaticMetric.escaped]
  field_simp

/-- Testing the transfer equation with a function of the radius. -/
theorem StaticMetric.escaped_le_integral (hI : G.IsSolution M I DI Iin Iout)
    (h01 : ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hin : η G.Rin = 0) (hout : η G.Rout = 1) (hη0 : ∀ r, 0 ≤ η r) (hη' : ∀ r, 0 ≤ deriv η r) :
    G.bin ^ 2 * G.escaped Iout ≤ ∫ r in Ioo G.Rin G.Rout, G.b r ^ 2 * deriv η r := by
  have := G.isFiniteMeasure_posMeasure
  have hPfin : IsFiniteMeasure G.phase := G.isFiniteMeasure_phase
  have hS := G.data_solution_iff.2 hI
  have hW := G.W_radial hη
  have hILp : MemLp I 2 (G.posMeasure.prod sphereProb) := hS.mem_W.memLp
  have hDLp : MemLp DI 2 G.phase := hS.mem_W.memLp_deriv
  have hηLp : MemLp (fun q : E3 × S2 => η ‖q.1‖) 2 G.phase := hW.memLp
  have hDηLp : MemLp (fun q : E3 × S2 => radialMu q.1 q.2 / G.B ‖q.1‖ * deriv η ‖q.1‖) 2 G.phase :=
    hW.memLp_deriv
  have i1 : Integrable (fun q => I q * (radialMu q.1 q.2 / G.B ‖q.1‖ * deriv η ‖q.1‖)) G.phase :=
    MemLp.integrable_mul hILp hDηLp
  have i2 : Integrable (fun q => DI q * η ‖q.1‖) G.phase := MemLp.integrable_mul hDLp hηLp
  -- Green's identity
  have hg : ∫ q, (I q * (radialMu q.1 q.2 / G.B ‖q.1‖ * deriv η ‖q.1‖) + DI q * η ‖q.1‖) ∂G.phase =
      4 * Real.pi * G.bout ^ 2 * (∫ q, faceMu q * Iout q * η G.Rout ∂sphereFaceProb)
        - 4 * Real.pi * G.bin ^ 2 * ∫ q, faceMu q * Iin q * η G.Rin ∂sphereFaceProb :=
    G.valid.green hS.mem_W hW
  simp only [hin, hout, mul_one, mul_zero, integral_zero, sub_zero] at hg
  rw [integral_add i1 i2, G.flux_out_eq M hI] at hg
  -- the collision term has a sign
  have hcoll : ∫ q, DI q * η ‖q.1‖ ∂G.phase ≤ 0 := by
    obtain ⟨C, hC⟩ := M.χ_bounded
    have hsm : Measurable M.χs := M.measurable_ω₀.mul M.measurable_χ
    have hsb : ∀ x, |M.χs x| ≤ C := fun x => by
      rw [abs_of_nonneg (M.χs_nonneg x)]
      exact (mul_le_of_le_one_left (M.χ_nonneg x) (M.ω₀_mem x).2).trans (hC x)
    have hf : MemLp (fun q : E3 × S2 => M.χs q.1 * η ‖q.1‖) 2 (G.posMeasure.prod sphereProb) :=
      Medium.memLp_fst_mul hsm hsb hηLp
    have e1 := M.integral_scatter_mul_comm (m := G.posMeasure) hf hILp
    have e2 : ∀ q, M.scatter (fun q : E3 × S2 => M.χs q.1 * η ‖q.1‖) q = M.χs q.1 * η ‖q.1‖ :=
      fun q => M.scatter_const (fun x => M.χs x * η ‖x‖) q
    simp only [e2] at e1
    have hχb : ∀ x, |M.χ x| ≤ C := fun x => by
      rw [abs_of_nonneg (M.χ_nonneg x)]
      exact hC x
    have hf' : MemLp (fun q : E3 × S2 => M.χ q.1 * η ‖q.1‖) 2 (G.posMeasure.prod sphereProb) :=
      Medium.memLp_fst_mul M.measurable_χ hχb hηLp
    have j1 : Integrable (fun q : E3 × S2 => M.χs q.1 * η ‖q.1‖ * M.scatter I q) G.phase :=
      MemLp.integrable_mul hf (M.memLp_scatter hILp)
    have j2 : Integrable (fun q : E3 × S2 => M.χs q.1 * η ‖q.1‖ * I q) G.phase :=
      MemLp.integrable_mul hf hILp
    have j3 : Integrable (fun q : E3 × S2 => M.χ q.1 * η ‖q.1‖ * I q) G.phase :=
      MemLp.integrable_mul hf' hILp
    have e3 : ∫ q, DI q * η ‖q.1‖ ∂G.phase =
        ∫ q, (M.χs q.1 * η ‖q.1‖ * M.scatter I q - M.χ q.1 * η ‖q.1‖ * I q) ∂G.phase := by
      refine integral_congr_ae ?_
      filter_upwards [hI.transfer] with q hq
      linear_combination η ‖q.1‖ * hq
    have e4 : ∫ q, M.χs q.1 * η ‖q.1‖ * M.scatter I q ∂G.phase =
        ∫ q, M.χs q.1 * η ‖q.1‖ * I q ∂G.phase := e1
    rw [e3, integral_sub j1 j3, e4, ← integral_sub j2 j3]
    refine integral_nonpos_of_ae ?_
    filter_upwards [h01] with q hq
    have h1 : M.χs q.1 ≤ M.χ q.1 := mul_le_of_le_one_left (M.χ_nonneg _) (M.ω₀_mem _).2
    have h2 : 0 ≤ (M.χ q.1 - M.χs q.1) * (η ‖q.1‖ * I q) :=
      mul_nonneg (sub_nonneg.2 h1) (mul_nonneg (hη0 _) hq.1)
    simp only [Pi.zero_apply]
    linarith
  -- the streaming term
  set φ : ℝ → ℝ := fun r => deriv η r / G.B r with hφ
  have hφc : ContinuousOn φ (Icc G.Rin G.Rout) :=
    (hη.continuous_deriv le_rfl).continuousOn.div G.contDiffOn_B.continuousOn
      fun r hr => (G.B_pos r hr).ne'
  have hφi : Integrable (fun x : E3 => φ ‖x‖) G.posMeasure :=
    memLp_one_iff_integrable.1 (G.memLp_radial hφc 1)
  have hmaxc : Continuous fun t : ℝ => max t 0 := by fun_prop
  have hi : Integrable (fun q : E3 × S2 => φ ‖q.1‖ * max (radialMu q.1 q.2) 0) G.phase := by
    refine (hφi.comp_fst sphereProb).mul_bdd (c := 1)
      (measurable_radialMu.max measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    have h1 := (sq_le_one_iff_abs_le_one _).1 (radialMu_sq_le_one q.1 q.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans h1) zero_le_one
  have hstream : ∫ q, I q * (radialMu q.1 q.2 / G.B ‖q.1‖ * deriv η ‖q.1‖) ∂G.phase ≤
      ∫ q, φ ‖q.1‖ * max (radialMu q.1 q.2) 0 ∂G.phase := by
    refine integral_mono_ae i1 hi ?_
    filter_upwards [h01, G.ae_phase_mem_region] with q hq hr
    have hB := G.B_pos _ (G.region_subset_closedRegion hr)
    have h1 : 0 ≤ φ ‖q.1‖ := div_nonneg (hη' _) hB.le
    have h2 : I q * radialMu q.1 q.2 ≤ max (radialMu q.1 q.2) 0 := by
      rcases le_total 0 (radialMu q.1 q.2) with h | h
      · exact (mul_le_of_le_one_left h hq.2).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hq.1 h).trans (le_max_right _ _)
    calc I q * (radialMu q.1 q.2 / G.B ‖q.1‖ * deriv η ‖q.1‖)
        = φ ‖q.1‖ * (I q * radialMu q.1 q.2) := by rw [hφ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h1
  have hmax : (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, max t 0 = 1 / 4 := by
    obtain ⟨n, -, -⟩ := exists_inner_eq (t := 0) (by norm_num)
    rw [← integral_continuous_inner_sphereProb n hmaxc]
    exact integral_max_inner_sphereProb n
  rw [G.integral_phase_radial hmaxc.aestronglyMeasurable hφi hi, hmax] at hstream
  have e5 : (∫ r in Ioo G.Rin G.Rout, G.polarDensity r * φ r) =
      4 * Real.pi * ∫ r in Ioo G.Rin G.Rout, G.b r ^ 2 * deriv η r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hB := (G.B_pos r (Ioo_subset_Icc_self hr)).ne'
    simp only [hφ, G.polarDensity_eq]
    field_simp
  rw [e5] at hstream
  have h5 : Real.pi * (G.bin ^ 2 * G.escaped Iout) ≤
      Real.pi * ∫ r in Ioo G.Rin G.Rout, G.b r ^ 2 * deriv η r := by linarith
  exact le_of_mul_le_mul_left h5 Real.pi_pos

/-- A cut-off that grows from `0` to `1` inside a given neighbourhood of the minimum of `b`. -/
theorem StaticMetric.exists_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ → ℝ, ContDiff ℝ 1 η ∧ η G.Rin = 0 ∧ η G.Rout = 1 ∧ (∀ r, 0 ≤ η r) ∧
      (∀ r, 0 ≤ deriv η r) ∧
      ∀ r ∈ Ioo G.Rin G.Rout, G.b r ^ 2 * deriv η r ≤ (G.besc ^ 2 + ε) * deriv η r := by
  obtain ⟨s, hs, hsb, -⟩ := G.exists_isLeast_b
  have hcont := (G.continuousOn_b.pow 2) s hs
  have hev : ∀ᶠ r in 𝓝[Icc G.Rin G.Rout] s, G.b r ^ 2 < G.besc ^ 2 + ε := by
    refine hcont.eventually_lt_const ?_
    rw [Pi.pow_apply, hsb]
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set c := max G.Rin (s - δ / 2) with hc
  set d := min G.Rout (s + δ / 2) with hd
  have hcd : c < d := by
    refine max_lt (lt_min G.Rin_lt_Rout ?_) (lt_min ?_ ?_)
    · linarith [hs.1]
    · linarith [hs.2]
    · linarith
  have hdc : 0 < d - c := sub_pos.2 hcd
  set η : ℝ → ℝ := fun r => Real.smoothTransition ((r - c) / (d - c)) with hη
  have hlow : ∀ r, r ≤ c → η r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdc.le)
  have hhigh : ∀ r, d ≤ r → η r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div hdc).2 (by linarith))
  have hmono : Monotone η := fun x y hxy =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hdc.le)
  refine ⟨η, Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    hlow _ (le_max_left _ _), hhigh _ (min_le_left _ _),
    fun r => Real.smoothTransition.nonneg _, fun r => hmono.deriv_nonneg, fun r hr => ?_⟩
  have hzero : r ∉ Icc c d → deriv η r = 0 := by
    intro hr'
    rw [mem_Icc, not_and_or, not_le, not_le] at hr'
    rcases hr' with h | h
    · have h1 : η =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with y hy using hlow y (le_of_lt hy)
      rw [h1.deriv_eq, deriv_const]
    · have h1 : η =ᶠ[𝓝 r] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with y hy using hhigh y (le_of_lt hy)
      rw [h1.deriv_eq, deriv_const]
  by_cases hmem : r ∈ Icc c d
  · refine mul_le_mul_of_nonneg_right ?_ hmono.deriv_nonneg
    refine le_of_lt (hball ⟨?_, Ioo_subset_Icc_self hr⟩)
    have h1 := (le_max_right _ _).trans hmem.1
    have h2 := hmem.2.trans (min_le_right _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [hzero hmem, mul_zero, mul_zero]

/-- No solution between `0` and `1` lets more than the vacuum fraction escape. -/
theorem StaticMetric.escaped_le_ceiling (hI : G.IsSolution M I DI Iin Iout)
    (h01 : ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1) :
    G.escaped Iout ≤ (G.besc / G.bin) ^ 2 := by
  have hb := G.bin_pos
  have key : G.bin ^ 2 * G.escaped Iout ≤ G.besc ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨η, h1, h2, h3, h4, h5, h6⟩ := G.exists_cutoff hε
    refine (G.escaped_le_integral M hI h01 h1 h2 h3 h4 h5).trans ?_
    have hc : Continuous (deriv η) := h1.continuous_deriv le_rfl
    have i1 : IntegrableOn (fun r => G.b r ^ 2 * deriv η r) (Ioo G.Rin G.Rout) :=
      (((G.continuousOn_b.pow 2).mul hc.continuousOn).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have i2 : IntegrableOn (fun r => (G.besc ^ 2 + ε) * deriv η r) (Ioo G.Rin G.Rout) :=
      ((continuous_const.mul hc).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine (setIntegral_mono_on i1 i2 measurableSet_Ioo h6).trans ?_
    have h7 : ∫ r in Ioo G.Rin G.Rout, deriv η r = 1 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le G.Rin_lt_Rout.le,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => h1.differentiable one_ne_zero x)
          (hc.intervalIntegrable _ _), h2, h3, sub_zero]
    rw [integral_const_mul, h7, mul_one]
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

end RadiativeBounds
