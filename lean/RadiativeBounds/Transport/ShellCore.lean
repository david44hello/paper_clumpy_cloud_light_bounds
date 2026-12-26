-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellDivergence

/-!
# Core functions of a curved shell

The algebra of the geodesic derivative on `C¹` functions, its invariance of the impact parameter,
and two facts about traces: `μ u` is integrable for a trace `u`, and a function on the product of
two spheres that is orthogonal to all restrictions of `C¹` functions vanishes almost everywhere.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

namespace StaticMetric

variable (G : StaticMetric)

/-! ### Algebra of the geodesic derivative -/

theorem geodesicStream_const (a : ℝ) : G.geodesicStream (fun _ => a) = fun _ => 0 := by
  funext q
  simp [geodesicStream]

theorem geodesicStream_add {v w : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    G.geodesicStream (fun p => v p + w p) = G.geodesicStream v + G.geodesicStream w := by
  funext q
  have h := ((hv.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt.add
    (hw.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun p => v p + w p) (q.1, (q.2 : E3)) =
      fderiv ℝ v (q.1, (q.2 : E3)) + fderiv ℝ w (q.1, (q.2 : E3)) := h
  simp only [geodesicStream, h', Pi.add_apply]
  rfl

theorem geodesicStream_mul {v w : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    G.geodesicStream (fun p => v p * w p) = fun q =>
      v (q.1, (q.2 : E3)) * G.geodesicStream w q
        + G.geodesicStream v q * w (q.1, (q.2 : E3)) := by
  funext q
  have h := ((hv.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt.mul
    (hw.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun p => v p * w p) (q.1, (q.2 : E3)) =
      v (q.1, (q.2 : E3)) • fderiv ℝ w (q.1, (q.2 : E3))
        + w (q.1, (q.2 : E3)) • fderiv ℝ v (q.1, (q.2 : E3)) := h
  have h'' : ∀ z, fderiv ℝ (fun p => v p * w p) (q.1, (q.2 : E3)) z =
      v (q.1, (q.2 : E3)) * fderiv ℝ w (q.1, (q.2 : E3)) z
        + w (q.1, (q.2 : E3)) * fderiv ℝ v (q.1, (q.2 : E3)) z := by
    intro z
    rw [h']
    rfl
  simp only [geodesicStream, h'']
  ring

theorem geodesicStream_comp {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {v : E3 × E3 → ℝ}
    (hv : ContDiff ℝ 1 v) :
    G.geodesicStream (fun p => g (v p)) = fun q =>
      deriv g (v (q.1, (q.2 : E3))) * G.geodesicStream v q := by
  funext q
  have h := ((hg.differentiable one_ne_zero (v (q.1, (q.2 : E3)))).hasDerivAt.comp_hasFDerivAt
    (q.1, (q.2 : E3)) (hv.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun p => g (v p)) (q.1, (q.2 : E3)) =
      deriv g (v (q.1, (q.2 : E3))) • fderiv ℝ v (q.1, (q.2 : E3)) := h
  simp only [geodesicStream, h']
  rfl

theorem radialMu_neg (x : E3) (Ω : S2) : radialMu x (-Ω) = -radialMu x Ω := by
  simp [radialMu]

theorem geodesicStream_parity {v : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    G.geodesicStream (fun p => v (p.1, -p.2)) = fun q => -parity (G.geodesicStream v) q := by
  funext q
  have h1 : HasFDerivAt (fun p : E3 × E3 => (p.1, -p.2))
      ((ContinuousLinearMap.fst ℝ E3 E3).prod (-ContinuousLinearMap.snd ℝ E3 E3))
      (q.1, (q.2 : E3)) :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have h2 := ((hv.differentiable one_ne_zero (q.1, -(q.2 : E3))).hasFDerivAt).comp
    (q.1, (q.2 : E3)) h1
  have h3 : fderiv ℝ (fun p : E3 × E3 => v (p.1, -p.2)) (q.1, (q.2 : E3)) =
      (fderiv ℝ v (q.1, -(q.2 : E3))).comp
        ((ContinuousLinearMap.fst ℝ E3 E3).prod (-ContinuousLinearMap.snd ℝ E3 E3)) := h2.fderiv
  have h4 : ((-q.2 : S2) : E3) = -(q.2 : E3) := rfl
  have h5 : ∀ a b : E3, fderiv ℝ (fun p : E3 × E3 => v (p.1, -p.2)) (q.1, (q.2 : E3)) (a, b) =
      fderiv ℝ v (q.1, -(q.2 : E3)) (a, -b) := by
    intro a b
    rw [h3]
    rfl
  simp only [geodesicStream, parity, h5, radialMu_neg, h4]
  rw [← map_neg]
  congr 1
  ext1
  · simp only [Prod.fst_neg]
    module
  · simp only [Prod.snd_neg]
    module

/-! ### The impact parameter -/

theorem hasDerivAt_impact {x : E3} (hx : x ∈ G.region) (Ω : S2) :
    HasDerivAt (fun s : ℝ =>
      G.b ‖x + s • ((radialMu x Ω / G.B ‖x‖) • unitVec x
          + ((Ω : E3) - radialMu x Ω • unitVec x))‖ ^ 2 *
        (‖(Ω : E3) + s • ((G.kappa ‖x‖ - 1 / ‖x‖) • (unitVec x - radialMu x Ω • (Ω : E3)))‖ ^ 2
          - ⟪unitVec (x + s • ((radialMu x Ω / G.B ‖x‖) • unitVec x
              + ((Ω : E3) - radialMu x Ω • unitVec x))),
            (Ω : E3) + s • ((G.kappa ‖x‖ - 1 / ‖x‖) •
              (unitVec x - radialMu x Ω • (Ω : E3)))⟫ ^ 2)) 0 0 := by
  have hxI : ‖x‖ ∈ Icc G.Rin G.Rout := G.region_subset_closedRegion hx
  have hr : 0 < ‖x‖ := G.pos_of_mem hxI
  have hB := (G.B_pos _ hxI).ne'
  have hN := (G.N_pos _ hxI).ne'
  have hxn : x = ‖x‖ • unitVec x := by
    rw [unitVec, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hnn : ⟪unitVec x, unitVec x⟫ = 1 := by
    rw [unitVec, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hOO : ⟪(Ω : E3), (Ω : E3)⟫ = 1 := by
    have h1 : ‖(Ω : E3)‖ = 1 := by simp
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have hnO : ⟪unitVec x, (Ω : E3)⟫ = radialMu x Ω := rfl
  have hOn : ⟪(Ω : E3), unitVec x⟫ = radialMu x Ω := real_inner_comm _ _
  generalize hμ : radialMu x Ω = μ at *
  generalize hk : G.kappa ‖x‖ = κ at *
  set A : E3 := (μ / G.B ‖x‖) • unitVec x + ((Ω : E3) - μ • unitVec x) with hA
  set C : E3 := (κ - 1 / ‖x‖) • (unitVec x - μ • (Ω : E3)) with hC
  have hnA : ⟪unitVec x, A⟫ = μ / G.B ‖x‖ := by
    rw [hA, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hnn, hnO]
    ring
  have hAO : ⟪A, (Ω : E3)⟫ = μ ^ 2 / G.B ‖x‖ + (1 - μ ^ 2) := by
    rw [hA, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hOO, hnO]
    ring
  have hnC : ⟪unitVec x, C⟫ = (κ - 1 / ‖x‖) * (1 - μ ^ 2) := by
    rw [hC, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hnn, hnO]
    ring
  have hOC : ⟪(Ω : E3), C⟫ = 0 := by
    rw [hC, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hOO, hOn]
    ring
  have hxA : ⟪x, A⟫ = ‖x‖ * (μ / G.B ‖x‖) := by
    nth_rewrite 1 [hxn]
    rw [real_inner_smul_left, hnA]
  have hxC : ⟪x, C⟫ = ‖x‖ * ((κ - 1 / ‖x‖) * (1 - μ ^ 2)) := by
    nth_rewrite 1 [hxn]
    rw [real_inner_smul_left, hnC]
  have hxO : ⟪x, (Ω : E3)⟫ = ‖x‖ * μ := by
    nth_rewrite 1 [hxn]
    rw [real_inner_smul_left, hnO]
  -- the curves
  have hX : HasDerivAt (fun s : ℝ => x + s • A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add x
  have hY : HasDerivAt (fun s : ℝ => (Ω : E3) + s • C) C 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const C).const_add (Ω : E3)
  have hp : HasDerivAt (fun s : ℝ => ‖x + s • A‖) (μ / G.B ‖x‖) 0 := by
    have h1 := hX.norm_sq.sqrt (by simpa using hr.ne')
    have h2 : (fun s : ℝ => √(‖x + s • A‖ ^ 2)) = fun s : ℝ => ‖x + s • A‖ := by
      funext s
      exact Real.sqrt_sq (norm_nonneg _)
    rw [h2] at h1
    refine h1.congr_deriv ?_
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg x), hxA]
    field_simp
  have hb : HasDerivAt (fun s : ℝ => G.b ‖x + s • A‖ ^ 2)
      (‖x‖ ^ 2 * (G.B ‖x‖ / G.N ‖x‖ ^ 2) * (2 * κ) * (μ / G.B ‖x‖)) 0 := by
    have h1 : HasDerivAt (fun s => G.b s ^ 2)
        (‖x‖ ^ 2 * (G.B ‖x‖ / G.N ‖x‖ ^ 2) * (2 * κ)) (‖x + (0 : ℝ) • A‖) := by
      have := G.hasDerivAt_b_sq (r := ‖x‖) hx
      rw [hk] at this
      simpa using this
    exact h1.comp (0 : ℝ) hp
  have hq : HasDerivAt (fun s : ℝ => ⟪unitVec (x + s • A), (Ω : E3) + s • C⟫)
      (κ * (1 - μ ^ 2)) 0 := by
    have h1 := (hp.fun_inv (by simpa using hr.ne')).fun_mul (hX.inner ℝ hY)
    have h2 : (fun s : ℝ => ‖x + s • A‖⁻¹ * ⟪x + s • A, (Ω : E3) + s • C⟫) =
        fun s : ℝ => ⟪unitVec (x + s • A), (Ω : E3) + s • C⟫ := by
      funext s
      rw [unitVec, real_inner_smul_left]
    rw [h2] at h1
    refine h1.congr_deriv ?_
    simp only [zero_smul, add_zero, hxO, hxC, hAO]
    field_simp
    ring
  have h := hb.fun_mul (hY.norm_sq.fun_sub (hq.fun_pow 2))
  refine h.congr_deriv ?_
  have h1 : ‖(Ω : E3)‖ = 1 := by simp
  simp only [zero_smul, add_zero, h1, hnO, hOC, b]
  field_simp
  ring

theorem geodesicStream_impact_aux {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {t : E3 × E3 → ℝ}
    (ht : ∀ x, G.Rin < ‖x‖ → ‖x‖ < G.Rout → ∀ Ω : E3,
      t (x, Ω) = h (G.b ‖x‖ ^ 2 * (‖Ω‖ ^ 2 - ⟪unitVec x, Ω⟫ ^ 2)))
    (q : E3 × S2) (hq : q.1 ∈ G.region) : G.geodesicStream t q = 0 := by
  obtain ⟨x, Ω⟩ := q
  by_cases hd : DifferentiableAt ℝ t (x, (Ω : E3))
  swap
  · simp [geodesicStream, fderiv_zero_of_not_differentiableAt hd]
  have himp := G.hasDerivAt_impact hq Ω
  simp only [geodesicStream]
  set A : E3 := (radialMu x Ω / G.B ‖x‖) • unitVec x
    + ((Ω : E3) - radialMu x Ω • unitVec x) with hA
  set C : E3 := (G.kappa ‖x‖ - 1 / ‖x‖) • (unitVec x - radialMu x Ω • (Ω : E3)) with hC
  have hX : HasDerivAt (fun s : ℝ => x + s • A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add x
  have hY : HasDerivAt (fun s : ℝ => (Ω : E3) + s • C) C 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const C).const_add (Ω : E3)
  have hd' : HasFDerivAt t (fderiv ℝ t (x, (Ω : E3)))
      (x + (0 : ℝ) • A, (Ω : E3) + (0 : ℝ) • C) := by simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => t (x + s • A, (Ω : E3) + s • C))
      (fderiv ℝ t (x, (Ω : E3)) (A, C)) 0 := hd'.comp_hasDerivAt (0 : ℝ) (hX.prodMk hY)
  have h2 := ((hh.differentiable one_ne_zero _).hasDerivAt).comp (0 : ℝ) himp
  rw [mul_zero] at h2
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hopen : ∀ᶠ s : ℝ in 𝓝 0, x + s • A ∈ G.region :=
    hX.continuousAt.eventually_mem (by simpa using G.isOpen_region.mem_nhds hq)
  filter_upwards [hopen] with s hs
  exact ht _ hs.1 hs.2 _

end StaticMetric

/-! ### Traces -/

theorem measurable_ofReal_abs_faceMu :
    Measurable fun q : S2 × S2 => ENNReal.ofReal |faceMu q| :=
  (continuous_abs.comp continuous_faceMu).measurable.ennreal_ofReal

instance isFiniteMeasure_sphereFace : IsFiniteMeasure sphereFace := by
  refine ⟨?_⟩
  rw [sphereFace, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ q, ENNReal.ofReal |faceMu q| ∂sphereFaceProb
      ≤ ∫⁻ _, 1 ∂sphereFaceProb := lintegral_mono fun q => by
        simpa using ENNReal.ofReal_le_ofReal (abs_faceMu_le_one q)
    _ < ∞ := by simp

/-- `μ u` is integrable for a trace `u`. -/
theorem integrable_faceMu_mul {u : S2 × S2 → ℝ} (hu : MemLp u 2 sphereFace) :
    Integrable (fun q => faceMu q * u q) sphereFaceProb := by
  have h1 : Integrable u sphereFace := hu.integrable (by norm_num)
  have h2 := (integrable_withDensity_iff_integrable_smul' measurable_ofReal_abs_faceMu
    (Eventually.of_forall fun q => ENNReal.ofReal_lt_top)).1 h1
  have hm : Measurable faceMu := continuous_faceMu.measurable
  have h3 := h2.bdd_mul (c := 1) (f := fun q => faceMu q / |faceMu q|)
    (hm.div (continuous_abs.measurable.comp hm)).aestronglyMeasurable
    (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_div, abs_abs]
      exact div_self_le_one _)
  refine h3.congr (Eventually.of_forall fun q => ?_)
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rcases eq_or_ne (faceMu q) 0 with h0 | h0
  · simp [h0]
  · have := abs_ne_zero.2 h0
    field_simp

/-- A function on the product of two spheres that is orthogonal to the restrictions of all `C¹`
functions vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_contDiff {f : S2 × S2 → ℝ}
    (hf : Integrable f sphereFaceProb)
    (h : ∀ w : E3 × E3 → ℝ, ContDiff ℝ 1 w →
      ∫ q, f q * w ((q.1 : E3), (q.2 : E3)) ∂sphereFaceProb = 0) :
    f =ᵐ[sphereFaceProb] 0 := by
  set ι : S2 × S2 → E3 × E3 := fun q => ((q.1 : E3), (q.2 : E3)) with hι
  have hinj : Function.Injective ι := fun p q hpq => by
    simp only [hι, Prod.mk.injEq] at hpq
    exact Prod.ext (Subtype.ext hpq.1) (Subtype.ext hpq.2)
  have hemb : MeasurableEmbedding ι :=
    ((by fun_prop : Continuous ι).isClosedEmbedding hinj).measurableEmbedding
  have hext : Function.extend ι f 0 ∘ ι = f := Function.extend_comp hinj f 0
  have hint : Integrable (Function.extend ι f 0) (sphereFaceProb.map ι) := by
    rw [hemb.integrable_map_iff, hext]
    exact hf
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrable
    (fun g hg _ => by
      rw [hemb.integral_map]
      have := h g (hg.of_le (by exact_mod_cast le_top))
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [hinj.extend_apply, smul_eq_mul, mul_comm]
      rfl)
  rw [hemb.ae_map_iff] at h0
  filter_upwards [h0] with q hq
  rw [hinj.extend_apply] at hq
  exact hq

/-- A trace that is orthogonal to the restrictions of all `C¹` functions vanishes. -/
theorem trace_ae_eq_zero {u : S2 × S2 → ℝ} (hu : MemLp u 2 sphereFace)
    (h : ∀ w : E3 × E3 → ℝ, ContDiff ℝ 1 w →
      ∫ q, faceMu q * u q * w ((q.1 : E3), (q.2 : E3)) ∂sphereFaceProb = 0) :
    u =ᵐ[sphereFace] 0 := by
  have h1 := ae_eq_zero_of_forall_integral_contDiff (integrable_faceMu_mul hu) h
  refine (ae_withDensity_iff measurable_ofReal_abs_faceMu).2 ?_
  filter_upwards [h1] with q hq hne
  have hne' : faceMu q ≠ 0 := by
    rintro h0
    simp [h0] at hne
  exact (mul_eq_zero.1 hq).resolve_left hne'

/-- A `C¹` function with given values on the sphere of radius `R` and zero values on the sphere of
radius `R'`. -/
theorem exists_core_with_trace {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hne : R ≠ R')
    {w : E3 × E3 → ℝ} (hw : ContDiff ℝ 1 w) :
    ∃ v : E3 × E3 → ℝ, ContDiff ℝ 1 v ∧
      (∀ n Ω : S2, v (R • (n : E3), (Ω : E3)) = w ((n : E3), (Ω : E3))) ∧
      ∀ n Ω : S2, v (R' • (n : E3), (Ω : E3)) = 0 := by
  have hd : R ^ 2 - R' ^ 2 ≠ 0 := fun h0 =>
    hne ((sq_eq_sq₀ hR.le hR'.le).1 (sub_eq_zero.1 h0))
  refine ⟨fun p => (‖p.1‖ ^ 2 - R' ^ 2) / (R ^ 2 - R' ^ 2) * w (R⁻¹ • p.1, p.2), ?_, ?_, ?_⟩
  · refine ContDiff.mul ?_ (hw.comp ((contDiff_fst.const_smul _).prodMk contDiff_snd))
    exact ((contDiff_fst.norm_sq ℝ).sub contDiff_const).div_const _
  · intro n Ω
    simp only [norm_smul_sphere hR, smul_smul, inv_mul_cancel₀ hR.ne', one_smul, div_self hd,
      one_mul]
  · intro n Ω
    simp only [norm_smul_sphere hR', sub_self, zero_div, zero_mul]

end RadiativeBounds
