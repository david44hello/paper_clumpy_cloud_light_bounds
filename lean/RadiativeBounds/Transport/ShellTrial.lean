-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellSystem
public import RadiativeBounds.Transport.WeakStrong

/-!
# Trial functions of the radius and the radial cosine

A `C¹` function `F(r, μ)` of the radius `r = |x|` and of the cosine `μ = Ω·x/|x|` belongs to the
transport space of a curved shell. Its geodesic derivative is
`(μ/B) ∂_r F + κ (1 - μ²) ∂_μ F`. The weak geodesic derivative is unique.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- A smooth cut-off of the radius: `0` near the origin and `1` for `|x| ≥ R`. -/
def radialCut (R : ℝ) (x : E3) : ℝ := Real.smoothTransition (2 * (‖x‖ ^ 2 / R ^ 2) - 1)

theorem contDiff_radialCut (R : ℝ) : ContDiff ℝ 1 (radialCut R) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_norm_sq ℝ).div_const _)).sub contDiff_const)

theorem radialCut_eq_one {R : ℝ} (hR : 0 < R) {x : E3} (hx : R ≤ ‖x‖) : radialCut R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : 1 ≤ ‖x‖ ^ 2 / R ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hR.le hx 2
  linarith

theorem radialCut_eventually_zero (R : ℝ) : ∀ᶠ x in 𝓝 (0 : E3), radialCut R x = 0 := by
  have h : ∀ᶠ x in 𝓝 (0 : E3), 2 * (‖x‖ ^ 2 / R ^ 2) - 1 < 0 := by
    have hc : Continuous fun x : E3 => 2 * (‖x‖ ^ 2 / R ^ 2) - 1 := by fun_prop
    exact hc.continuousAt.eventually_lt_const (by simp)
  filter_upwards [h] with x hx
  exact Real.smoothTransition.zero_of_nonpos hx.le

theorem radialMu_sq_le_one (x : E3) (Ω : S2) : radialMu x Ω ^ 2 ≤ 1 := by
  have h1 : ‖unitVec x‖ ≤ 1 := by
    rw [unitVec, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have h2 := abs_real_inner_le_norm (unitVec x) (Ω : E3)
  have h3 : ‖(Ω : E3)‖ = 1 := by simp
  rw [h3, mul_one] at h2
  rw [sq_le_one_iff_abs_le_one]
  exact h2.trans h1

/-- The function `F(|x|, Ω·x/|x|)`, cut off near the origin. -/
def profileExt (R : ℝ) (F : ℝ × ℝ → ℝ) (p : E3 × E3) : ℝ :=
  radialCut R p.1 * F (‖p.1‖, ⟪unitVec p.1, p.2⟫)

theorem contDiff_profileExt (R : ℝ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (profileExt R F) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1 = 0
  · have h : profileExt R F =ᶠ[𝓝 p] fun _ => 0 := by
      have h1 : ∀ᶠ q : E3 × E3 in 𝓝 p, radialCut R q.1 = 0 := by
        have h2 : Tendsto (fun q : E3 × E3 => q.1) (𝓝 p) (𝓝 0) := by
          rw [← hp]
          exact continuous_fst.tendsto p
        exact h2.eventually (radialCut_eventually_zero R)
      filter_upwards [h1] with q hq
      rw [profileExt, hq, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have hn : ContDiffAt ℝ 1 (fun q : E3 × E3 => ‖q.1‖) p := contDiffAt_fst.norm ℝ hp
    have hu : ContDiffAt ℝ 1 (fun q : E3 × E3 => ⟪unitVec q.1, q.2⟫) p := by
      unfold unitVec
      exact ((hn.inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_fst).inner ℝ contDiffAt_snd
    exact ((contDiff_radialCut R).contDiffAt.comp p contDiffAt_fst).mul
      (hF.contDiffAt.comp p (hn.prodMk hu))

theorem profileExt_apply {R : ℝ} (hR : 0 < R) (F : ℝ × ℝ → ℝ) {x : E3} (hx : R ≤ ‖x‖) (Ω : S2) :
    profileExt R F (x, (Ω : E3)) = F (‖x‖, radialMu x Ω) := by
  simp only [profileExt, radialCut_eq_one hR hx, one_mul, radialMu]

theorem profileExt_smul {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) (F : ℝ × ℝ → ℝ) (q : S2 × S2) :
    profileExt R F (r • (q.1 : E3), (q.2 : E3)) = F (r, faceMu q) := by
  have hr0 : 0 < r := hR.trans_le hr
  have h := profileExt_apply hR F (x := r • (q.1 : E3))
    (by rw [norm_smul_sphere hr0]; exact hr) q.2
  rw [h, norm_smul_sphere hr0, radialMu, unitVec_smul hr0, faceMu]

namespace StaticMetric

variable (G : StaticMetric)

/-- The geodesic derivative of `F(r, μ)` in closed form. -/
def profileDeriv (F : ℝ × ℝ → ℝ) (q : E3 × S2) : ℝ :=
  fderiv ℝ F (‖q.1‖, radialMu q.1 q.2)
    (radialMu q.1 q.2 / G.B ‖q.1‖, G.kappa ‖q.1‖ * (1 - radialMu q.1 q.2 ^ 2))

/-- Radius and radial cosine along a null geodesic, to first order. -/
theorem hasDerivAt_norm_mu {x : E3} (hx : x ∈ G.region) (Ω : S2) :
    HasDerivAt (fun s : ℝ => ‖x + s • ((radialMu x Ω / G.B ‖x‖) • unitVec x
        + ((Ω : E3) - radialMu x Ω • unitVec x))‖) (radialMu x Ω / G.B ‖x‖) 0 ∧
      HasDerivAt (fun s : ℝ => ⟪unitVec (x + s • ((radialMu x Ω / G.B ‖x‖) • unitVec x
          + ((Ω : E3) - radialMu x Ω • unitVec x))),
        (Ω : E3) + s • ((G.kappa ‖x‖ - 1 / ‖x‖) • (unitVec x - radialMu x Ω • (Ω : E3)))⟫)
        (G.kappa ‖x‖ * (1 - radialMu x Ω ^ 2)) 0 := by
  have hxI : ‖x‖ ∈ Icc G.Rin G.Rout := G.region_subset_closedRegion hx
  have hr : 0 < ‖x‖ := G.pos_of_mem hxI
  have hB := (G.B_pos _ hxI).ne'
  have hxn : x = ‖x‖ • unitVec x := by
    rw [unitVec, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hnn : ⟪unitVec x, unitVec x⟫ = 1 := by
    rw [unitVec, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hOO : ⟪(Ω : E3), (Ω : E3)⟫ = 1 := by
    have h1 : ‖(Ω : E3)‖ = 1 := by simp
    rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have hnO : ⟪unitVec x, (Ω : E3)⟫ = radialMu x Ω := rfl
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
  have hxA : ⟪x, A⟫ = ‖x‖ * (μ / G.B ‖x‖) := by
    nth_rewrite 1 [hxn]
    rw [real_inner_smul_left, hnA]
  have hxC : ⟪x, C⟫ = ‖x‖ * ((κ - 1 / ‖x‖) * (1 - μ ^ 2)) := by
    nth_rewrite 1 [hxn]
    rw [real_inner_smul_left, hnC]
  have hxO : ⟪x, (Ω : E3)⟫ = ‖x‖ * μ := by
    nth_rewrite 1 [hxn]
    rw [real_inner_smul_left, hnO]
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
  refine ⟨hp, ?_⟩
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

/-- The geodesic derivative of a function of `r` and `μ`. -/
theorem geodesicStream_profile {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) {q : E3 × S2}
    (hq : q.1 ∈ G.region) : G.geodesicStream (profileExt G.Rin F) q = G.profileDeriv F q := by
  obtain ⟨x, Ω⟩ := q
  obtain ⟨hp, hm⟩ := G.hasDerivAt_norm_mu hq Ω
  have hd := (contDiff_profileExt G.Rin hF).differentiable one_ne_zero (x, (Ω : E3))
  simp only [geodesicStream, profileDeriv]
  set A : E3 := (radialMu x Ω / G.B ‖x‖) • unitVec x
    + ((Ω : E3) - radialMu x Ω • unitVec x) with hA
  set C : E3 := (G.kappa ‖x‖ - 1 / ‖x‖) • (unitVec x - radialMu x Ω • (Ω : E3)) with hC
  have hX : HasDerivAt (fun s : ℝ => x + s • A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add x
  have hY : HasDerivAt (fun s : ℝ => (Ω : E3) + s • C) C 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const C).const_add (Ω : E3)
  generalize ht : profileExt G.Rin F = t at hd ⊢
  have hd' : HasFDerivAt t (fderiv ℝ t (x, (Ω : E3)))
      (x + (0 : ℝ) • A, (Ω : E3) + (0 : ℝ) • C) := by simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => t (x + s • A, (Ω : E3) + s • C))
      (fderiv ℝ t (x, (Ω : E3)) (A, C)) 0 :=
    hd'.comp_hasDerivAt (0 : ℝ) (hX.prodMk hY)
  have hF' : HasFDerivAt F (fderiv ℝ F (‖x‖, radialMu x Ω))
      (‖x + (0 : ℝ) • A‖, ⟪unitVec (x + (0 : ℝ) • A), (Ω : E3) + (0 : ℝ) • C⟫) := by
    simpa [radialMu] using (hF.differentiable one_ne_zero (‖x‖, radialMu x Ω)).hasFDerivAt
  have h2 := hF'.comp_hasDerivAt (0 : ℝ) (hp.prodMk hm)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hopen : ∀ᶠ s : ℝ in 𝓝 0, x + s • A ∈ G.region :=
    hX.continuousAt.eventually_mem (by simpa using G.isOpen_region.mem_nhds hq)
  filter_upwards [hopen] with s hs
  simp only [← ht, profileExt, radialCut_eq_one G.Rin_pos hs.1.le, one_mul, Function.comp]

/-- The core function made from `F(r, μ)`. -/
theorem core_profile {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    G.data.Core (fun q => profileExt G.Rin F (q.1, (q.2 : E3)))
      (G.geodesicStream (profileExt G.Rin F)) (fun q => F (G.Rin, faceMu q))
      (fun q => F (G.Rout, faceMu q)) :=
  ⟨profileExt G.Rin F, contDiff_profileExt G.Rin hF, rfl, rfl,
    funext fun q => (profileExt_smul G.Rin_pos le_rfl F q).symm,
    funext fun q => (profileExt_smul G.Rin_pos G.Rin_lt_Rout.le F q).symm⟩

theorem profile_ae (F : ℝ × ℝ → ℝ) :
    (fun q : E3 × S2 => profileExt G.Rin F (q.1, (q.2 : E3))) =ᵐ[G.data.P]
      fun q => F (‖q.1‖, radialMu q.1 q.2) := by
  filter_upwards [G.ae_region] with q hq
  exact profileExt_apply G.Rin_pos F hq.1.le q.2

theorem geodesicStream_profile_ae {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    G.geodesicStream (profileExt G.Rin F) =ᵐ[G.data.P] G.profileDeriv F := by
  filter_upwards [G.ae_region] with q hq
  exact G.geodesicStream_profile hF hq

/-- A `C¹` function of `r` and `μ` belongs to the transport space. -/
theorem W_profile {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    G.data.W (fun q => F (‖q.1‖, radialMu q.1 q.2)) (G.profileDeriv F)
      (fun q => F (G.Rin, faceMu q)) (fun q => F (G.Rout, faceMu q)) := by
  have h := G.valid.W_of_core (G.core_profile hF)
  exact h.congr G.valid (G.profile_ae F) (G.geodesicStream_profile_ae hF) h.memLp_trace0
    h.memLp_traceL ae_eq_rfl ae_eq_rfl

/-- The case of a function of the radius alone. -/
theorem profileDeriv_radial {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (q : E3 × S2) :
    G.profileDeriv (fun p => φ p.1) q = radialMu q.1 q.2 / G.B ‖q.1‖ * deriv φ ‖q.1‖ := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => φ p.1)
      (deriv φ ‖q.1‖ • ContinuousLinearMap.fst ℝ ℝ ℝ) (‖q.1‖, radialMu q.1 q.2) :=
    (hφ.differentiable one_ne_zero ‖q.1‖).hasDerivAt.comp_hasFDerivAt
      (‖q.1‖, radialMu q.1 q.2) hasFDerivAt_fst
  rw [profileDeriv, h.fderiv]
  simp [mul_comm]

theorem W_radial {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    G.data.W (fun q => φ ‖q.1‖) (fun q => radialMu q.1 q.2 / G.B ‖q.1‖ * deriv φ ‖q.1‖)
      (fun _ => φ G.Rin) (fun _ => φ G.Rout) := by
  have h := G.W_profile (F := fun p => φ p.1) (hφ.comp contDiff_fst)
  have e : G.profileDeriv (fun p => φ p.1) =
      fun q => radialMu q.1 q.2 / G.B ‖q.1‖ * deriv φ ‖q.1‖ :=
    funext (G.profileDeriv_radial hφ)
  rwa [e] at h

theorem measurable_radialMu : Measurable fun q : E3 × S2 => radialMu q.1 q.2 := by
  unfold radialMu unitVec
  exact ((measurable_norm.comp measurable_fst).inv.smul measurable_fst).inner
    (measurable_subtypeVal.comp measurable_snd)

/-- Almost every direction is transversal to the spheres `|x| = r`. -/
theorem ae_radialMu_ne_zero : ∀ᵐ q ∂G.data.P, radialMu q.1 q.2 ≠ 0 := by
  have := G.isFiniteMeasure_posMeasure
  have hm : MeasurableSet {q : E3 × S2 | radialMu q.1 q.2 ≠ 0} :=
    measurable_radialMu (measurableSet_singleton 0).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [G.ae_mem_region] with x hx
  have hr0 : ‖x‖ ≠ 0 := (G.Rin_pos.trans hx.1).ne'
  have hn : ‖unitVec x‖ = 1 := by
    rw [unitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0]
  have h := sphereProb_inner_sq_eq ⟨unitVec x, mem_sphere_zero_iff_norm.2 hn⟩ 0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with Ω hΩ h0
  refine hΩ ?_
  have h0' : ⟪unitVec x, (Ω : E3)⟫ = 0 := h0
  rw [h0']
  simp

/-- The weak geodesic derivative of the zero function is zero. -/
theorem deriv_ae_eq_zero {Du : E3 × S2 → ℝ} {u0 uL : S2 × S2 → ℝ}
    (h : G.data.W (fun _ => 0) Du u0 uL) : Du =ᵐ[G.data.P] 0 := by
  have hfin : IsFiniteMeasure G.data.P := G.isFiniteMeasure_phase
  have hDu : Integrable Du G.data.P := h.memLp_deriv.integrable one_le_two
  have hemb : MeasurableEmbedding phaseEmb := isClosedEmbedding_phaseEmb.measurableEmbedding
  set f : E3 × E3 → ℝ := Function.extend phaseEmb Du 0 with hf
  have hfe : ∀ q, f (phaseEmb q) = Du q := fun q => hemb.injective.extend_apply _ _ _
  have hfi : Integrable f (G.data.P.map phaseEmb) := by
    rw [hemb.integrable_map_iff]
    exact hDu.congr (Eventually.of_forall fun q => (hfe q).symm)
  have hopen : IsOpen (G.region ×ˢ univ : Set (E3 × E3)) := G.isOpen_region.prod isOpen_univ
  have key := hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hfi.locallyIntegrable.locallyIntegrableOn _) fun v hv _ hsupp => by
    have hzero : ∀ {r : ℝ} (q : S2 × S2), 0 < r → ¬ (G.Rin < r ∧ r < G.Rout) →
        v (r • (q.1 : E3), (q.2 : E3)) = 0 := by
      intro r q hr hn
      refine image_eq_zero_of_notMem_tsupport fun hmem => hn ?_
      have h1 := (hsupp hmem).1
      have h2 : ‖r • (q.1 : E3)‖ = r := norm_smul_sphere hr q.1
      exact ⟨h2 ▸ h1.1, h2 ▸ h1.2⟩
    have hg := h.green _ _ _ _ ⟨v, hv.of_le (by exact_mod_cast le_top), rfl, rfl, rfl, rfl⟩
    simp only [zero_mul, zero_add, hzero _ G.Rin_pos (fun h => lt_irrefl _ h.1),
      hzero _ G.Rout_pos (fun h => lt_irrefl _ h.2), mul_zero, integral_zero, sub_zero] at hg
    rw [hemb.integral_map, ← hg]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hfe, smul_eq_mul]
    exact mul_comm _ _
  have h2 := ae_of_ae_map hemb.measurable.aemeasurable key
  filter_upwards [h2, G.ae_region] with q hq hr
  rw [← hfe q]
  exact hq ⟨hr, mem_univ _⟩

end StaticMetric

end RadiativeBounds
