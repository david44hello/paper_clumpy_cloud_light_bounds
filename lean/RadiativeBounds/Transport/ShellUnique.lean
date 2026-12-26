-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellData
public import RadiativeBounds.Transport.ShellRays
public import RadiativeBounds.Sphere.Facts

/-!
# Uniqueness of weak solutions in a spherical shell

A weak solution of `D u = -λ u` along the null geodesics of a static shell, with zero incoming
trace, vanishes. The proof tests with the integral of a function `g` along the rays up to a time
`T`. If `g` vanishes near the rays that graze a boundary sphere, this integral is `C¹` and
vanishes on the outgoing boundary, and it gives
`∫ u g = e^{-λ T} ∫ u (g ∘ Φ_T)`. Then `T` tends to infinity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- Positions times directions inside positions times vectors. -/
def phaseEmb (q : E3 × S2) : E3 × E3 := (q.1, (q.2 : E3))

theorem isClosedEmbedding_phaseEmb : Topology.IsClosedEmbedding phaseEmb :=
  Topology.IsClosedEmbedding.id.prodMap (isClosed_sphere (α := E3)).isClosedEmbedding_subtypeVal

theorem continuous_phaseEmb : Continuous phaseEmb := isClosedEmbedding_phaseEmb.continuous

theorem isOpen_region (D : Shell) : IsOpen D.region :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem norm_mem_Icc_of_region {D : Shell} {x : E3} (hx : x ∈ D.region) :
    ‖x‖ ∈ Icc D.Rin D.Rout := ⟨hx.1.le, hx.2.le⟩

/-- The position measure of a shell is finite. -/
theorem StaticMetric.isFiniteMeasure_posMeasure' (G : StaticMetric) :
    IsFiniteMeasure G.posMeasure := by
  have hsub : G.region ⊆ closedBall (0 : E3) G.Rout := fun x hx =>
    mem_closedBall_zero_iff.2 (le_of_lt hx.2)
  have hfin : volume G.region < ∞ := (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict G.region) := ⟨by simpa using hfin⟩
  have hc : ContinuousOn (fun r => G.B r / G.N r ^ 2) (Icc G.Rin G.Rout) :=
    G.contDiffOn_B.continuousOn.div (G.contDiffOn_N.continuousOn.pow 2)
      fun r hr => pow_ne_zero 2 (G.N_pos r hr).ne'
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine isFiniteMeasure_withDensity_ofReal (HasFiniteIntegral.of_bounded (C := K) ?_)
  exact (ae_restrict_iff' (isOpen_region G.toShell).measurableSet).2
    (Eventually.of_forall fun x hx => hK _ (norm_mem_Icc_of_region hx))

theorem StaticMetric.ae_region (G : StaticMetric) : ∀ᵐ q ∂G.data.P, q.1 ∈ G.region := by
  have := G.isFiniteMeasure_posMeasure'
  have h1 : ∀ᵐ x ∂G.posMeasure, x ∈ G.region :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (isOpen_region G.toShell).measurableSet)
  exact Measure.quasiMeasurePreserving_fst.ae h1

/-- The cosine with a fixed axis avoids any given square almost everywhere. -/
theorem sphereProb_inner_sq_eq (n : S2) (d : ℝ) :
    sphereProb {Ω : S2 | ⟪(n : E3), (Ω : E3)⟫ ^ 2 = d} = 0 := by
  have hm : Measurable fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫ :=
    (continuous_const.inner continuous_subtypeVal).measurable
  have hF : ({t : ℝ | t ^ 2 = d} : Set ℝ).Finite := by
    refine (Set.toFinite {√d, -√d}).subset fun t ht => ?_
    have ht' : t ^ 2 = d := ht
    have h1 : √d = |t| := by rw [← ht', Real.sqrt_sq_eq_abs]
    rcases abs_choice t with h | h
    · left; rw [h1, h]
    · right; rw [mem_singleton_iff, h1, h, neg_neg]
  have h1 := Measure.map_apply (μ := sphereProb) hm hF.measurableSet
  rw [map_inner_sphereProb] at h1
  change sphereProb ((fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫) ⁻¹' {t : ℝ | t ^ 2 = d}) = 0
  rw [← h1, smul_apply, Measure.restrict_apply hF.measurableSet,
    (hF.subset inter_subset_left).measure_zero]
  simp

/-- Almost no ray has a given impact parameter. -/
theorem StaticMetric.ae_impactSq_ne (G : StaticMetric) (d : ℝ) :
    ∀ᵐ q ∂G.data.P, impactSq G.N (phaseEmb q) ≠ d := by
  have := G.isFiniteMeasure_posMeasure'
  obtain ⟨C, -, -, hN, -⟩ := G.exists_rayCoeffs one_pos
  have hmeas : Measurable fun q : E3 × S2 => impactSq C.N (phaseEmb q) := by
    have h1 : Continuous fun q : E3 × S2 => (q.2 : E3) := continuous_subtypeVal.comp continuous_snd
    have h2 : Continuous fun q : E3 × S2 => ‖q.1‖ := continuous_norm.comp continuous_fst
    exact (((h2.pow 2).mul (h1.norm.pow 2)).sub ((continuous_fst.inner h1).pow 2)).measurable.div
      ((C.contDiff_N.continuous.comp h2).pow 2).measurable
  set A : Set (E3 × S2) := {q | q.1 ∈ G.region ∧ impactSq C.N (phaseEmb q) = d} with hA
  have hAm : MeasurableSet A :=
    (measurable_fst (isOpen_region G.toShell).measurableSet).inter
      (hmeas (measurableSet_singleton d))
  have hA0 : G.data.P A = 0 := by
    refine (Measure.measure_prod_null hAm).2 (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ G.region
    · have hr := norm_mem_Icc_of_region hx
      have hr0 : 0 < ‖x‖ := G.Rin_pos.trans hx.1
      have hN0 : C.N ‖x‖ ≠ 0 := by rw [hN hr]; exact (G.N_pos _ hr).ne'
      have hn : ‖unitVec x‖ = 1 := by
        rw [unitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
      refine measure_mono_null (fun Ω hΩ => ?_)
        (sphereProb_inner_sq_eq ⟨unitVec x, mem_sphere_zero_iff_norm.2 hn⟩
          (1 - d * C.N ‖x‖ ^ 2 / ‖x‖ ^ 2))
      have h1 : impactSq C.N (x, (Ω : E3)) = d := hΩ.2
      have h2 : ‖(Ω : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 Ω.2
      change ⟪unitVec x, (Ω : E3)⟫ ^ 2 = _
      rw [← h1, impactSq, unitVec, real_inner_smul_left, h2]
      field_simp
      ring
    · have : Prod.mk x ⁻¹' A = ∅ := by
        ext Ω
        simp [hA, hx]
      simp [this]
  filter_upwards [G.ae_region, measure_eq_zero_iff_ae_notMem.1 hA0] with q hq hqA h
  refine hqA ⟨hq, ?_⟩
  have h1 : C.N ‖(phaseEmb q).1‖ = G.N ‖(phaseEmb q).1‖ := hN (norm_mem_Icc_of_region hq)
  rw [← h, impactSq, impactSq, h1]

/-- On the shell the geodesic derivative is the derivative along the continued field. -/
theorem StaticMetric.geodesicStream_eq_field (G : StaticMetric) {C : RayCoeffs}
    (hN : EqOn C.N G.N (Icc G.Rin G.Rout)) (hB : EqOn C.B G.B (Icc G.Rin G.Rout))
    (hρ : ∀ r ∈ Icc G.Rin G.Rout, C.ρ r = 1) (hθ : ∀ Ω, ‖Ω‖ = 1 → C.θ Ω = 1)
    (t : E3 × E3 → ℝ) {q : E3 × S2} (hq : q.1 ∈ G.region) :
    G.geodesicStream t q = fderiv ℝ t (phaseEmb q) (C.field (phaseEmb q)) := by
  have hr := norm_mem_Icc_of_region hq
  have hΩ : ‖(q.2 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2.2
  have hd : deriv C.N ‖q.1‖ = deriv G.N ‖q.1‖ :=
    Filter.EventuallyEq.deriv_eq (hN.eventuallyEq_of_mem (Icc_mem_nhds hq.1 hq.2))
  have hf : C.field (phaseEmb q) =
      ((radialMu q.1 q.2 / G.B ‖q.1‖) • unitVec q.1
          + ((q.2 : E3) - radialMu q.1 q.2 • unitVec q.1),
        (G.kappa ‖q.1‖ - 1 / ‖q.1‖) • (unitVec q.1 - radialMu q.1 q.2 • (q.2 : E3))) := by
    simp only [RayCoeffs.field, RayCoeffs.ray, RayCoeffs.kappa, StaticMetric.kappa, phaseEmb,
      radialMu, hρ _ hr, hθ _ hΩ, hN hr, hB hr, hd, hΩ, one_pow, one_smul, mul_one]
  rw [hf]
  rfl

/-- The impact parameter on a boundary sphere. -/
theorem impactSq_face (N : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (q : S2 × S2) :
    impactSq N (R • (q.1 : E3), (q.2 : E3)) = (R / N R) ^ 2 * (1 - faceMu q ^ 2) := by
  have h1 : ‖(q.1 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 q.1.2
  have h2 : ‖(q.2 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2.2
  have h3 : ‖R • (q.1 : E3)‖ = R := by rw [norm_smul, h1, mul_one, Real.norm_of_nonneg hR.le]
  simp only [impactSq, h3, h2, real_inner_smul_left, faceMu]
  ring

/-- Rays that leave the shell do not meet the support of `g` again. -/
theorem StaticMetric.ray_vanish (G : StaticMetric) {C : RayCoeffs} {δ : ℝ}
    (hN : EqOn C.N G.N (Icc G.Rin G.Rout)) {R σ : ℝ} (hRI : R ∈ Icc G.Rin G.Rout)
    (hside : ∀ r ∈ Icc C.a C.b, σ * R ≤ σ * r → G.b R ^ 2 - δ < (r / C.N r) ^ 2)
    {g : E3 × E3 → ℝ}
    (hsupp : ∀ p, g p ≠ 0 → ‖p.1‖ ∈ Icc G.Rin G.Rout ∧ σ * ‖p.1‖ < σ * R)
    (hδ' : ∀ p, ‖p.2‖ = 1 → g p ≠ 0 → δ ≤ |impactSq G.N p - G.b R ^ 2|)
    {Φ : E3 × E3 → ℝ → E3 × E3} (hΦ : IsC1Flow C.field Φ) (q : S2 × S2)
    (hq : 0 < σ * faceMu q) {s : ℝ} (hs : 0 ≤ s) :
    g (Φ (R • (q.1 : E3), (q.2 : E3)) s) = 0 := by
  by_contra hne
  have hR0 : 0 < R := G.Rin_pos.trans_le hRI.1
  have h1 : ‖(q.1 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 q.1.2
  have h2 : ‖(q.2 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2.2
  set p0 : E3 × E3 := (R • (q.1 : E3), (q.2 : E3)) with hp0
  have h3 : ‖p0.1‖ = R := by
    simp only [hp0]
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg hR0.le]
  have hray : C.IsRay (Φ p0) := ⟨hΦ.hasDerivAt p0, hΦ.stationary p0⟩
  obtain ⟨hI, hn⟩ := hray.impactSq_eq s
  rw [hΦ.zero] at hI hn
  obtain ⟨hs1, hs2⟩ := hsupp _ hne
  have h4 := hδ' _ (hn.trans h2) hne
  have h5 : impactSq G.N (Φ p0 s) = impactSq C.N p0 := by
    rw [← hI, impactSq, impactSq, hN hs1]
  have hbR : (R / C.N R) ^ 2 = G.b R ^ 2 := by rw [hN hRI]; rfl
  have h6 : impactSq C.N p0 = G.b R ^ 2 * (1 - faceMu q ^ 2) := by
    rw [hp0, impactSq_face C.N hR0 q, hbR]
  have h7 : impactSq C.N p0 ≤ G.b R ^ 2 - δ := by
    rw [h5] at h4
    have h8 : impactSq C.N p0 - G.b R ^ 2 ≤ 0 := by
      rw [h6]
      nlinarith [mul_nonneg (sq_nonneg (G.b R)) (sq_nonneg (faceMu q))]
    rw [abs_of_nonpos h8] at h4
    linarith
  have h9 := hray.stays (σ := σ) (R₀ := R) (by rw [hΦ.zero]; exact h2)
    (by rw [hΦ.zero, h3]) (by
      rw [hΦ.zero]
      simp only [hp0, real_inner_smul_left]
      have : 0 < R * (σ * faceMu q) := mul_pos hR0 hq
      calc 0 < R * (σ * faceMu q) := this
        _ = _ := by simp only [faceMu]; ring)
    (fun r hr hr' => by rw [hΦ.zero]; exact h7.trans_lt (hside r hr hr')) hs
  exact absurd hs2 (not_lt.2 h9)

/-- A weak solution is orthogonal to all functions that vanish near the boundary spheres and near
the rays that graze one of them. -/
theorem StaticMetric.integral_mul_eq_zero (G : StaticMetric) {u : E3 × S2 → ℝ}
    {u0 uL : S2 × S2 → ℝ} (hW : G.data.W u (fun q => -1 * u q) u0 uL)
    (h0 : ∀ᵐ q ∂G.data.F, 0 < G.data.c q → u0 q = 0)
    (hL : ∀ᵐ q ∂G.data.F, G.data.c q < 0 → uL q = 0)
    {g : E3 × E3 → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hsupp : ∀ p, g p ≠ 0 → p.1 ∈ G.region) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : ∀ p, ‖p.2‖ = 1 → g p ≠ 0 →
      δ ≤ |impactSq G.N p - G.bin ^ 2| ∧ δ ≤ |impactSq G.N p - G.bout ^ 2|) :
    ∫ q, u q * g (phaseEmb q) ∂G.data.P = 0 := by
  have := G.isFiniteMeasure_posMeasure'
  have : IsFiniteMeasure G.data.P := inferInstanceAs (IsFiniteMeasure (G.posMeasure.prod _))
  have hlt := G.Rin_lt_Rout
  obtain ⟨C, ha, hb, hN, hB, hρ, hθ, hout, hin⟩ := G.exists_rayCoeffs hδ
  obtain ⟨Φ, hΦ⟩ := exists_isC1Flow C.contDiff_field C.hasCompactSupport_field
  obtain ⟨K, hK⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hu1 : Integrable u G.data.P := hW.memLp.integrable one_le_two
  have hgi : ∀ T, Integrable (fun q => u q * g (Φ (phaseEmb q) T)) G.data.P := fun T =>
    hu1.mul_bdd (c := K) ((hg.continuous.comp ((hΦ.continuous_apply T).comp
      continuous_phaseEmb)).aestronglyMeasurable) (Eventually.of_forall fun q => hK _)
  -- the identity obtained by testing with the integral along the rays
  have key : ∀ T, 0 ≤ T → ∫ q, u q * g (phaseEmb q) ∂G.data.P =
      Real.exp (-T) * ∫ q, u q * g (Φ (phaseEmb q) T) ∂G.data.P := by
    intro T hT
    have hφ := hΦ.contDiff_flowIntegral hg 1 T
    have hgreen := hW.green _ _ _ _ ⟨flowIntegral Φ g 1 T, hφ, rfl, rfl, rfl, rfl⟩
    have hL0 : ∫ q, G.data.c q * uL q *
        flowIntegral Φ g 1 T (G.Rout • (q.1 : E3), (q.2 : E3)) ∂G.data.F = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hL] with q hq
      rcases lt_trichotomy (G.data.c q) 0 with h | h | h
      · simp [hq h]
      · simp [h]
      · have h1 : flowIntegral Φ g 1 T (G.Rout • (q.1 : E3), (q.2 : E3)) = 0 := by
          refine flowIntegral_eq_zero hT 1 fun s hs => ?_
          exact G.ray_vanish (σ := 1) hN (right_mem_Icc.2 hlt.le)
            (fun r hr hr' => hout r hr (by linarith))
            (fun p hp => ⟨norm_mem_Icc_of_region (hsupp p hp), by
              have := (hsupp p hp).2; linarith⟩)
            (fun p hp hp' => (hδ' p hp hp').2) hΦ q (by rw [one_mul]; exact h) hs
        simp [h1]
    have h00 : ∫ q, G.data.c q * u0 q *
        flowIntegral Φ g 1 T (G.Rin • (q.1 : E3), (q.2 : E3)) ∂G.data.F = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with q hq
      rcases lt_trichotomy (G.data.c q) 0 with h | h | h
      · have h1 : flowIntegral Φ g 1 T (G.Rin • (q.1 : E3), (q.2 : E3)) = 0 := by
          refine flowIntegral_eq_zero hT 1 fun s hs => ?_
          have h' : faceMu q < 0 := h
          exact G.ray_vanish (σ := -1) hN (left_mem_Icc.2 hlt.le)
            (fun r hr hr' => hin r hr (by linarith))
            (fun p hp => ⟨norm_mem_Icc_of_region (hsupp p hp), by
              have := (hsupp p hp).1; linarith⟩)
            (fun p hp hp' => (hδ' p hp hp').1) hΦ q (by linarith) hs
        simp [h1]
      · simp [h]
      · simp [hq h]
    rw [hL0, h00, mul_zero, mul_zero, sub_zero] at hgreen
    have hpt : ∀ᵐ q ∂G.data.P, u q * G.geodesicStream (flowIntegral Φ g 1 T) q +
        -1 * u q * flowIntegral Φ g 1 T (q.1, (q.2 : E3)) =
        Real.exp (-T) * (u q * g (Φ (phaseEmb q) T)) - u q * g (phaseEmb q) := by
      filter_upwards [G.ae_region] with q hq
      rw [G.geodesicStream_eq_field hN hB hρ hθ _ hq, hΦ.fderiv_flowIntegral hg 1 T]
      change u q * _ + -1 * u q * flowIntegral Φ g 1 T (phaseEmb q) = _
      rw [show -1 * T = -T by ring]
      ring
    have h2 := hgi 0
    simp only [hΦ.zero] at h2
    rw [integral_congr_ae hpt, integral_sub ((hgi T).const_mul _) h2,
      integral_const_mul] at hgreen
    linarith
  set J : ℝ := K * ∫ q, |u q| ∂G.data.P with hJ
  have hbound : ∀ T, |∫ q, u q * g (Φ (phaseEmb q) T) ∂G.data.P| ≤ J := by
    intro T
    refine (abs_integral_le_integral_abs).trans ?_
    rw [hJ, ← integral_const_mul]
    refine integral_mono (hgi T).abs (hu1.abs.const_mul K) fun q => ?_
    simp only [abs_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  have hle : ∀ T, 0 ≤ T → |∫ q, u q * g (phaseEmb q) ∂G.data.P| ≤ Real.exp (-T) * J := by
    intro T hT
    rw [key T hT, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbound T) (Real.exp_pos _).le
  have hlim : Tendsto (fun T : ℝ => Real.exp (-T) * J) atTop (𝓝 (0 * J)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const J
  rw [zero_mul] at hlim
  have h3 : |∫ q, u q * g (phaseEmb q) ∂G.data.P| ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hle)
  exact abs_nonpos_iff.1 h3

/-- Uniqueness: a weak solution of `D u = -λ u` with zero incoming trace vanishes. -/
theorem StaticMetric.unique_proof (G : StaticMetric) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ u u0 uL, G.data.W u (fun q => -lam * u q) u0 uL →
      (∀ᵐ q ∂G.data.F, 0 < G.data.c q → u0 q = 0) →
      (∀ᵐ q ∂G.data.F, G.data.c q < 0 → uL q = 0) → u =ᵐ[G.data.P] 0 := by
  refine ⟨1, one_pos, fun u u0 uL hW h0 hL => ?_⟩
  have := G.isFiniteMeasure_posMeasure'
  have : IsFiniteMeasure G.data.P := inferInstanceAs (IsFiniteMeasure (G.posMeasure.prod _))
  have hemb := isClosedEmbedding_phaseEmb.measurableEmbedding
  have hinj := isClosedEmbedding_phaseEmb.injective
  set f : E3 × E3 → ℝ := Function.extend phaseEmb u 0 with hf
  have hfu : f ∘ phaseEmb = u := funext fun q => hinj.extend_apply u 0 q
  have hfi : Integrable f (G.data.P.map phaseEmb) := by
    rw [hemb.integrable_map_iff, hfu]
    exact hW.memLp.integrable one_le_two
  set V : Set (E3 × E3) := {p | p.1 ∈ G.region} with hV
  have hVo : IsOpen V := (isOpen_region G.toShell).preimage continuous_fst
  have hIc : ContinuousOn (impactSq G.N) V := by
    have h1 : ContinuousOn (fun p : E3 × E3 => G.N ‖p.1‖) V :=
      G.contDiffOn_N.continuousOn.comp (continuous_norm.comp continuous_fst).continuousOn
        fun p hp => norm_mem_Icc_of_region hp
    refine ContinuousOn.div (Continuous.continuousOn ?_) (h1.pow 2)
      fun p hp => pow_ne_zero 2 (G.N_pos _ (norm_mem_Icc_of_region hp)).ne'
    exact (((continuous_norm.comp continuous_fst).pow 2).mul
      ((continuous_norm.comp continuous_snd).pow 2)).sub
        ((continuous_fst.inner continuous_snd).pow 2)
  set U : Set (E3 × E3) := V ∩ impactSq G.N ⁻¹' {G.bin ^ 2, G.bout ^ 2}ᶜ with hU
  have hUo : IsOpen U := hIc.isOpen_inter_preimage hVo (Set.toFinite _).isClosed.isOpen_compl
  have hzero : ∀ᵐ p ∂(G.data.P.map phaseEmb), p ∈ U → f p = 0 := by
    refine hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hfi.locallyIntegrable.locallyIntegrableOn U) fun g hg hgc hgU => ?_
    rw [hemb.integral_map]
    have hsub : ∀ p, g p ≠ 0 → p ∈ tsupport g := fun p hp => subset_tsupport g hp
    have hδ : ∃ δ > 0, ∀ p ∈ tsupport g,
        δ ≤ |impactSq G.N p - G.bin ^ 2| ∧ δ ≤ |impactSq G.N p - G.bout ^ 2| := by
      rcases (tsupport g).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun p hp => by simp [he] at hp⟩
      · have hIc' : ContinuousOn (impactSq G.N) (tsupport g) :=
          hIc.mono fun p hp => (hgU hp).1
        obtain ⟨p, hp, hmin⟩ := hgc.isCompact.exists_isMinOn hne
          (((hIc'.sub continuousOn_const).abs).inf ((hIc'.sub continuousOn_const).abs)
            (f := fun p => |impactSq G.N p - G.bin ^ 2|)
            (g := fun p => |impactSq G.N p - G.bout ^ 2|))
        have hpU := (hgU hp).2
        simp only [mem_preimage, mem_compl_iff, mem_insert_iff, mem_singleton_iff,
          not_or] at hpU
        refine ⟨_, lt_min (abs_pos.2 (sub_ne_zero.2 hpU.1)) (abs_pos.2 (sub_ne_zero.2 hpU.2)),
          fun y hy => ?_⟩
        exact le_min_iff.1 (hmin hy)
    obtain ⟨δ, hδ0, hδ⟩ := hδ
    have h1 := G.integral_mul_eq_zero hW h0 hL (hg.of_le (by exact_mod_cast le_top)) hgc
      (fun p hp => (hgU (hsub p hp)).1) hδ0 (fun p _ hp => hδ p (hsub p hp))
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have h2 : f (phaseEmb q) = u q := congrFun hfu q
    simp only [h2, smul_eq_mul]
    ring
  rw [hemb.ae_map_iff] at hzero
  filter_upwards [hzero, G.ae_region, G.ae_impactSq_ne (G.bin ^ 2),
    G.ae_impactSq_ne (G.bout ^ 2)] with q h1 h2 h3 h4
  have h5 : f (phaseEmb q) = u q := congrFun hfu q
  rw [← h5]
  exact h1 ⟨h2, by simp [h3, h4]⟩

end RadiativeBounds
