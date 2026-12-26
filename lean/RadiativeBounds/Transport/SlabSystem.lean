-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Transport.System
public import RadiativeBounds.Transport.SlabUnique

/-!
# The slab as a transport system
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-! ### Operations on test functions -/

section Test

variable {Lx Ly : ℝ} {t s : SlabPos × E3 → ℝ}

theorem SlabTest.const (a : ℝ) : SlabTest Lx Ly fun _ => a :=
  ⟨contDiff_const, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem slabStream_const (a : ℝ) : slabStream (fun _ => a) = fun _ => 0 := by
  funext q
  simp [slabStream]

theorem SlabTest.add (ht : SlabTest Lx Ly t) (hs : SlabTest Lx Ly s) : SlabTest Lx Ly (t + s) :=
  ⟨ht.1.add hs.1, fun x y z Ω => by simp only [Pi.add_apply, ht.2.1, hs.2.1],
    fun x y z Ω => by simp only [Pi.add_apply, ht.2.2, hs.2.2]⟩

theorem slabStream_add (ht : ContDiff ℝ 1 t) (hs : ContDiff ℝ 1 s) :
    slabStream (t + s) = slabStream t + slabStream s := by
  funext q
  simp only [slabStream, Pi.add_apply]
  rw [fderiv_add (ht.differentiable one_ne_zero _) (hs.differentiable one_ne_zero _)]
  rfl

theorem SlabTest.smul (ht : SlabTest Lx Ly t) (a : ℝ) : SlabTest Lx Ly (a • t) :=
  ⟨contDiff_const.smul ht.1, fun x y z Ω => by simp only [Pi.smul_apply, ht.2.1],
    fun x y z Ω => by simp only [Pi.smul_apply, ht.2.2]⟩

theorem slabStream_smul (ht : ContDiff ℝ 1 t) (a : ℝ) :
    slabStream (a • t) = a • slabStream t := by
  funext q
  simp only [slabStream, Pi.smul_apply]
  rw [fderiv_const_smul (ht.differentiable one_ne_zero _)]
  rfl

theorem SlabTest.mul (ht : SlabTest Lx Ly t) (hs : SlabTest Lx Ly s) : SlabTest Lx Ly (t * s) :=
  ⟨ht.1.mul hs.1, fun x y z Ω => by simp only [Pi.mul_apply, ht.2.1, hs.2.1],
    fun x y z Ω => by simp only [Pi.mul_apply, ht.2.2, hs.2.2]⟩

theorem slabStream_mul (ht : ContDiff ℝ 1 t) (hs : ContDiff ℝ 1 s) :
    slabStream (t * s) = fun q : SlabPos × S2 =>
      t (q.1, (q.2 : E3)) * slabStream s q + slabStream t q * s (q.1, (q.2 : E3)) := by
  funext q
  have h1 := (ht.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt.mul
    (hs.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt
  simp only [slabStream]
  rw [h1.fderiv]
  change t (q.1, (q.2 : E3)) * fderiv ℝ s (q.1, (q.2 : E3)) (slabDir (q.2 : E3), 0) +
    s (q.1, (q.2 : E3)) * fderiv ℝ t (q.1, (q.2 : E3)) (slabDir (q.2 : E3), 0) = _
  ring

theorem SlabTest.comp (ht : SlabTest Lx Ly t) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    SlabTest Lx Ly (G ∘ t) :=
  ⟨hG.comp ht.1, fun x y z Ω => by simp only [Function.comp_apply, ht.2.1],
    fun x y z Ω => by simp only [Function.comp_apply, ht.2.2]⟩

theorem slabStream_comp (ht : ContDiff ℝ 1 t) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) :
    slabStream (G ∘ t) = fun q : SlabPos × S2 =>
      deriv G (t (q.1, (q.2 : E3))) * slabStream t q := by
  funext q
  have h1 := (hG.differentiable one_ne_zero (t (q.1, (q.2 : E3)))).hasDerivAt.comp_hasFDerivAt
    (q.1, (q.2 : E3)) (ht.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt
  simp only [slabStream]
  rw [h1.fderiv]
  rfl

theorem SlabTest.neg_dir (ht : SlabTest Lx Ly t) : SlabTest Lx Ly fun p => t (p.1, -p.2) :=
  ⟨ht.1.comp (contDiff_fst.prodMk contDiff_snd.neg), fun x y z Ω => ht.2.1 x y z (-Ω),
    fun x y z Ω => ht.2.2 x y z (-Ω)⟩

theorem slabStream_neg_dir (ht : ContDiff ℝ 1 t) :
    slabStream (fun p => t (p.1, -p.2)) = fun q => -parity (slabStream t) q := by
  funext q
  have h1 : HasFDerivAt (fun p : SlabPos × E3 => (p.1, -p.2))
      ((ContinuousLinearMap.fst ℝ SlabPos E3).prod (-ContinuousLinearMap.snd ℝ SlabPos E3))
      (q.1, (q.2 : E3)) :=
    ((ContinuousLinearMap.fst ℝ SlabPos E3).prod
      (-ContinuousLinearMap.snd ℝ SlabPos E3)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : SlabPos × E3 => t (p.1, -p.2)) _ (q.1, (q.2 : E3)) :=
    (ht.differentiable one_ne_zero (q.1, -(q.2 : E3))).hasFDerivAt.comp (q.1, (q.2 : E3)) h1
  have h3 : ((slabDir (-(q.2 : E3)), 0) : SlabPos × E3) = -(slabDir (q.2 : E3), 0) := by
    simp [slabDir]
  simp only [parity, slabStream]
  rw [h2.fderiv, coe_neg_sphere, h3, map_neg, neg_neg]
  simp

private theorem mu_neg (Ω : S2) : mu (-Ω) = -mu Ω := by
  simp [mu]

/-- A direction as a unit vector along the third axis. -/
private def zAxis : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩

private theorem inner_zAxis (Ω : S2) : ⟪(zAxis : E3), (Ω : E3)⟫ = mu Ω := by
  simp [zAxis, mu, EuclideanSpace.inner_single_left]

theorem integral_max_mu : ∫ Ω, max (mu Ω) 0 ∂sphereProb = 1 / 4 := by
  simpa only [inner_zAxis] using integral_max_inner_sphereProb zAxis

theorem ae_sphereProb_mu_ne_zero : ∀ᵐ Ω ∂sphereProb, mu Ω ≠ 0 := by
  have h1 : ∀ᵐ x ∂(sphereProb.map fun Ω : S2 => ⟪(zAxis : E3), (Ω : E3)⟫), x ≠ 0 := by
    rw [map_inner_sphereProb]
    exact Measure.ae_smul_measure (ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ)))) _
  have h2 := ae_of_ae_map (by fun_prop) h1
  simpa only [inner_zAxis] using h2

private theorem ae_bdd_face {g : (ℝ × ℝ) × S2 → ℝ} (hg : Continuous g) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ q ∂(cellProb Lx Ly).prod sphereProb, |g q| ≤ C := by
  have hK : IsCompact ((Icc 0 Lx ×ˢ Icc 0 Ly) ×ˢ univ : Set ((ℝ × ℝ) × S2)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_cell (Lx := Lx) (Ly := Ly))]
    with q hq
  exact (hC q ⟨⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2⟩, mem_univ _⟩).trans
    (le_max_left _ _)

private theorem continuous_slab_face (ht : ContDiff ℝ 1 t) (z : ℝ) :
    Continuous fun q : (ℝ × ℝ) × S2 => t ((q.1, z), (q.2 : E3)) :=
  ht.continuous.comp (by fun_prop)

/-- Almost everywhere bounds for a function on the strip that vanishes above `H`. -/
private theorem ae_bdd_strip' {S : Set ℝ} (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, 0 ≤ z)
    {g : SlabPos × S2 → ℝ} (hg : Continuous g) {H : ℝ}
    (hgH : ∀ q : SlabPos × S2, q.1.2 ∈ S → H < q.1.2 → g q = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ q ∂stripPhase Lx Ly S, |g q| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := ae_bdd_strip (Lx := Lx) (Ly := Ly) hS hS0 hg hgH
  refine ⟨C, hC0, hC.mono fun q hq => hq.trans ?_⟩
  exact indicator_le_self' (fun _ _ => hC0) q

end Test

/-- The transport system of a slab. -/
def Slab.data (D : Slab) : TransportData SlabPos (ℝ × ℝ) where
  m := D.posMeasure
  ν := cellProb D.Lx D.Ly
  c := fun q => mu q.2
  w0 := 1
  wL := 1
  Core := fun v Dv v0 vL => ∃ t : SlabPos × E3 → ℝ, SlabTest D.Lx D.Ly t ∧
    v = (fun q => t (q.1, (q.2 : E3))) ∧ Dv = slabStream t ∧
    v0 = (fun q => t ((q.1, 0), (q.2 : E3))) ∧ vL = fun q => t ((q.1, D.L), (q.2 : E3))

theorem Slab.data_W_iff (D : Slab) {u Du : SlabPos × S2 → ℝ} {u0 uL : (ℝ × ℝ) × S2 → ℝ} :
    D.data.W u Du u0 uL ↔ D.W2 u Du u0 uL := by
  constructor
  · intro h
    refine ⟨h.memLp, h.memLp_deriv, h.memLp_trace0, h.memLp_traceL, fun t ht => ?_⟩
    have := h.green _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    simpa [Slab.data, TransportData.P, TransportData.F, Slab.phase] using this
  · intro h
    refine ⟨h.memLp, h.memLp_deriv, h.memLp_trace0, h.memLp_traceL, ?_⟩
    rintro v Dv v0 vL ⟨t, ht, rfl, rfl, rfl, rfl⟩
    simpa [Slab.data, TransportData.P, TransportData.F, Slab.phase] using h.green t ht

theorem Slab.data_solution_iff (D : Slab) {M : Medium SlabPos} {a b : ℝ}
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} :
    D.data.Solution M a b I DI I0 IL ↔ D.IsSolution M a b I DI I0 IL :=
  ⟨fun h => ⟨D.data_W_iff.1 h.mem_W, h.transfer, h.incoming0, h.incomingL⟩,
    fun h => ⟨D.data_W_iff.2 h.mem_W2, h.transfer, h.incoming0, h.incomingL⟩⟩

theorem Slab.data_P (D : Slab) : D.data.P = stripPhase D.Lx D.Ly (Ioo 0 D.L) := rfl

theorem Slab.data_F (D : Slab) : D.data.F = (cellProb D.Lx D.Ly).prod sphereProb := rfl

/-- A weak solution of `Ω·∇u = -u` in the slab with zero incoming trace vanishes. -/
theorem Slab.unique (D : Slab) (u : SlabPos × S2 → ℝ) (u0 uL : (ℝ × ℝ) × S2 → ℝ)
    (h : D.data.W u (fun q => -1 * u q) u0 uL)
    (h0 : ∀ᵐ q ∂D.data.F, 0 < D.data.c q → u0 q = 0)
    (hL : ∀ᵐ q ∂D.data.F, D.data.c q < 0 → uL q = 0) : u =ᵐ[D.data.P] 0 := by
  refine strip_ae_eq_zero D.Lx_pos D.Ly_pos isOpen_Ioo (fun z hz => hz.1.le) h.memLp
    fun R f hf => ?_
  have h1 := h.green _ _ _ _ ⟨_, hf.slabTest_ray, rfl, rfl, rfl, rfl⟩
  have h2 : ∫ q, D.data.c q * uL q *
      rayIntegral f slabGen ((q.1, D.L), (q.2 : E3)) ∂D.data.F = 0 := by
    refine integral_eq_zero_of_ae (hL.mono fun q hq => ?_)
    rcases lt_or_ge (D.data.c q) 0 with h3 | h3
    · simp [hq h3]
    · have h4 := hf.ray_last (fun z hz => hz.2) q.1 (Ω := (q.2 : E3)) h3
      simp [h4]
  have h3 : ∫ q, D.data.c q * u0 q *
      rayIntegral f slabGen ((q.1, 0), (q.2 : E3)) ∂D.data.F = 0 := by
    refine integral_eq_zero_of_ae (h0.mono fun q hq => ?_)
    rcases lt_or_ge 0 (D.data.c q) with h3 | h3
    · simp [hq h3]
    · have h4 := hf.ray_first (fun z hz => hz.1) q.1 (Ω := (q.2 : E3)) h3
      simp [h4]
  rw [h2, h3, mul_zero, mul_zero, sub_zero] at h1
  rw [← neg_eq_zero, ← integral_neg (fun q : SlabPos × S2 => u q * f (q.1, (q.2 : E3)))]
  refine Eq.trans ?_ h1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [hf.slabStream_ray]
  ring

/-- The zero function in the slab has zero traces. -/
theorem Slab.trace_unique (D : Slab) (u0 uL : (ℝ × ℝ) × S2 → ℝ)
    (h : D.data.W (fun _ => 0) (fun _ => 0) u0 uL) :
    u0 =ᵐ[slabFace D.Lx D.Ly] 0 ∧ uL =ᵐ[slabFace D.Lx D.Ly] 0 := by
  have hL := D.L_pos
  let β : ContDiffBump (0 : ℝ) := ⟨D.L / 2, D.L, by positivity, by linarith⟩
  have hβ1 : ContDiff ℝ 1 β := β.contDiff
  have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hβL : β D.L = 0 := β.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hL])
  constructor
  · refine slabTrace_ae_eq_zero D.Lx_pos D.Ly_pos h.memLp_trace0 fun w hw hwx hwy => ?_
    have h1 := h.green _ _ _ _ ⟨_, slabTest_mul_height hβ1 hw hwx hwy, rfl, rfl, rfl, rfl⟩
    simpa [hβ0, hβL, Slab.data, TransportData.F] using h1.symm
  · refine slabTrace_ae_eq_zero D.Lx_pos D.Ly_pos h.memLp_traceL fun w hw hwx hwy => ?_
    have h1 := h.green _ _ _ _ ⟨_, slabTest_mul_height (b := fun z => β (D.L - z))
      (hβ1.comp (contDiff_const.sub contDiff_id)) hw hwx hwy, rfl, rfl, rfl, rfl⟩
    simpa [hβ0, hβL, Slab.data, TransportData.F] using h1.symm

/-- The slab is a valid transport system. -/
theorem Slab.valid (D : Slab) : D.data.Valid := by
  have hprob := isProbabilityMeasure_cellProb D.Lx_pos D.Ly_pos
  have hS0 : ∀ z ∈ Ioo 0 D.L, 0 ≤ z := fun z hz => hz.1.le
  have habove : ∀ (g : SlabPos × S2 → ℝ) (q : SlabPos × S2),
      q.1.2 ∈ Ioo 0 D.L → D.L < q.1.2 → g q = 0 := fun g q h1 h2 => absurd h1.2 h2.not_gt
  refine
    { sFinite_m := ?_
      prob_ν := hprob
      measurable_c := measurable_mu.comp measurable_snd
      c_neg := fun _ Ω => mu_neg Ω
      c_abs_le := fun q => abs_mu_le q.2
      c_half := fun _ => integral_max_mu
      w0_nonneg := zero_le_one
      wL_nonneg := zero_le_one
      core_measurable := ?_
      core_bounded := ?_
      core_integrable := ?_
      core_one := fun _ => ⟨_, SlabTest.const 1, rfl, (slabStream_const 1).symm, rfl, rfl⟩
      core_add := ?_
      core_smul := ?_
      core_mul := ?_
      core_comp := ?_
      core_parity := ?_
      core_div := ?_
      trace_unique := ?_
      unique := ⟨1, one_pos, D.unique⟩
      core_zero := ⟨_, SlabTest.const 0, rfl, (slabStream_const 0).symm, rfl, rfl⟩ }
  · change SFinite ((cellProb D.Lx D.Ly).prod (volume.restrict (Ioo 0 D.L)))
    infer_instance
  · rintro _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨(continuous_slab_restrict ht.1).aestronglyMeasurable,
      (continuous_slabStream ht.1).aestronglyMeasurable,
      (continuous_slab_face ht.1 0).aestronglyMeasurable,
      (continuous_slab_face ht.1 D.L).aestronglyMeasurable⟩
  · rintro _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    obtain ⟨C1, h1, h1'⟩ := ae_bdd_strip' (Lx := D.Lx) (Ly := D.Ly) measurableSet_Ioo hS0
      (continuous_slab_restrict ht.1) (habove _)
    obtain ⟨C2, h2, h2'⟩ := ae_bdd_strip' (Lx := D.Lx) (Ly := D.Ly) measurableSet_Ioo hS0
      (continuous_slabStream ht.1) (habove _)
    obtain ⟨C3, h3, h3'⟩ := ae_bdd_face (Lx := D.Lx) (Ly := D.Ly) (continuous_slab_face ht.1 0)
    obtain ⟨C4, h4, h4'⟩ := ae_bdd_face (Lx := D.Lx) (Ly := D.Ly) (continuous_slab_face ht.1 D.L)
    refine ⟨C1 + C2 + C3 + C4, ?_, ?_⟩
    · filter_upwards [h1', h2'] with q hq1 hq2
      exact ⟨hq1.trans (by linarith), hq2.trans (by linarith)⟩
    · filter_upwards [h3', h4'] with q hq1 hq2
      exact ⟨hq1.trans (by linarith), hq2.trans (by linarith)⟩
  · rintro _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨integrable_strip D.Lx_pos D.Ly_pos measurableSet_Ioo hS0
        (continuous_slab_restrict ht.1) (habove _),
      integrable_strip D.Lx_pos D.Ly_pos measurableSet_Ioo hS0
        (continuous_slabStream ht.1) (habove _)⟩
  · rintro _ _ _ _ _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩ ⟨s, hs, rfl, rfl, rfl, rfl⟩
    exact ⟨_, ht.add hs, rfl, (slabStream_add ht.1 hs.1).symm, rfl, rfl⟩
  · rintro a _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨_, ht.smul a, rfl, (slabStream_smul ht.1 a).symm, rfl, rfl⟩
  · rintro _ _ _ _ _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩ ⟨s, hs, rfl, rfl, rfl, rfl⟩
    exact ⟨_, ht.mul hs, rfl, (slabStream_mul ht.1 hs.1).symm, rfl, rfl⟩
  · rintro G hG _ _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨_, ht.comp hG, rfl, (slabStream_comp ht.1 hG).symm, rfl, rfl⟩
  · rintro _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨_, ht.neg_dir, rfl, (slabStream_neg_dir ht.1).symm, rfl, rfl⟩
  · rintro _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
    have h1 := integral_slabStream D.Lx_pos D.Ly_pos D.L_pos ht
    change ∫ q, slabStream t q ∂stripPhase D.Lx D.Ly (Ioo 0 D.L) = 1 * _ - 1 * _
    rw [one_mul, one_mul]
    exact h1
  · intro u0 uL h
    have h1 := D.trace_unique u0 uL h
    have h2 : ENNReal.ofReal D.data.w0 • D.data.face = slabFace D.Lx D.Ly := by
      change ENNReal.ofReal 1 • slabFace D.Lx D.Ly = _
      rw [ENNReal.ofReal_one, one_smul]
    have h3 : ENNReal.ofReal D.data.wL • D.data.face = slabFace D.Lx D.Ly := h2
    rw [h2, h3]
    exact h1

instance Slab.isFiniteMeasure_posMeasure (D : Slab) : IsFiniteMeasure D.posMeasure := by
  unfold Slab.posMeasure
  infer_instance

/-- The function `μ z` increases along almost every ray. -/
theorem Slab.escape (D : Slab) :
    ∃ v Dv v0 vL, D.data.Core v Dv v0 vL ∧ ∀ᵐ q ∂D.data.P, 0 < Dv q := by
  have h1 : ContDiff ℝ 1 fun p : SlabPos × E3 => p.2 2 * p.1.2 :=
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ SlabPos E3)).contDiff.mul (contDiff_snd.comp contDiff_fst)
  refine ⟨_, _, _, _, ⟨fun p => p.2 2 * p.1.2, ⟨h1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    rfl, rfl, rfl, rfl⟩, ?_⟩
  have h2 : ∀ᵐ q ∂D.data.P, mu q.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae ae_sphereProb_mu_ne_zero
  filter_upwards [h2] with q hq
  have h3 : HasFDerivAt (fun p : SlabPos × E3 => p.2 2)
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ SlabPos E3))
      (q.1, (q.2 : E3)) := ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ SlabPos E3)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : SlabPos × E3 => p.1.2)
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ SlabPos E3))
      (q.1, (q.2 : E3)) := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ SlabPos E3)).hasFDerivAt
  have h5 : HasFDerivAt (fun p : SlabPos × E3 => p.2 2 * p.1.2) _ (q.1, (q.2 : E3)) := h3.mul h4
  have h6 : slabStream (fun p => p.2 2 * p.1.2) q = mu q.2 * mu q.2 := by
    rw [slabStream, h5.fderiv]
    simp [slabDir, mu]
  rw [h6]
  exact mul_self_pos.2 hq

/-- The transport system of the half-space. Its last face has weight `0`. -/
def halfData (Lx Ly : ℝ) : TransportData SlabPos (ℝ × ℝ) where
  m := halfPos Lx Ly
  ν := cellProb Lx Ly
  c := fun q => mu q.2
  w0 := 1
  wL := 0
  Core := fun v Dv v0 vL => ∃ t : SlabPos × E3 → ℝ, SlabTest Lx Ly t ∧
    (∃ R, ∀ y z Ω, R ≤ z → t ((y, z), Ω) = 0) ∧
    v = (fun q => t (q.1, (q.2 : E3))) ∧ Dv = slabStream t ∧
    v0 = (fun q => t ((q.1, 0), (q.2 : E3))) ∧ vL = fun _ => 0

theorem halfData_W_of (Lx Ly : ℝ) {u Du : SlabPos × S2 → ℝ} {u0 : (ℝ × ℝ) × S2 → ℝ}
    (h : HalfW2 Lx Ly u Du u0) : (halfData Lx Ly).W u Du u0 (fun _ => 0) := by
  refine ⟨h.memLp, h.memLp_deriv, h.memLp_trace0, MemLp.zero, ?_⟩
  rintro v Dv v0 vL ⟨t, ht, hR, rfl, rfl, rfl, rfl⟩
  simpa [halfData, TransportData.P, TransportData.F] using h.green t ht hR

/-- The position measure of the half-space is infinite. -/
theorem not_isFiniteMeasure_halfPos {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) :
    ¬IsFiniteMeasure (halfPos Lx Ly) := by
  intro h
  have hprob := isProbabilityMeasure_cellProb hx hy
  have h1 := measure_lt_top (halfPos Lx Ly) univ
  rw [halfPos, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
    Measure.restrict_apply_univ, Real.volume_Ioi] at h1
  exact lt_irrefl _ h1

/-- A weak solution of `Ω·∇u = -u` in the half-space with zero incoming trace vanishes. -/
theorem halfData_unique {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (u : SlabPos × S2 → ℝ)
    (u0 uL : (ℝ × ℝ) × S2 → ℝ) (h : (halfData Lx Ly).W u (fun q => -1 * u q) u0 uL)
    (h0 : ∀ᵐ q ∂(halfData Lx Ly).F, 0 < (halfData Lx Ly).c q → u0 q = 0) :
    u =ᵐ[(halfData Lx Ly).P] 0 := by
  refine strip_ae_eq_zero hx hy isOpen_Ioi (fun z hz => le_of_lt hz) h.memLp fun R f hf => ?_
  refine half_orthogonal hx hy h.memLp hf fun v hv hvR hv0 => ?_
  have h1 := h.green _ _ _ _ ⟨v, hv, hvR, rfl, rfl, rfl, rfl⟩
  have h3 : ∫ q, (halfData Lx Ly).c q * u0 q * v ((q.1, 0), (q.2 : E3)) ∂(halfData Lx Ly).F = 0 := by
    refine integral_eq_zero_of_ae (h0.mono fun q hq => ?_)
    rcases lt_or_ge 0 ((halfData Lx Ly).c q) with h3 | h3
    · simp [hq h3]
    · simp [hv0 q.1 (q.2 : E3) h3]
  have h4 : (halfData Lx Ly).wL = 0 := rfl
  rw [h3, h4, mul_zero, zero_mul, sub_zero] at h1
  exact h1

/-- The zero function in the half-space has zero trace. -/
theorem halfData_trace_unique {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (u0 uL : (ℝ × ℝ) × S2 → ℝ) (h : (halfData Lx Ly).W (fun _ => 0) (fun _ => 0) u0 uL) :
    u0 =ᵐ[slabFace Lx Ly] 0 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ1 : ContDiff ℝ 1 β := β.contDiff
  have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  refine slabTrace_ae_eq_zero hx hy h.memLp_trace0 fun w hw hwx hwy => ?_
  have h1 := h.green _ _ _ _ ⟨_, slabTest_mul_height hβ1 hw hwx hwy, ⟨2, fun y z Ω hz => by
    have h2 : β z = 0 := by
      refine β.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      exact hz.trans (le_abs_self z)
    simp only [h2, zero_mul]⟩, rfl, rfl, rfl, rfl⟩
  simpa [hβ0, halfData, TransportData.F] using h1.symm

/-- The half-space is a valid transport system. -/
theorem halfData_valid {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) : (halfData Lx Ly).Valid := by
  have hprob := isProbabilityMeasure_cellProb hx hy
  have hS0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ z := fun z hz => le_of_lt hz
  refine
    { sFinite_m := ?_
      prob_ν := hprob
      measurable_c := measurable_mu.comp measurable_snd
      c_neg := fun _ Ω => mu_neg Ω
      c_abs_le := fun q => abs_mu_le q.2
      c_half := fun _ => integral_max_mu
      w0_nonneg := zero_le_one
      wL_nonneg := le_rfl
      core_measurable := ?_
      core_bounded := ?_
      core_integrable := ?_
      core_one := fun h => absurd h (not_isFiniteMeasure_halfPos hx hy)
      core_add := ?_
      core_smul := ?_
      core_mul := ?_
      core_comp := ?_
      core_parity := ?_
      core_div := ?_
      trace_unique := ?_
      unique := ⟨1, one_pos, fun u u0 uL h h0 _ => halfData_unique hx hy u u0 uL h h0⟩
      core_zero := ⟨_, SlabTest.const 0, ⟨0, fun _ _ _ _ => rfl⟩, rfl, (slabStream_const 0).symm,
        rfl, rfl⟩ }
  · change SFinite ((cellProb Lx Ly).prod (volume.restrict (Ioi 0)))
    infer_instance
  · rintro _ _ _ _ ⟨t, ht, -, rfl, rfl, rfl, rfl⟩
    exact ⟨(continuous_slab_restrict ht.1).aestronglyMeasurable,
      (continuous_slabStream ht.1).aestronglyMeasurable,
      (continuous_slab_face ht.1 0).aestronglyMeasurable, aestronglyMeasurable_const⟩
  · rintro _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩
    obtain ⟨C1, h1, h1'⟩ := ae_bdd_strip' (Lx := Lx) (Ly := Ly) measurableSet_Ioi hS0
      (continuous_slab_restrict ht.1) (H := R) fun q _ hq => hR _ _ _ hq.le
    obtain ⟨C2, h2, h2'⟩ := ae_bdd_strip' (Lx := Lx) (Ly := Ly) measurableSet_Ioi hS0
      (continuous_slabStream ht.1) (H := R) fun q _ hq => slabStream_eq_zero_of_height hR q hq
    obtain ⟨C3, h3, h3'⟩ := ae_bdd_face (Lx := Lx) (Ly := Ly) (continuous_slab_face ht.1 0)
    refine ⟨C1 + C2 + C3, ?_, ?_⟩
    · filter_upwards [h1', h2'] with q hq1 hq2
      exact ⟨hq1.trans (by linarith), hq2.trans (by linarith)⟩
    · filter_upwards [h3'] with q hq1
      exact ⟨hq1.trans (by linarith), by rw [abs_zero]; linarith⟩
  · rintro _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨integrable_strip hx hy measurableSet_Ioi hS0
        (continuous_slab_restrict ht.1) (H := R) fun q _ hq => hR _ _ _ hq.le,
      integrable_strip hx hy measurableSet_Ioi hS0
        (continuous_slabStream ht.1) (H := R) fun q _ hq => slabStream_eq_zero_of_height hR q hq⟩
  · rintro _ _ _ _ _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩ ⟨s, hs, ⟨R', hR'⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨_, ht.add hs, ⟨max R R', fun y z Ω hz => ?_⟩, rfl, (slabStream_add ht.1 hs.1).symm, rfl,
      ?_⟩
    · simp [hR y z Ω ((le_max_left _ _).trans hz), hR' y z Ω ((le_max_right _ _).trans hz)]
    · funext q; simp
  · rintro a _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨_, ht.smul a, ⟨R, fun y z Ω hz => ?_⟩, rfl, (slabStream_smul ht.1 a).symm, rfl, ?_⟩
    · simp [hR y z Ω hz]
    · funext q; simp
  · rintro _ _ _ _ _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩ ⟨s, hs, -, rfl, rfl, rfl, rfl⟩
    refine ⟨_, ht.mul hs, ⟨R, fun y z Ω hz => ?_⟩, rfl, (slabStream_mul ht.1 hs.1).symm, rfl, ?_⟩
    · simp [hR y z Ω hz]
    · funext q; simp
  · rintro G hG hG0 _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨_, ht.comp hG, ⟨R, fun y z Ω hz => ?_⟩, rfl, (slabStream_comp ht.1 hG).symm, rfl, ?_⟩
    · simp [hR y z Ω hz, hG0]
    · funext q; simp [hG0]
  · rintro _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨_, ht.neg_dir, ⟨R, fun y z Ω hz => hR y z (-Ω) hz⟩, rfl,
      (slabStream_neg_dir ht.1).symm, rfl, rfl⟩
  · rintro _ _ _ _ ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩
    have hL : (0 : ℝ) < max R 0 + 1 := by positivity
    have hRL : R < max R 0 + 1 := (le_max_left R 0).trans_lt (lt_add_one _)
    have h1 := integral_slabStream hx hy hL ht
    have h2 : ∀ q : (ℝ × ℝ) × S2, t ((q.1, (max R 0 + 1)), (q.2 : E3)) = 0 := fun q =>
      hR _ _ _ hRL.le
    have h3 : ∫ q, slabStream t q ∂stripPhase Lx Ly (Ioi 0) =
        ∫ q, slabStream t q ∂stripPhase Lx Ly (Ioo 0 ((max R 0 + 1))) := by
      have h4 : stripPhase Lx Ly (Ioo 0 ((max R 0 + 1))) =
          (stripPhase Lx Ly (Ioi 0)).restrict {q | q.1.2 < (max R 0 + 1)} := by
        have h5 : {q : SlabPos × S2 | q.1.2 < (max R 0 + 1)} =
            ((univ : Set (ℝ × ℝ)) ×ˢ Iio ((max R 0 + 1))) ×ˢ univ := by ext q; simp
        rw [h5, stripPhase, stripPhase, ← Measure.prod_restrict, ← Measure.prod_restrict,
          Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iio,
          inter_comm, Ioi_inter_Iio]
      rw [h4, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro q hq
      exact slabStream_eq_zero_of_height hR q (hRL.trans_le (not_lt.1 hq))
    simp only [h2, mul_zero, integral_zero, zero_sub] at h1
    change ∫ q, slabStream t q ∂stripPhase Lx Ly (Ioi 0) = 0 * _ - 1 * _
    rw [zero_mul, one_mul, zero_sub]
    exact h3.trans h1
  · intro u0 uL h
    have h1 := halfData_trace_unique hx hy u0 uL h
    have h2 : ENNReal.ofReal (halfData Lx Ly).w0 • (halfData Lx Ly).face = slabFace Lx Ly := by
      change ENNReal.ofReal 1 • slabFace Lx Ly = _
      rw [ENNReal.ofReal_one, one_smul]
    have h3 : ENNReal.ofReal (halfData Lx Ly).wL • (halfData Lx Ly).face = 0 := by
      change ENNReal.ofReal 0 • slabFace Lx Ly = _
      rw [ENNReal.ofReal_zero, zero_smul]
    rw [h2, h3]
    exact ⟨h1, by simp [EventuallyEq]⟩

end RadiativeBounds
