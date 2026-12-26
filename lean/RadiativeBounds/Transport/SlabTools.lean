-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Sphere.Facts
public import RadiativeBounds.Transport.LpLimits
public import RadiativeBounds.Transport.RayIntegral

/-!
# Calculus on a horizontally periodic strip

Facts that the slab `T² × (0, L)` and the half-space `T² × (0, ∞)` share. The height runs over a
measurable set `S` of non-negative numbers.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff

namespace RadiativeBounds

variable {Lx Ly : ℝ}

/-! ### Measures -/

theorem cellProb_eq_prod (Lx Ly : ℝ) : cellProb Lx Ly = ENNReal.ofReal (1 / (Lx * Ly)) •
    ((volume.restrict (Ioc 0 Lx)).prod (volume.restrict (Ioc 0 Ly))) := by
  rw [cellProb, Measure.prod_restrict]
  rfl

theorem isProbabilityMeasure_cellProb (hx : 0 < Lx) (hy : 0 < Ly) :
    IsProbabilityMeasure (cellProb Lx Ly) := by
  refine ⟨?_⟩
  rw [cellProb_eq_prod, smul_apply, ← univ_prod_univ, Measure.prod_prod]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_mul (by positivity), one_div,
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

instance isFiniteMeasure_cellProb : IsFiniteMeasure (cellProb Lx Ly) := by
  rw [cellProb_eq_prod]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem ae_mem_cell : ∀ᵐ y ∂cellProb Lx Ly, y ∈ Ioc 0 Lx ×ˢ Ioc 0 Ly := by
  rw [cellProb]
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)) _

/-- The phase measure of a strip whose height runs over `S`. -/
def stripPhase (Lx Ly : ℝ) (S : Set ℝ) : Measure (SlabPos × S2) :=
  ((cellProb Lx Ly).prod (volume.restrict S)).prod sphereProb

instance {S : Set ℝ} : SFinite (stripPhase Lx Ly S) := by
  have h1 : SFinite (volume.restrict S) := inferInstance
  have h2 : SFinite ((cellProb Lx Ly).prod (volume.restrict S)) := inferInstance
  have h3 : SFinite sphereProb := inferInstance
  unfold stripPhase; infer_instance

theorem ae_mem_strip {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ q ∂stripPhase Lx Ly S, q.1.1 ∈ Ioc 0 Lx ×ˢ Ioc 0 Ly ∧ q.1.2 ∈ S := by
  have h1 : ∀ᵐ p ∂(cellProb Lx Ly).prod (volume.restrict S),
      p.1 ∈ Ioc 0 Lx ×ˢ Ioc 0 Ly ∧ p.2 ∈ S :=
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_cell).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS))
  exact Measure.quasiMeasurePreserving_fst.ae h1

theorem stripPhase_le (hx : 0 < Lx) (hy : 0 < Ly) {S : Set ℝ}
    (hS0 : ∀ z ∈ S, 0 ≤ z) (H : ℝ) :
    stripPhase Lx Ly S {q | q.1.2 ≤ H} ≤ ENNReal.ofReal H := by
  have := isProbabilityMeasure_cellProb hx hy
  have h1 : {q : SlabPos × S2 | q.1.2 ≤ H} = ((univ : Set (ℝ × ℝ)) ×ˢ Iic H) ×ˢ univ := by
    ext q; simp
  rw [h1, stripPhase, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one, Measure.restrict_apply measurableSet_Iic]
  calc volume (Iic H ∩ S) ≤ volume (Icc 0 H) := measure_mono fun z hz => ⟨hS0 z hz.2, hz.1⟩
    _ = ENNReal.ofReal H := by rw [Real.volume_Icc, sub_zero]

theorem measurableSet_height_le (H : ℝ) : MeasurableSet {q : SlabPos × S2 | q.1.2 ≤ H} :=
  measurableSet_le (by fun_prop) measurable_const

/-! ### Continuous functions on the strip -/

theorem ae_bdd_strip {S : Set ℝ} (hS : MeasurableSet S) (hS0 : ∀ z ∈ S, 0 ≤ z)
    {g : SlabPos × S2 → ℝ} (hg : Continuous g) {H : ℝ}
    (hgH : ∀ q : SlabPos × S2, q.1.2 ∈ S → H < q.1.2 → g q = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ q ∂stripPhase Lx Ly S,
      ‖g q‖ ≤ {q : SlabPos × S2 | q.1.2 ≤ H}.indicator (fun _ => C) q := by
  have hK : IsCompact ((((Icc 0 Lx ×ˢ Icc 0 Ly) ×ˢ Icc 0 H) ×ˢ univ : Set (SlabPos × S2))) :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [ae_mem_strip hS] with q hq
  by_cases h : q.1.2 ≤ H
  · rw [indicator_of_mem (by exact h)]
    refine (hC q ?_).trans (le_max_left _ _)
    exact ⟨⟨⟨Ioc_subset_Icc_self hq.1.1, Ioc_subset_Icc_self hq.1.2⟩, hS0 _ hq.2, h⟩, mem_univ _⟩
  · rw [indicator_of_notMem (by exact h), hgH q hq.2 (not_le.1 h), norm_zero]

theorem integrable_indicator_height (hx : 0 < Lx) (hy : 0 < Ly) {S : Set ℝ}
    (hS0 : ∀ z ∈ S, 0 ≤ z) (H C : ℝ) :
    Integrable ({q : SlabPos × S2 | q.1.2 ≤ H}.indicator fun _ => C) (stripPhase Lx Ly S) :=
  (integrable_indicator_iff (measurableSet_height_le H)).2 <|
    integrableOn_const ((stripPhase_le hx hy hS0 H).trans_lt ENNReal.ofReal_lt_top).ne

theorem integrable_strip (hx : 0 < Lx) (hy : 0 < Ly) {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : ∀ z ∈ S, 0 ≤ z) {g : SlabPos × S2 → ℝ} (hg : Continuous g) {H : ℝ}
    (hgH : ∀ q : SlabPos × S2, q.1.2 ∈ S → H < q.1.2 → g q = 0) :
    Integrable g (stripPhase Lx Ly S) := by
  obtain ⟨C, _, hC⟩ := ae_bdd_strip (Lx := Lx) (Ly := Ly) hS hS0 hg hgH
  exact (integrable_indicator_height hx hy hS0 H C).mono' hg.aestronglyMeasurable hC

theorem memLp_strip (hx : 0 < Lx) (hy : 0 < Ly) {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : ∀ z ∈ S, 0 ≤ z) {g : SlabPos × S2 → ℝ} (hg : Continuous g) {H : ℝ}
    (hgH : ∀ q : SlabPos × S2, q.1.2 ∈ S → H < q.1.2 → g q = 0) :
    MemLp g 2 (stripPhase Lx Ly S) := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  exact integrable_strip hx hy hS hS0 (hg.pow 2) fun q h1 h2 => by rw [hgH q h1 h2]; simp

/-! ### The streaming derivative -/

/-- The linear map `(x, Ω) ↦ (Ω, 0)` that generates the rays. -/
def slabGen : SlabPos × E3 →L[ℝ] SlabPos × E3 :=
  ((((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).prod
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).prod
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ SlabPos E3)
    ).prod 0

theorem slabGen_apply (p : SlabPos × E3) : slabGen p = (slabDir p.2, 0) := rfl

theorem slabGen_slabGen (p : SlabPos × E3) : slabGen (slabGen p) = 0 := by
  rw [slabGen_apply, slabGen_apply]
  simp [slabDir]

theorem slabStream_eq (v : SlabPos × E3 → ℝ) (q : SlabPos × S2) :
    slabStream v q = fderiv ℝ v (q.1, (q.2 : E3)) (slabGen (q.1, (q.2 : E3))) := rfl

theorem continuous_slabStream {v : SlabPos × E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (slabStream v) := by
  have h1 : Continuous fun q : SlabPos × S2 => ((q.1, (q.2 : E3)) : SlabPos × E3) := by fun_prop
  exact ((hv.continuous_fderiv one_ne_zero).comp h1).clm_apply (slabGen.continuous.comp h1)

theorem continuous_slab_restrict {v : SlabPos × E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous fun q : SlabPos × S2 => v (q.1, (q.2 : E3)) :=
  hv.continuous.comp (by fun_prop)

theorem measurable_mu : Measurable mu :=
  ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp continuous_subtypeVal).measurable

theorem continuous_mu : Continuous mu :=
  (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp continuous_subtypeVal

theorem abs_mu_le (Ω : S2) : |mu Ω| ≤ 1 := by
  have h1 : ‖(Ω : E3)‖ = 1 := by simp
  rw [← h1, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (Ω : E3) 2

/-- The derivative vanishes above a height above which the function vanishes. -/
theorem slabStream_eq_zero_of_height {v : SlabPos × E3 → ℝ} {R : ℝ}
    (hR : ∀ y z Ω, R ≤ z → v ((y, z), Ω) = 0) (q : SlabPos × S2) (hq : R < q.1.2) :
    slabStream v q = 0 := by
  have h1 : v =ᶠ[𝓝 (q.1, (q.2 : E3))] fun _ => 0 := by
    have h2 : ∀ᶠ p : SlabPos × E3 in 𝓝 (q.1, (q.2 : E3)), R < p.1.2 :=
      (by fun_prop : Continuous fun p : SlabPos × E3 => p.1.2).continuousAt.eventually_const_lt hq
    filter_upwards [h2] with p hp using hR p.1.1 p.1.2 p.2 hp.le
  rw [slabStream, h1.fderiv_eq]
  simp

/-! ### The divergence identity -/

theorem integrable_of_ae_mem_compact {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {ρ : Measure Z}
    [IsFiniteMeasure ρ] {K : Set Z} (hK : IsCompact K) (hρ : ∀ᵐ x ∂ρ, x ∈ K) {h : Z → ℝ}
    (hh : Continuous h) (hhm : AEStronglyMeasurable h ρ) : Integrable h ρ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  exact (integrable_const C).mono' hhm (hρ.mono fun x hx => hC x hx)

theorem integrable_cell {h : ℝ × ℝ → ℝ} (hh : Continuous h) : Integrable h (cellProb Lx Ly) :=
  integrable_of_ae_mem_compact (isCompact_Icc.prod isCompact_Icc)
    (ae_mem_cell.mono fun _ hy => ⟨Ioc_subset_Icc_self hy.1, Ioc_subset_Icc_self hy.2⟩) hh
    hh.aestronglyMeasurable

theorem integral_cell_eq_zero_fst {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    (h0 : ∀ y, ∫ x in Ioc 0 Lx, h (x, y) = 0) : ∫ y, h y ∂cellProb Lx Ly = 0 := by
  have h1 : Integrable h ((volume.restrict (Ioc 0 Lx)).prod (volume.restrict (Ioc 0 Ly))) := by
    refine integrable_of_ae_mem_compact (isCompact_Icc.prod isCompact_Icc) (K := Icc 0 Lx ×ˢ Icc 0 Ly)
      ?_ hh hh.aestronglyMeasurable
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun _ hy =>
      ⟨Ioc_subset_Icc_self hy.1, Ioc_subset_Icc_self hy.2⟩
  rw [cellProb_eq_prod, integral_smul_measure, integral_prod_symm _ h1]
  simp [h0]

theorem integral_cell_eq_zero_snd {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    (h0 : ∀ x, ∫ y in Ioc 0 Ly, h (x, y) = 0) : ∫ y, h y ∂cellProb Lx Ly = 0 := by
  have h1 : Integrable h ((volume.restrict (Ioc 0 Lx)).prod (volume.restrict (Ioc 0 Ly))) := by
    refine integrable_of_ae_mem_compact (isCompact_Icc.prod isCompact_Icc) (K := Icc 0 Lx ×ˢ Icc 0 Ly)
      ?_ hh hh.aestronglyMeasurable
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun _ hy =>
      ⟨Ioc_subset_Icc_self hy.1, Ioc_subset_Icc_self hy.2⟩
  rw [cellProb_eq_prod, integral_smul_measure, integral_prod _ h1]
  simp [h0]

/-- The fundamental theorem of calculus along a line in the ambient space. -/
theorem integral_fderiv_line {v : SlabPos × E3 → ℝ} (hv : ContDiff ℝ 1 v) (p e : SlabPos × E3)
    (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ s in Ioc 0 L, c * fderiv ℝ v (p + s • e) e = c * (v (p + L • e) - v p) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => v (p + s • e)) (fderiv ℝ v (p + s • e) e) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => p + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add p
    exact (hv.differentiable one_ne_zero (p + s • e)).hasFDerivAt.comp_hasDerivAt s h2
  have h3 : Continuous fun s : ℝ => fderiv ℝ v (p + s • e) e :=
    ((hv.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s) (h3.intervalIntegrable _ _)]
  simp

theorem slabDir_decomp (Ω : E3) : ((slabDir Ω, 0) : SlabPos × E3) =
    Ω 0 • (((1, 0), 0), 0) + Ω 1 • (((0, 1), 0), 0) + Ω 2 • (((0, 0), 1), 0) := by
  simp [slabDir]

/-- The divergence identity in a slab of height `L`. -/
theorem integral_slabStream (hx : 0 < Lx) (hy : 0 < Ly) {L : ℝ} (hL : 0 < L)
    {v : SlabPos × E3 → ℝ} (hv : SlabTest Lx Ly v) :
    ∫ q, slabStream v q ∂stripPhase Lx Ly (Ioo 0 L) =
      (∫ q, mu q.2 * v ((q.1, L), (q.2 : E3)) ∂((cellProb Lx Ly).prod sphereProb))
        - ∫ q, mu q.2 * v ((q.1, 0), (q.2 : E3)) ∂((cellProb Lx Ly).prod sphereProb) := by
  obtain ⟨hv1, hvx, hvy⟩ := hv
  have := isProbabilityMeasure_cellProb hx hy
  have hS0 : ∀ z ∈ Ioo 0 L, 0 ≤ z := fun z hz => hz.1.le
  -- the three partial derivatives, with their coefficients
  have hcont : ∀ (i : Fin 3) (e : SlabPos × E3), Continuous fun q : SlabPos × S2 =>
      (q.2 : E3) i * fderiv ℝ v (q.1, (q.2 : E3)) e := by
    intro i e
    have h1 : Continuous fun q : SlabPos × S2 => ((q.1, (q.2 : E3)) : SlabPos × E3) := by fun_prop
    exact (by fun_prop : Continuous fun q : SlabPos × S2 => (q.2 : E3) i).mul
      (((hv1.continuous_fderiv one_ne_zero).comp h1).clm_apply continuous_const)
  have hint : ∀ (i : Fin 3) (e : SlabPos × E3), Integrable (fun q : SlabPos × S2 =>
      (q.2 : E3) i * fderiv ℝ v (q.1, (q.2 : E3)) e) (stripPhase Lx Ly (Ioo 0 L)) := fun i e =>
    integrable_strip hx hy measurableSet_Ioo hS0 (hcont i e) (H := L) fun q h1 h2 =>
      absurd h1.2 h2.not_gt
  have hsec : ∀ (i : Fin 3) (e : SlabPos × E3) (Ω : S2), Integrable (fun p : SlabPos =>
      (Ω : E3) i * fderiv ℝ v (p, (Ω : E3)) e)
        ((cellProb Lx Ly).prod (volume.restrict (Ioo 0 L))) := by
    intro i e Ω
    have h1 : Continuous fun p : SlabPos => (Ω : E3) i * fderiv ℝ v (p, (Ω : E3)) e :=
      (hcont i e).comp (by fun_prop : Continuous fun p : SlabPos => ((p, Ω) : SlabPos × S2))
    refine integrable_of_ae_mem_compact (K := (Icc 0 Lx ×ˢ Icc 0 Ly) ×ˢ Icc 0 L)
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) ?_ h1 h1.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_cell (Lx := Lx) (Ly := Ly)),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := (0 : ℝ)) (b := L)))] with p hp1 hp2
    exact ⟨⟨Ioc_subset_Icc_self hp1.1, Ioc_subset_Icc_self hp1.2⟩, Ioo_subset_Icc_self hp2⟩
  have hD : ∀ q : SlabPos × S2, slabStream v q =
      (q.2 : E3) 0 * fderiv ℝ v (q.1, (q.2 : E3)) (((1, 0), 0), 0) +
      (q.2 : E3) 1 * fderiv ℝ v (q.1, (q.2 : E3)) (((0, 1), 0), 0) +
      (q.2 : E3) 2 * fderiv ℝ v (q.1, (q.2 : E3)) (((0, 0), 1), 0) := by
    intro q
    rw [slabStream, slabDir_decomp, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  have hsum : ∫ q, slabStream v q ∂stripPhase Lx Ly (Ioo 0 L) =
      (∫ q : SlabPos × S2, (q.2 : E3) 0 * fderiv ℝ v (q.1, (q.2 : E3)) (((1, 0), 0), 0)
        ∂stripPhase Lx Ly (Ioo 0 L)) +
      (∫ q : SlabPos × S2, (q.2 : E3) 1 * fderiv ℝ v (q.1, (q.2 : E3)) (((0, 1), 0), 0)
        ∂stripPhase Lx Ly (Ioo 0 L)) +
      ∫ q : SlabPos × S2, (q.2 : E3) 2 * fderiv ℝ v (q.1, (q.2 : E3)) (((0, 0), 1), 0)
        ∂stripPhase Lx Ly (Ioo 0 L) := by
    rw [← integral_add (hint 0 _) (hint 1 _),
      ← integral_add (by exact (hint 0 _).add (hint 1 _)) (hint 2 _)]
    exact integral_congr_ae (Eventually.of_forall hD)
  -- the horizontal derivatives
  have hX : ∫ q : SlabPos × S2, (q.2 : E3) 0 * fderiv ℝ v (q.1, (q.2 : E3)) (((1, 0), 0), 0)
      ∂stripPhase Lx Ly (Ioo 0 L) = 0 := by
    rw [stripPhase, integral_prod_symm _ (hint 0 _)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun Ω => ?_)
    simp only [Pi.zero_apply]
    rw [integral_prod_symm _ (hsec 0 _ Ω)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.zero_apply]
    refine integral_cell_eq_zero_fst ((hcont 0 _).comp
      (by fun_prop : Continuous fun y : ℝ × ℝ => (((y, z), Ω) : SlabPos × S2))) fun y => ?_
    have h2 := integral_fderiv_line hv1 (((0, y), z), (Ω : E3)) (((1, 0), 0), 0) ((Ω : E3) 0) hx.le
    have h3 := hvx 0 y z Ω
    rw [zero_add] at h3
    simpa [h3] using h2
  have hY : ∫ q : SlabPos × S2, (q.2 : E3) 1 * fderiv ℝ v (q.1, (q.2 : E3)) (((0, 1), 0), 0)
      ∂stripPhase Lx Ly (Ioo 0 L) = 0 := by
    rw [stripPhase, integral_prod_symm _ (hint 1 _)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun Ω => ?_)
    simp only [Pi.zero_apply]
    rw [integral_prod_symm _ (hsec 1 _ Ω)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.zero_apply]
    refine integral_cell_eq_zero_snd ((hcont 1 _).comp
      (by fun_prop : Continuous fun y : ℝ × ℝ => (((y, z), Ω) : SlabPos × S2))) fun x => ?_
    have h2 := integral_fderiv_line hv1 (((x, 0), z), (Ω : E3)) (((0, 1), 0), 0) ((Ω : E3) 1) hy.le
    have h3 := hvy x 0 z Ω
    rw [zero_add] at h3
    simpa [h3] using h2
  -- the vertical derivative
  have hface : ∀ z : ℝ, Integrable (fun q : (ℝ × ℝ) × S2 => mu q.2 * v ((q.1, z), (q.2 : E3)))
      ((cellProb Lx Ly).prod sphereProb) := by
    intro z
    have h1 : Continuous fun q : (ℝ × ℝ) × S2 => mu q.2 * v ((q.1, z), (q.2 : E3)) :=
      (continuous_mu.comp continuous_snd).mul (hv1.continuous.comp (by fun_prop))
    refine integrable_of_ae_mem_compact (K := (Icc 0 Lx ×ˢ Icc 0 Ly) ×ˢ univ)
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ) ?_ h1 h1.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_cell (Lx := Lx) (Ly := Ly))]
      with p hp1
    exact ⟨⟨Ioc_subset_Icc_self hp1.1, Ioc_subset_Icc_self hp1.2⟩, mem_univ _⟩
  have hZ : ∫ q : SlabPos × S2, (q.2 : E3) 2 * fderiv ℝ v (q.1, (q.2 : E3)) (((0, 0), 1), 0)
      ∂stripPhase Lx Ly (Ioo 0 L) =
      ∫ q : (ℝ × ℝ) × S2, (mu q.2 * v ((q.1, L), (q.2 : E3)) - mu q.2 * v ((q.1, 0), (q.2 : E3)))
        ∂((cellProb Lx Ly).prod sphereProb) := by
    rw [stripPhase, integral_prod_symm _ (hint 2 _),
      integral_prod_symm _ (by exact (hface L).sub (hface 0))]
    refine integral_congr_ae (Eventually.of_forall fun Ω => ?_)
    simp only
    rw [integral_prod _ (hsec 2 _ Ω)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    have h2 := integral_fderiv_line hv1 ((y, 0), (Ω : E3)) (((0, 0), 1), 0) ((Ω : E3) 2) hL.le
    rw [← integral_Ioc_eq_integral_Ioo]
    simpa [mu, mul_sub, Prod.zero_eq_mk.symm] using h2
  rw [hsum, hX, hY, hZ, zero_add, zero_add, integral_sub (hface L) (hface 0)]

end RadiativeBounds
