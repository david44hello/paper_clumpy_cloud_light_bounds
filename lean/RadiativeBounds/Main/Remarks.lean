-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1
public import RadiativeBounds.Main.Theorem1

/-!
# Side claims of Lemma 1 and Theorem 1

The square-root witness of an isotropic trial function, the two remarks on the admissible class
`𝒰(χ_tr)` (a slab without voids whose class is empty, and voids that leave it non-empty), and the
phase functions named in Theorem 1 (2).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

private lemma measurable_transportExtinction {X : Type*} [MeasurableSpace X] (M : Medium X) :
    Measurable M.χtr :=
  M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul (M.measurable_g 1)))

private lemma exists_transportExtinction_le {X : Type*} [MeasurableSpace X] (M : Medium X) :
    ∃ C, ∀ x, M.χtr x ≤ C := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  refine ⟨2 * C, fun x => ?_⟩
  have h1 := M.ω₀_mem x
  have h2 := M.g_mem 1 x
  have h3 := M.χ_nonneg x
  have h4 := hC x
  have h5 : 1 - M.ω₀ x * M.g 1 x ≤ 2 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  calc M.χ x * (1 - M.ω₀ x * M.g 1 x) ≤ M.χ x * 2 := by gcongr
    _ ≤ 2 * C := by linarith

/-- Two commuting positive operators agree on every vector on which their squares agree. -/
private lemma eq_of_sq_apply_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R S : H →L[ℝ] H} (hR : R.IsPositive) (hS : S.IsPositive) (hc : ∀ f, R (S f) = S (R f))
    {f : H} (hf : R (R f) = S (S f)) : R f = S f := by
  set h := R f - S f with hh
  have h1 : R h + S h = 0 := by
    rw [hh, map_sub, map_sub, hf, hc]
    abel
  have h2 : ⟪R h, h⟫ + ⟪S h, h⟫ = 0 := by
    rw [← inner_add_left, h1, inner_zero_left]
  have h3 := hR.inner_nonneg_left h
  have h4 := hS.inner_nonneg_left h
  have h5 : R h = 0 := PositiveSqrt.apply_eq_zero hR (by linarith)
  have h6 : S h = 0 := PositiveSqrt.apply_eq_zero hS (by linarith)
  have h7 : ⟪h, h⟫ = 0 := by
    calc ⟪h, h⟫ = ⟪h, R f⟫ - ⟪h, S f⟫ := by rw [← inner_sub_right]
      _ = ⟪R h, f⟫ - ⟪S h, f⟫ := by
          rw [hR.inner_left_eq_inner_right, hS.inner_left_eq_inner_right]
      _ = 0 := by rw [h5, h6, inner_zero_left, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h7)

/-- Multiplication by a bounded non-negative function of the position is a positive operator. -/
private lemma exists_fst_mul_operator {X : Type*} [MeasurableSpace X] (m : Measure X) [SFinite m]
    {c : X → ℝ} (hc : Measurable c) (h0 : ∀ x, 0 ≤ c x) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    ∃ S : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb), S.IsPositive ∧
      ∀ f : Lp ℝ 2 (m.prod sphereProb), S f =ᵐ[m.prod sphereProb] fun q => c q.1 * f q := by
  have hmem : ∀ f : Lp ℝ 2 (m.prod sphereProb),
      MemLp (fun q : X × S2 => c q.1 * f q) 2 (m.prod sphereProb) := fun f =>
    Medium.memLp_fst_mul hc hC (Lp.memLp f)
  let S₀ : Lp ℝ 2 (m.prod sphereProb) →ₗ[ℝ] Lp ℝ 2 (m.prod sphereProb) :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f h => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f h] with q hq
        rw [hq, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a f] with q hq
        rw [hq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  have hS₀ : ∀ f, S₀ f =ᵐ[m.prod sphereProb] fun q => c q.1 * f q := fun f =>
    (hmem f).coeFn_toLp
  have hsymm : S₀.IsSymmetric := by
    intro f h
    rw [inner_Lp_eq _ _ (hS₀ f) (ae_eq_refl h), inner_Lp_eq _ _ (ae_eq_refl f) (hS₀ h)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  refine ⟨⟨S₀, hsymm.continuous⟩, (ContinuousLinearMap.isPositive_iff _).2 ⟨hsymm, fun f => ?_⟩,
    hS₀⟩
  change 0 ≤ ⟪S₀ f, f⟫
  rw [inner_Lp_eq _ _ (hS₀ f) (ae_eq_refl f)]
  refine integral_nonneg fun q => ?_
  change 0 ≤ c q.1 * f q * f q
  rw [mul_assoc]
  exact mul_nonneg (h0 _) (mul_self_nonneg _)

private lemma collision_fst_mul {X : Type*} [MeasurableSpace X] (M : Medium X) (c : X → ℝ)
    (f : X × S2 → ℝ) (q : X × S2) :
    M.collision (fun q => c q.1 * f q) q = c q.1 * M.collision f q := by
  have h : M.scatter (fun q => c q.1 * f q) q = c q.1 * M.scatter f q := by
    unfold Medium.scatter
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Ω => ?_)
    ring
  simp only [Medium.collision, h]
  ring

/-- The square of `Ω·w(x)` has the integral `⅓ ∫ |w|²`. -/
private lemma memLp_inner_direction {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m]
    {w : X → E3} (hw : AEStronglyMeasurable w m) (hint : Integrable (fun x => ‖w x‖ ^ 2) m) :
    MemLp (fun q : X × S2 => ⟪w q.1, (q.2 : E3)⟫) 2 (m.prod sphereProb) ∧
      ∫ q, ⟪w q.1, (q.2 : E3)⟫ ^ 2 ∂(m.prod sphereProb) = 1 / 3 * ∫ x, ‖w x‖ ^ 2 ∂m := by
  have hm : AEStronglyMeasurable (fun q : X × S2 => ⟪w q.1, (q.2 : E3)⟫) (m.prod sphereProb) :=
    hw.comp_fst.inner (by fun_prop)
  have hi : Integrable (fun q : X × S2 => ⟪w q.1, (q.2 : E3)⟫ ^ 2) (m.prod sphereProb) := by
    refine (integrable_prod_iff (hm.pow 2)).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact integrable_sphereProb_of_continuous (by fun_prop)
    · refine (hint.div_const 3).congr (Eventually.of_forall fun x => ?_)
      change ‖w x‖ ^ 2 / 3 = ∫ Ω : S2, ‖⟪w x, (Ω : E3)⟫ ^ 2‖ ∂sphereProb
      rw [← integral_inner_sq_sphereProb]
      refine integral_congr_ae (Eventually.of_forall fun Ω => ?_)
      exact (Real.norm_of_nonneg (sq_nonneg _)).symm
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hi, ?_⟩
  rw [integral_prod _ hi]
  simp only [integral_inner_sq_sphereProb]
  rw [integral_div]
  ring

/-- The witness of an isotropic trial function, over a general position space. The multiplication
by `√χ_tr` and the square root of the collision operator commute, and their squares agree on the
functions `Ω·w(x)`. -/
private lemma exists_primal_witness {X : Type*} [MeasurableSpace X] (M : Medium X)
    {m : Measure X} [SFinite m]
    {R : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb)}
    (hR : IsCollisionSqrt M (m.prod sphereProb) R) {du : X → E3} (hdu : MemLp du 2 m)
    (hvoid : ∀ᵐ x ∂m, M.χtr x = 0 → du x = 0)
    (hfin : Integrable (fun x => ‖du x‖ ^ 2 / M.χtr x) m) :
    ∃ r : Lp ℝ 2 (m.prod sphereProb), parity r =ᵐ[m.prod sphereProb] -r ∧
      R r =ᵐ[m.prod sphereProb] (fun q => ⟪du q.1, (q.2 : E3)⟫) ∧
      (∀ᵐ q ∂(m.prod sphereProb), M.χtr q.1 = 0 → r q = 0) ∧
      ‖r‖ ^ 2 = 1 / 3 * ∫ x, ‖du x‖ ^ 2 / M.χtr x ∂m := by
  obtain ⟨hpos, hsq⟩ := isCollisionSqrt_iff.1 hR
  have hK : (M.collisionL2 m).IsPositive := M.isPositive_collisionL2
  -- `R` commutes with every operator that commutes with the collision operator
  have hcomm : ∀ C, Commute C (M.collisionL2 m) → Commute C R := by
    obtain ⟨S₀, h1, h2, h3⟩ := PositiveSqrt.exists_commuting hK
    have h4 : R = S₀ := (PositiveSqrt.existsUnique hK).unique ⟨hpos, hsq⟩ ⟨h1, h2⟩
    rw [h4]
    exact h3
  -- the multiplication by `√χ_tr`
  have hχm := measurable_transportExtinction M
  obtain ⟨C, hC⟩ := exists_transportExtinction_le M
  obtain ⟨S, hS, hSa⟩ := exists_fst_mul_operator m (c := fun x => √(M.χtr x)) hχm.sqrt
    (fun x => Real.sqrt_nonneg _) (C := √C) (fun x => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hC x))
  have hSK : Commute S (M.collisionL2 m) := by
    ext1 f
    change S (M.collisionL2 m f) = M.collisionL2 m (S f)
    refine Lp.ext ((hSa _).trans ?_)
    refine EventuallyEq.trans ?_ (M.coeFn_collisionL2 (S f)).symm
    refine EventuallyEq.trans ?_ (M.collision_congr_ae (hSa f)).symm
    filter_upwards [M.coeFn_collisionL2 f] with q hq
    rw [hq]
    exact (collision_fst_mul M (fun x => √(M.χtr x)) f q).symm
  have hRS : ∀ f, R (S f) = S (R f) := fun f => (DFunLike.congr_fun (hcomm S hSK) f).symm
  -- the witness
  set w : X → E3 := fun x => (√(M.χtr x))⁻¹ • du x with hw
  have hwm : AEStronglyMeasurable w m :=
    hχm.sqrt.inv.aestronglyMeasurable.smul hdu.aestronglyMeasurable
  have hwn : ∀ x, ‖w x‖ ^ 2 = ‖du x‖ ^ 2 / M.χtr x := fun x => by
    rw [hw, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (M.χtr_nonneg x)]
    ring
  obtain ⟨hmem, hint⟩ := memLp_inner_direction hwm (by simpa only [hwn] using hfin)
  have hr := hmem.coeFn_toLp
  set r := hmem.toLp _
  have hSr : S r =ᵐ[m.prod sphereProb] fun q => ⟪du q.1, (q.2 : E3)⟫ := by
    filter_upwards [hSa r, hr, Medium.ae_fst hvoid] with q h1 h2 h3
    rw [h1, h2, hw, real_inner_smul_left]
    by_cases h0 : M.χtr q.1 = 0
    · simp [h3 h0]
    · have h4 : √(M.χtr q.1) ≠ 0 :=
        (Real.sqrt_pos.2 (lt_of_le_of_ne (M.χtr_nonneg _) (Ne.symm h0))).ne'
      field_simp
  have hRr : R r = S r := by
    refine eq_of_sq_apply_eq hpos hS hRS (Lp.ext ?_)
    refine (hR.sq r).trans ((M.collision_congr_ae hr).trans ?_)
    filter_upwards [hSa (S r), hSa r, hr] with q h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, Real.mul_self_sqrt (M.χtr_nonneg _)]
    simp only [Medium.collision, M.scatter_linear w, Medium.χtr]
    ring
  refine ⟨r, ?_, hRr ▸ hSr, ?_, ?_⟩
  · refine (parity_congr_ae hr).trans ?_
    filter_upwards [hr] with q hq
    rw [Pi.neg_apply, hq]
    simp only [parity, coe_neg_sphere, inner_neg_right]
  · filter_upwards [hr] with q hq h0
    rw [hq, hw]
    simp [h0]
  · rw [← real_inner_self_eq_norm_sq, inner_Lp_eq _ _ hr hr]
    simp only [← hwn]
    rw [← hint]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring

/-- **Lemma 1 (3), the witness of an isotropic trial function.** Let `w` be a square integrable
vector field, for example a gradient `∇ψ`, with `w = 0` almost everywhere on `{χ_tr = 0}` and
finite energy `∫ |w|²/χ_tr`. Then `Ω·w = K₋^{1/2} r` with an odd square integrable `r` that
vanishes on `{χ_tr = 0}`, and `‖r‖²` is one third of the energy. -/
theorem lemma1_primal_witness (D : Slab) (M : Medium SlabPos)
    {R : Lp ℝ 2 D.phase →L[ℝ] Lp ℝ 2 D.phase} (hR : IsCollisionSqrt M D.phase R)
    {du : SlabPos → E3} (hdu : MemLp du 2 D.posMeasure)
    (hvoid : ∀ᵐ x ∂D.posMeasure, M.χtr x = 0 → du x = 0)
    (hfin : Integrable (fun x => ‖du x‖ ^ 2 / M.χtr x) D.posMeasure) :
    ∃ r : Lp ℝ 2 D.phase, parity r =ᵐ[D.phase] -r ∧
      R r =ᵐ[D.phase] (fun q => ⟪du q.1, (q.2 : E3)⟫) ∧
      (∀ᵐ q ∂D.phase, M.χtr q.1 = 0 → r q = 0) ∧
      ‖r‖ ^ 2 = 1 / 3 * D.gradEnergy M du :=
  exists_primal_witness (m := D.posMeasure) M hR hdu hvoid hfin

/-- A conservative medium with isotropic scattering and a given extinction. -/
private def isotropicMedium (c : SlabPos → ℝ) (hc : Measurable c) (h0 : ∀ x, 0 ≤ c x)
    (hb : ∃ C, ∀ x, c x ≤ C) : Medium SlabPos where
  χ := c
  ω₀ := fun _ => 1
  p := fun _ _ => 1
  measurable_χ := hc
  measurable_ω₀ := measurable_const
  measurable_p := measurable_const
  χ_nonneg := h0
  χ_bounded := hb
  ω₀_mem := fun _ => ⟨zero_le_one, le_rfl⟩
  p_nonneg := fun _ _ _ => zero_le_one
  p_normalized := fun _ => by norm_num

private lemma isotropicMedium_χtr (c : SlabPos → ℝ) (hc : Measurable c) (h0 : ∀ x, 0 ≤ c x)
    (hb : ∃ C, ∀ x, c x ≤ C) (x : SlabPos) : (isotropicMedium c hc h0 hb).χtr x = c x := by
  have h : (isotropicMedium c hc h0 hb).g 1 x = 0 := by
    simp [Medium.g, isotropicMedium, legendreP_one]
  rw [Medium.χtr, h, mul_zero, sub_zero, mul_one]
  rfl

/-! ### Continuous and differentiable functions on the slab -/

private lemma isFiniteMeasure_periodCell (Lx Ly : ℝ) : IsFiniteMeasure (cellProb Lx Ly) := by
  rw [cellProb, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private lemma integrable_rectangle_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Integrable f ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma integrable_periodCell_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (Lx Ly : ℝ) : Integrable f (cellProb Lx Ly) := by
  rw [cellProb, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (integrable_rectangle_of_continuous hf Lx Ly).smul_measure ENNReal.ofReal_ne_top

private lemma integrable_slab_of_continuous (D : Slab) {f : SlabPos → ℝ} (hf : Continuous f) :
    Integrable f D.posMeasure := by
  have h : D.posMeasure = ENNReal.ofReal (1 / (D.Lx * D.Ly)) •
      volume.restrict ((Ioc 0 D.Lx ×ˢ Ioc 0 D.Ly) ×ˢ Ioo 0 D.L) := by
    rw [Slab.posMeasure, cellProb, Measure.prod_smul_left, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  rw [h]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set
      (prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioo_subset_Icc_self)

private lemma memLp_two_slab_of_continuous (D : Slab) {G : Type*} [NormedAddCommGroup G]
    {f : SlabPos → G} (hf : Continuous f) : MemLp f 2 D.posMeasure :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    (integrable_slab_of_continuous D (by fun_prop))

/-- The divergence theorem in the slab, for horizontally periodic `C¹` functions. -/
private lemma integral_slab_fderiv (D : Slab) {F : SlabPos → ℝ} (hF : ContDiff ℝ 1 F)
    (hx : ∀ x y z, F ((x + D.Lx, y), z) = F ((x, y), z))
    (hy : ∀ x y z, F ((x, y + D.Ly), z) = F ((x, y), z)) (e : E3) :
    ∫ p, fderiv ℝ F p (slabDir e) ∂D.posMeasure =
      e 2 * ((∫ y, F (y, D.L) ∂cellProb D.Lx D.Ly) - ∫ y, F (y, 0) ∂cellProb D.Lx D.Ly) := by
  have hc : ∀ w : SlabPos, Continuous fun p => fderiv ℝ F p w := fun w =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd : ∀ p : SlabPos, HasFDerivAt F (fderiv ℝ F p) p := fun p =>
    (hF.differentiable one_ne_zero p).hasFDerivAt
  have hfin := isFiniteMeasure_periodCell D.Lx D.Ly
  have h1 : ∫ p, fderiv ℝ F p ((1, 0), 0) ∂D.posMeasure = 0 := by
    have hi := integrable_slab_of_continuous D (hc ((1, 0), 0))
    rw [Slab.posMeasure] at hi ⊢
    rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    have hcz : Continuous fun y : ℝ × ℝ => fderiv ℝ F (y, z) ((1, 0), 0) :=
      (hc ((1, 0), 0)).comp (by fun_prop : Continuous fun y : ℝ × ℝ => (y, z))
    change ∫ y, fderiv ℝ F (y, z) ((1, 0), 0) ∂cellProb D.Lx D.Ly = 0
    rw [cellProb, integral_smul_measure, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ (integrable_rectangle_of_continuous hcz _ _)]
    refine smul_eq_zero_of_right _ (integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_))
    have hcx : Continuous fun x : ℝ => fderiv ℝ F ((x, y), z) ((1, 0), 0) :=
      hcz.comp (by fun_prop : Continuous fun x : ℝ => (x, y))
    change ∫ x in Ioc 0 D.Lx, fderiv ℝ F ((x, y), z) ((1, 0), 0) = 0
    rw [← intervalIntegral.integral_of_le D.Lx_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => F ((x, y), z)) (fun x _ => ?_)
        (hcx.intervalIntegrable _ _)]
    · have := hx 0 y z
      rw [zero_add] at this
      rw [this, sub_self]
    · exact (hd ((x, y), z)).comp_hasDerivAt x
        (((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x z))
  have h2 : ∫ p, fderiv ℝ F p ((0, 1), 0) ∂D.posMeasure = 0 := by
    have hi := integrable_slab_of_continuous D (hc ((0, 1), 0))
    rw [Slab.posMeasure] at hi ⊢
    rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    have hcz : Continuous fun y : ℝ × ℝ => fderiv ℝ F (y, z) ((0, 1), 0) :=
      (hc ((0, 1), 0)).comp (by fun_prop : Continuous fun y : ℝ × ℝ => (y, z))
    change ∫ y, fderiv ℝ F (y, z) ((0, 1), 0) ∂cellProb D.Lx D.Ly = 0
    rw [cellProb, integral_smul_measure, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod _ (integrable_rectangle_of_continuous hcz _ _)]
    refine smul_eq_zero_of_right _ (integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_))
    have hcy : Continuous fun y : ℝ => fderiv ℝ F ((x, y), z) ((0, 1), 0) :=
      hcz.comp (by fun_prop : Continuous fun y : ℝ => (x, y))
    change ∫ y in Ioc 0 D.Ly, fderiv ℝ F ((x, y), z) ((0, 1), 0) = 0
    rw [← intervalIntegral.integral_of_le D.Ly_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => F ((x, y), z)) (fun y _ => ?_)
        (hcy.intervalIntegrable _ _)]
    · have := hy x 0 z
      rw [zero_add] at this
      rw [this, sub_self]
    · exact (hd ((x, y), z)).comp_hasDerivAt y
        (((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y z))
  have h3 : ∫ p, fderiv ℝ F p ((0, 0), 1) ∂D.posMeasure =
      (∫ y, F (y, D.L) ∂cellProb D.Lx D.Ly) - ∫ y, F (y, 0) ∂cellProb D.Lx D.Ly := by
    have hi := integrable_slab_of_continuous D (hc ((0, 0), 1))
    have hFc := hF.continuous
    rw [Slab.posMeasure] at hi ⊢
    rw [integral_prod _ hi, ← integral_sub (integrable_periodCell_of_continuous (by fun_prop) _ _)
      (integrable_periodCell_of_continuous (by fun_prop) _ _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hcv : Continuous fun z : ℝ => fderiv ℝ F (y, z) ((0, 0), 1) :=
      (hc ((0, 0), 1)).comp (by fun_prop : Continuous fun z : ℝ => (y, z))
    change ∫ z in Ioo 0 D.L, fderiv ℝ F (y, z) ((0, 0), 1) = F (y, D.L) - F (y, 0)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le D.L_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => F (y, z)) (fun z _ => ?_)
        (hcv.intervalIntegrable _ _)]
    exact (hd (y, z)).comp_hasDerivAt z ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
  have hsum : ∀ p, fderiv ℝ F p (slabDir e) = e 0 * fderiv ℝ F p ((1, 0), 0) +
      e 1 * fderiv ℝ F p ((0, 1), 0) + e 2 * fderiv ℝ F p ((0, 0), 1) := fun p => by
    have h : slabDir e = e 0 • (((1, 0), 0) : SlabPos) + e 1 • (((0, 1), 0) : SlabPos) +
        e 2 • (((0, 0), 1) : SlabPos) := by
      simp [slabDir]
    rw [h, map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  have i1 := (integrable_slab_of_continuous D (hc ((1, 0), 0))).const_mul (e 0)
  have i2 := (integrable_slab_of_continuous D (hc ((0, 1), 0))).const_mul (e 1)
  have i3 := (integrable_slab_of_continuous D (hc ((0, 0), 1))).const_mul (e 2)
  have i12 : Integrable (fun p => e 0 * fderiv ℝ F p ((1, 0), 0) +
      e 1 * fderiv ℝ F p ((0, 1), 0)) D.posMeasure := i1.add i2
  simp only [hsum]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, h1, h2, h3]
  ring

/-- The gradient of a function on the slab. -/
def slabGrad (u : SlabPos → ℝ) (p : SlabPos) : E3 :=
  !₂[fderiv ℝ u p ((1, 0), 0), fderiv ℝ u p ((0, 1), 0), fderiv ℝ u p ((0, 0), 1)]

lemma inner_slabGrad (u : SlabPos → ℝ) (p : SlabPos) (e : E3) :
    ⟪slabGrad u p, e⟫ = fderiv ℝ u p (slabDir e) := by
  have h : slabDir e = e 0 • (((1, 0), 0) : SlabPos) + e 1 • (((0, 1), 0) : SlabPos) +
      e 2 • (((0, 0), 1) : SlabPos) := by
    simp [slabDir]
  rw [h, map_add, map_add, map_smul, map_smul, map_smul]
  simp [slabGrad, PiLp.inner_apply, Fin.sum_univ_three]

private lemma continuous_slabGrad {u : SlabPos → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (slabGrad u) := by
  have hc : ∀ w : SlabPos, Continuous fun p => fderiv ℝ u p w := fun w =>
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  unfold slabGrad
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hc _
  · exact hc _
  · exact hc _

/-- A horizontally periodic `C¹` function lies in `H¹`, with its own gradient and its own
boundary values. -/
lemma Slab.H1.of_contDiff (D : Slab) {u : SlabPos → ℝ} (hu : ContDiff ℝ 1 u)
    (hx : ∀ x y z, u ((x + D.Lx, y), z) = u ((x, y), z))
    (hy : ∀ x y z, u ((x, y + D.Ly), z) = u ((x, y), z)) :
    D.H1 u (slabGrad u) (fun y => u (y, 0)) (fun y => u (y, D.L)) := by
  have hc := hu.continuous
  have hcell : ∀ f : ℝ × ℝ → ℝ, Continuous f → MemLp f 2 (cellProb D.Lx D.Ly) := fun f hf =>
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      (integrable_periodCell_of_continuous (by fun_prop) _ _)
  refine ⟨memLp_two_slab_of_continuous D hc,
    memLp_two_slab_of_continuous D (continuous_slabGrad hu), hcell _ (by fun_prop),
    hcell _ (by fun_prop), fun v hv hvx hvy e => ?_⟩
  have h := integral_slab_fderiv D (hu.mul hv)
    (fun x y z => by simp only [hx, hvx]) (fun x y z => by simp only [hy, hvy]) e
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change u p * fderiv ℝ v p (slabDir e) + ⟪slabGrad u p, e⟫ * v p =
    fderiv ℝ (fun p => u p * v p) p (slabDir e)
  rw [inner_slabGrad, fderiv_fun_mul (hu.differentiable one_ne_zero p)
    (hv.differentiable one_ne_zero p)]
  change _ = u p * fderiv ℝ v p (slabDir e) + v p * fderiv ℝ u p (slabDir e)
  ring

/-! ### The slab with the extinction `x` -/

lemma cellProb_one_one :
    cellProb 1 1 = (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)) := by
  rw [cellProb, Measure.prod_restrict, ← Measure.volume_eq_prod]
  norm_num

/-- The smooth 1-periodic trial weights: they are at most `1/x` on `(0, 1)`, and close to `1/x` on
`(δ, 1/4)` for a small parameter `ε`. -/
private def onesidedPole (ε x : ℝ) : ℝ :=
  Real.smoothTransition (Real.sin (2 * Real.pi * x) / ε) * Real.sin (2 * Real.pi * x) /
    (ε + (1 - Real.cos (2 * Real.pi * x)))

private lemma onesidedPole_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (onesidedPole ε) := by
  have h1 : ContDiff ℝ 1 fun x : ℝ => Real.sin (2 * Real.pi * x) := by fun_prop
  have h2 : ContDiff ℝ 1 fun x : ℝ => ε + (1 - Real.cos (2 * Real.pi * x)) := by fun_prop
  have h3 : ContDiff ℝ 1 fun x : ℝ =>
      Real.smoothTransition (Real.sin (2 * Real.pi * x) / ε) :=
    (Real.smoothTransition.contDiff (n := 1)).comp (h1.div_const ε)
  refine (h3.mul h1).div h2 fun x => ?_
  have := Real.cos_le_one (2 * Real.pi * x)
  linarith

private lemma onesidedPole_periodic (ε x : ℝ) : onesidedPole ε (x + 1) = onesidedPole ε x := by
  unfold onesidedPole
  rw [mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma onesidedPole_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ onesidedPole ε x := by
  have h := Real.cos_le_one (2 * Real.pi * x)
  unfold onesidedPole
  refine div_nonneg ?_ (by linarith)
  rcases le_total (Real.sin (2 * Real.pi * x)) 0 with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1 hε.le), zero_mul]
  · exact mul_nonneg (Real.smoothTransition.nonneg _) h1

private lemma mul_onesidedPole_le {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * onesidedPole ε x ≤ 1 := by
  have h := Real.cos_le_one (2 * Real.pi * x)
  have hpi := Real.pi_pos
  unfold onesidedPole
  rcases le_total (Real.sin (2 * Real.pi * x)) 0 with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1 hε.le), zero_mul,
      zero_div, mul_zero]
    exact zero_le_one
  · have hhalf : x ≤ 1 / 2 := by
      by_contra hc
      push Not at hc
      have h2 : Real.sin (2 * Real.pi * x) = -Real.sin (2 * Real.pi * x - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      have h3 : 0 < Real.sin (2 * Real.pi * x - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith [hx.2])
      linarith
    have h2 : 2 * x ≤ Real.sin (Real.pi * x) := by
      have h3 := Real.mul_le_sin (x := Real.pi * x) (by have := hx.1; positivity) (by nlinarith)
      have h4 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
      rwa [h4] at h3
    have hs : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
      rw [← Real.sin_two_mul]
      ring_nf
    have hc : 1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.cos_sq']
      ring
    have hs0 : 0 ≤ Real.sin (Real.pi * x) := by linarith [hx.1]
    have h3 : x * Real.sin (2 * Real.pi * x) ≤ 1 - Real.cos (2 * Real.pi * x) := by
      rw [hs, hc]
      have h4 : x * Real.cos (Real.pi * x) ≤ Real.sin (Real.pi * x) := by
        have := Real.cos_le_one (Real.pi * x)
        nlinarith [hx.1]
      nlinarith
    rw [← mul_div_assoc, div_le_one (by linarith)]
    have h5 := Real.smoothTransition.le_one (Real.sin (2 * Real.pi * x) / ε)
    have h6 : 0 ≤ x * Real.sin (2 * Real.pi * x) := mul_nonneg hx.1.le h1
    nlinarith

private lemma onesidedPole_ge {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc δ (1 / 4)) :
    4 / 21 * x⁻¹ ≤ onesidedPole (δ ^ 2) x := by
  have hx0 : 0 < x := hδ.trans_le hx.1
  have hpi := Real.pi_pos
  have h1 : 4 * x ≤ Real.sin (2 * Real.pi * x) := by
    have h3 := Real.mul_le_sin (x := 2 * Real.pi * x) (by positivity) (by nlinarith [hx.2])
    have h4 : 2 / Real.pi * (2 * Real.pi * x) = 4 * x := by field_simp; ring
    rwa [h4] at h3
  have h2 : 1 - Real.cos (2 * Real.pi * x) ≤ 20 * x ^ 2 := by
    have h3 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x)
    have h4 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
    nlinarith [sq_nonneg x]
  have h3 : δ ^ 2 ≤ x ^ 2 := by
    have := hx.1
    gcongr
  have h4 := Real.cos_le_one (2 * Real.pi * x)
  have h5 : 0 < δ ^ 2 := by positivity
  have h6 : 1 ≤ Real.sin (2 * Real.pi * x) / δ ^ 2 := by
    rw [one_le_div h5]
    nlinarith [hx.1, hx.2]
  unfold onesidedPole
  rw [Real.smoothTransition.one_of_one_le h6, one_mul, le_div_iff₀ (by linarith)]
  have h7 : 4 / 21 * x⁻¹ * (21 * x ^ 2) = 4 * x := by field_simp
  calc 4 / 21 * x⁻¹ * (δ ^ 2 + (1 - Real.cos (2 * Real.pi * x)))
      ≤ 4 / 21 * x⁻¹ * (21 * x ^ 2) := by gcongr; linarith
    _ ≤ _ := h7.trans_le h1

/-- The mean of the trial weights over a period is not bounded. -/
private lemma exists_onesidedPole_integral_gt (E : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ E < ∫ x in (0 : ℝ)..1, onesidedPole ε x := by
  set K : ℝ := 21 / 4 * (|E| + 1) with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := 1 / 4 * Real.exp (-K) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    have : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hcont := (onesidedPole_contDiff (ε := δ ^ 2) (by positivity)).continuous
  refine ⟨δ ^ 2, by positivity, ?_⟩
  have h1 : ∫ x in δ..(1 / 4), onesidedPole (δ ^ 2) x ≤ ∫ x in (0 : ℝ)..1, onesidedPole (δ ^ 2) x :=
    intervalIntegral.integral_mono_interval hδ0.le hδ1 (by norm_num)
      (Eventually.of_forall fun x => onesidedPole_nonneg (by positivity) x)
      (hcont.intervalIntegrable _ _)
  have h2 : ∫ x in δ..(1 / 4), 4 / 21 * x⁻¹ ≤ ∫ x in δ..(1 / 4), onesidedPole (δ ^ 2) x := by
    refine intervalIntegral.integral_mono_on hδ1 ?_ (hcont.intervalIntegrable _ _)
      fun x hx => onesidedPole_ge hδ0 hx
    refine (ContinuousOn.intervalIntegrable fun x hx => ?_).const_mul _
    rw [uIcc_of_le hδ1] at hx
    exact (continuousAt_inv₀ (hδ0.trans_le hx.1).ne').continuousWithinAt
  have h3 : ∫ x in δ..(1 / 4), 4 / 21 * x⁻¹ = |E| + 1 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ0 (by norm_num)]
    have : (1 / 4 : ℝ) / δ = Real.exp K := by
      rw [hδ, Real.exp_neg]
      field_simp
    rw [this, Real.log_exp, hK]
    ring
  have := le_abs_self E
  linarith

private lemma measureReal_unit_univ : (volume.restrict (Ioo (0 : ℝ) 1)).real univ = 1 := by
  simp [Measure.real]

private lemma measureReal_unit_univ' : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by
  simp [Measure.real]

private lemma integral_unitCell_fst (f : ℝ → ℝ) :
    ∫ y, f y.1 ∂cellProb 1 1 = ∫ x in (0 : ℝ)..1, f x := by
  rw [cellProb_one_one, integral_fun_fst, measureReal_unit_univ', one_smul,
    intervalIntegral.integral_of_le zero_le_one]

private lemma integral_unitSlab_fst (f : ℝ → ℝ) :
    ∫ x, f x.1.1 ∂unitSlab.posMeasure = ∫ x in (0 : ℝ)..1, f x := by
  have := isFiniteMeasure_periodCell 1 1
  change ∫ x : (ℝ × ℝ) × ℝ, f x.1.1 ∂(cellProb 1 1).prod (volume.restrict (Ioo (0 : ℝ) 1)) = _
  rw [integral_fun_fst (fun y : ℝ × ℝ => f y.1), measureReal_unit_univ, one_smul,
    integral_unitCell_fst]

private lemma ae_unitSlab_fst_mem : ∀ᵐ x ∂unitSlab.posMeasure, x.1.1 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), x ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx hx1
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  have h2 : ∀ᵐ y ∂cellProb 1 1, y.1 ∈ Ioo (0 : ℝ) 1 := by
    rw [cellProb_one_one]
    exact Measure.quasiMeasurePreserving_fst.ae h1
  exact Measure.quasiMeasurePreserving_fst.ae h2

/-- No finite-energy potential exists for an extinction that is `x` on the unit cube. -/
private lemma no_potential_of_linear (M : Medium SlabPos)
    (hM : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y z, M.χtr ((x, y), z) = x) :
    ¬ ∃ u du, unitSlab.Potential M u du := by
  rintro ⟨u, du, hu⟩
  obtain ⟨ε, hε, hE⟩ := exists_onesidedPole_integral_gt (unitSlab.gradEnergy M du)
  have hC := onesidedPole_contDiff hε
  set V := onesidedPole ε with hV
  -- the weak derivative along `z`, tested with `V`
  have hgreen := hu.mem_H1.green (fun x => V x.1.1) (by fun_prop)
    (fun x y z => onesidedPole_periodic ε x) (fun x y z => rfl) (EuclideanSpace.single 2 1)
  have hd : ∀ x : SlabPos, fderiv ℝ (fun x : SlabPos => V x.1.1) x
      (slabDir (EuclideanSpace.single 2 1)) = 0 := fun x => by
    have h1 : HasFDerivAt (fun x : SlabPos => V x.1.1)
        ((fderiv ℝ V x.1.1).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) x :=
      HasFDerivAt.comp (g := V) (f := fun x : SlabPos => x.1.1) x
        (hC.differentiable one_ne_zero x.1.1).hasFDerivAt
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
    rw [h1.fderiv]
    simp [slabDir]
  simp only [hd, mul_zero, zero_add, zero_mul, integral_zero, sub_zero, one_mul] at hgreen
  have he : (EuclideanSpace.single 2 1 : E3) 2 = 1 := by simp
  rw [he, one_mul] at hgreen
  have hcell : ∫ y, V y.1 ∂cellProb unitSlab.Lx unitSlab.Ly = ∫ x in (0 : ℝ)..1, V x :=
    integral_unitCell_fst V
  rw [hcell] at hgreen
  -- the energy bounds the mean of `V`
  have hVc : Continuous fun x : SlabPos => V x.1.1 := hC.continuous.comp (by fun_prop)
  have hVi : Integrable (fun x : SlabPos => V x.1.1) unitSlab.posMeasure :=
    integrable_slab_of_continuous _ hVc
  have hgi := (hu.finite.const_mul (1 / 2)).add (hVi.const_mul (1 / 2))
  have hb : ∀ᵐ x ∂unitSlab.posMeasure, ‖⟪du x, EuclideanSpace.single 2 1⟫ * V x.1.1‖ ≤
      1 / 2 * (‖du x‖ ^ 2 / M.χtr x) + 1 / 2 * V x.1.1 := by
    filter_upwards [ae_unitSlab_fst_mem] with x hx
    have h1 : M.χtr x = x.1.1 := hM _ hx x.1.2 x.2
    have h2 := onesidedPole_nonneg hε x.1.1
    have h3 := mul_onesidedPole_le hε hx
    have h4 : |⟪du x, (EuclideanSpace.single 2 1 : E3)⟫| ≤ ‖du x‖ := by
      simpa using abs_real_inner_le_norm (du x) (EuclideanSpace.single 2 1 : E3)
    have hx0 : 0 < x.1.1 := hx.1
    rw [← hV] at h2 h3
    rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h2]
    refine (mul_le_mul_of_nonneg_right h4 h2).trans ?_
    have h5 : 1 / 2 * (‖du x‖ ^ 2 / x.1.1) + 1 / 2 * V x.1.1 - ‖du x‖ * V x.1.1 =
        ((‖du x‖ - x.1.1 * V x.1.1) ^ 2 + x.1.1 * V x.1.1 * (1 - x.1.1 * V x.1.1)) /
          (2 * x.1.1) := by
      field_simp
      ring
    have h6 : 0 ≤ ((‖du x‖ - x.1.1 * V x.1.1) ^ 2 +
        x.1.1 * V x.1.1 * (1 - x.1.1 * V x.1.1)) / (2 * x.1.1) :=
      div_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg hx0.le h2) (by linarith))) (by linarith)
    linarith
  have hle : ∫ x, ⟪du x, EuclideanSpace.single 2 1⟫ * V x.1.1 ∂unitSlab.posMeasure ≤
      ∫ x, (1 / 2 * (‖du x‖ ^ 2 / M.χtr x) + 1 / 2 * V x.1.1) ∂unitSlab.posMeasure := by
    refine integral_mono_ae (hgi.mono' ?_ hb) hgi ?_
    · exact (hu.mem_H1.memLp_grad.aestronglyMeasurable.inner aestronglyMeasurable_const).mul
        hVc.aestronglyMeasurable
    · filter_upwards [hb] with x hx
      exact (le_abs_self _).trans hx
  rw [integral_add (hu.finite.const_mul _) (hVi.const_mul _), integral_const_mul,
    integral_const_mul, hgreen, integral_unitSlab_fst V] at hle
  unfold Slab.gradEnergy at hE
  linarith

/-- **Theorem 1, no vacuum is not sufficient for `τ_tr^eff > 0`.** There is a conservative
medium with `χ_tr = x` on the open unit cube, so positive there and almost everywhere on the periodic
slab, whose admissible class is empty, and `τ_tr^eff = 0`. -/
theorem linear_opacity_no_potential :
    ∃ M : Medium SlabPos, M.Conservative ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y z, M.χtr ((x, y), z) = x) ∧
      (∀ᵐ x ∂unitSlab.posMeasure, M.χtr x ≠ 0) ∧
      (¬ ∃ u du, unitSlab.Potential M u du) ∧ unitSlab.tauEff M = 0 := by
  have hc : Measurable fun x : SlabPos => Int.fract x.1.1 :=
    measurable_fract.comp (measurable_fst.comp measurable_fst)
  set M := isotropicMedium (fun x => Int.fract x.1.1) hc (fun x => Int.fract_nonneg _)
    ⟨1, fun x => (Int.fract_lt_one _).le⟩ with hMdef
  have hM : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y z, M.χtr ((x, y), z) = x := fun x hx y z => by
    rw [hMdef, isotropicMedium_χtr]
    exact Int.fract_eq_self.2 ⟨hx.1.le, hx.2⟩
  have hno := no_potential_of_linear M hM
  refine ⟨M, fun _ => rfl, hM, ?_, hno, ?_⟩
  · filter_upwards [ae_unitSlab_fst_mem] with x hx
    rw [show x = ((x.1.1, x.1.2), x.2) from rfl, hM _ hx]
    exact hx.1.ne'
  · have h : {e | ∃ u du, unitSlab.Potential M u du ∧ e = unitSlab.gradEnergy M du} = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro e ⟨u, du, h, -⟩
      exact hno ⟨u, du, h⟩
    rw [Slab.tauEff, h, Real.sInf_empty, inv_zero]

/-- **Theorem 1, a sufficient condition for `τ_tr^eff > 0`.** `χ_tr ≥ χmin > 0` outside inclusions
`V`, for example vacuum, that have an `H¹` potential with trace `0` on `z = 0`, trace `1` on `z =
L` and `∇u = 0` almost everywhere on `V`. -/
theorem tauEff_pos_of_inclusions (D : Slab) (M : Medium SlabPos) {V : Set SlabPos} {χmin : ℝ}
    (h0 : 0 < χmin) (hV : ∀ᵐ x ∂D.posMeasure, x ∉ V → χmin ≤ M.χtr x)
    {u : SlabPos → ℝ} {du : SlabPos → E3} (hu : D.H1 u du (fun _ => 0) (fun _ => 1))
    (hdu : ∀ᵐ x ∂D.posMeasure, x ∈ V → du x = 0) : 0 < D.tauEff M := by
  have hm := hu.memLp_grad.aestronglyMeasurable
  refine (tauEff_pos_iff D M).2 ⟨u, du, hu, ?_, ?_⟩
  · filter_upwards [hV, hdu] with x h1 h2 h3
    by_contra h4
    exact absurd (h1 fun hx => h4 (h2 hx)) (by rw [h3]; exact not_le.2 h0)
  · refine (((memLp_two_iff_integrable_sq_norm hm).1 hu.memLp_grad).div_const χmin).mono'
      ((hm.norm.pow 2).aemeasurable.div
        (measurable_transportExtinction M).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hV, hdu] with x h1 h2
    have h3 := M.χtr_nonneg x
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : x ∈ V
    · simp [h2 hx]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) h0 (h1 hx)

/-! ### The slab with staggered voids -/

/-- The staggered vacuum blocks `{0 < x < 1/4, z < 1/2}` and `{1/2 < x < 3/4, z > 1/2}`, continued
with period `1` in `x`. -/
private def staggeredVoids : Set SlabPos :=
  {p | (Int.fract p.1.1 < 1 / 4 ∧ p.2 < 1 / 2) ∨
    ((1 / 2 < Int.fract p.1.1 ∧ Int.fract p.1.1 < 3 / 4) ∧ 1 / 2 < p.2)}

private lemma measurableSet_staggeredVoids : MeasurableSet staggeredVoids := by
  have hf : Measurable fun p : SlabPos => Int.fract p.1.1 :=
    measurable_fract.comp (measurable_fst.comp measurable_fst)
  exact ((measurableSet_lt hf measurable_const).inter
    (measurableSet_lt measurable_snd measurable_const)).union
    (((measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)).inter
      (measurableSet_lt measurable_const measurable_snd))

/-- A smooth function of period `1` that is `-1/4` on `[0, 1/4]` and `1/4` on `[1/2, 3/4]`. -/
private def staggerShift (x : ℝ) : ℝ :=
  1 / 2 * Real.smoothTransition (Real.cos (2 * Real.pi * (x - 5 / 8)) + 1 / 2) - 1 / 4

private lemma staggerShift_mem (x : ℝ) : staggerShift x ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
  have h1 := Real.smoothTransition.nonneg (Real.cos (2 * Real.pi * (x - 5 / 8)) + 1 / 2)
  have h2 := Real.smoothTransition.le_one (Real.cos (2 * Real.pi * (x - 5 / 8)) + 1 / 2)
  unfold staggerShift
  constructor <;> linarith

private lemma half_le_cos {y : ℝ} (hy : |y| ≤ 1 / 8) : 1 / 2 ≤ Real.cos (2 * Real.pi * y) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * y)
  have h2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h3 : y ^ 2 ≤ 1 / 64 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  have h4 : Real.pi ^ 2 * y ^ 2 ≤ 10 * (1 / 64) := by gcongr
  nlinarith

private lemma staggerShift_eq_neg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    staggerShift x = -(1 / 4) := by
  have h1 := half_le_cos (y := x - 1 / 8) (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h2 : Real.cos (2 * Real.pi * (x - 5 / 8)) = -Real.cos (2 * Real.pi * (x - 1 / 8)) := by
    rw [← Real.cos_sub_pi]
    ring_nf
  rw [staggerShift, h2, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma staggerShift_eq_pos {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    staggerShift x = 1 / 4 := by
  have h1 := half_le_cos (y := x - 5 / 8) (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [staggerShift, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- A smooth potential that is constant in every one of the staggered blocks. -/
private def staggerPotential (p : SlabPos) : ℝ :=
  Real.smoothTransition (2 * (p.2 + staggerShift p.1.1) - 1 / 2)

private lemma staggerPotential_contDiff : ContDiff ℝ 1 staggerPotential := by
  have h1 : ContDiff ℝ 1 staggerShift := by
    have h : ContDiff ℝ 1 fun x : ℝ => Real.cos (2 * Real.pi * (x - 5 / 8)) + 1 / 2 := by fun_prop
    exact (contDiff_const.mul ((Real.smoothTransition.contDiff (n := 1)).comp h)).sub contDiff_const
  have h2 : ContDiff ℝ 1 fun p : SlabPos => 2 * (p.2 + staggerShift p.1.1) - 1 / 2 := by
    have h3 : ContDiff ℝ 1 fun p : SlabPos => staggerShift p.1.1 :=
      h1.comp (contDiff_fst.comp contDiff_fst)
    exact (contDiff_const.mul (contDiff_snd.add h3)).sub contDiff_const
  exact (Real.smoothTransition.contDiff (n := 1)).comp h2

private lemma staggerPotential_H1 :
    unitSlab.H1 staggerPotential (slabGrad staggerPotential) (fun _ => 0) (fun _ => 1) := by
  have h := Slab.H1.of_contDiff unitSlab staggerPotential_contDiff (fun x y z => ?_)
    (fun x y z => rfl)
  · have h0 : (fun y => staggerPotential (y, 0)) = fun _ => 0 := funext fun y =>
      Real.smoothTransition.zero_of_nonpos (by
        have := (staggerShift_mem y.1).2
        change 2 * (0 + staggerShift y.1) - 1 / 2 ≤ 0
        linarith)
    have h1 : (fun y => staggerPotential (y, unitSlab.L)) = fun _ => 1 := funext fun y =>
      Real.smoothTransition.one_of_one_le (by
        have := (staggerShift_mem y.1).1
        change 1 ≤ 2 * (1 + staggerShift y.1) - 1 / 2
        linarith)
    rwa [h0, h1] at h
  · have h1 : staggerShift (x + 1) = staggerShift x := by
      unfold staggerShift
      rw [show 2 * Real.pi * (x + 1 - 5 / 8) = 2 * Real.pi * (x - 5 / 8) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    change staggerPotential ((x + 1, y), z) = _
    simp only [staggerPotential, h1]

lemma slabGrad_eq_zero_of_eventuallyEq {u : SlabPos → ℝ} {p : SlabPos} {c : ℝ}
    (h : u =ᶠ[𝓝 p] fun _ => c) : slabGrad u p = 0 := by
  have h1 : fderiv ℝ u p = 0 := by
    rw [h.fderiv_eq]
    exact fderiv_const_apply c
  ext i
  fin_cases i <;> simp [slabGrad, h1]

private lemma slabGrad_staggerPotential {p : SlabPos} (hx : p.1.1 ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ staggeredVoids) : slabGrad staggerPotential p = 0 := by
  have hf : Int.fract p.1.1 = p.1.1 := Int.fract_eq_self.2 ⟨hx.1.le, hx.2⟩
  have hc : Continuous fun p : SlabPos => p.1.1 := by fun_prop
  rcases hp with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · rw [hf] at h1
    refine slabGrad_eq_zero_of_eventuallyEq (c := 0) ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hx.1,
      (isOpen_lt hc continuous_const).mem_nhds h1,
      (isOpen_lt continuous_snd continuous_const).mem_nhds h2] with q q1 q2 q3
    have q4 : staggerShift q.1.1 = -(1 / 4) := staggerShift_eq_neg ⟨le_of_lt q1, le_of_lt q2⟩
    have q5 : q.2 < 1 / 2 := q3
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [q4]
    linarith
  · rw [hf] at h1 h2
    refine slabGrad_eq_zero_of_eventuallyEq (c := 1) ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h1,
      (isOpen_lt hc continuous_const).mem_nhds h2,
      (isOpen_lt continuous_const continuous_snd).mem_nhds h3] with q q1 q2 q3
    have q4 : staggerShift q.1.1 = 1 / 4 := staggerShift_eq_pos ⟨le_of_lt q1, le_of_lt q2⟩
    have q5 : 1 / 2 < q.2 := q3
    refine Real.smoothTransition.one_of_one_le ?_
    rw [q4]
    linarith

private lemma cellProb_strip_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < cellProb 1 1 (Ioo a b ×ˢ univ) := by
  have h : Ioo a b ∩ Ioc 0 1 = Ioo a b :=
    inter_eq_left.2 fun x hx => ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [cellProb_one_one, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, h,
    Measure.restrict_apply_univ, Real.volume_Ioo, Real.volume_Ioc]
  simp [hab]

/-- Where the coefficient vanishes on a set of positive measure of a layer, the harmonic mean of
the layer is `0`. -/
lemma layerHarmonic_eq_zero {Lx Ly : ℝ} {f : SlabPos → ℝ} (hf : Measurable f) {z : ℝ}
    (h : 0 < cellProb Lx Ly {y | f (y, z) = 0}) : layerHarmonic Lx Ly f z = 0 := by
  have hm : Measurable fun y : ℝ × ℝ => (ENNReal.ofReal (f (y, z)))⁻¹ :=
    (hf.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.inv
  have h1 : ∫⁻ y, (ENNReal.ofReal (f (y, z)))⁻¹ ∂cellProb Lx Ly = ∞ := by
    refine lintegral_eq_top_of_measure_eq_top_ne_zero hm.aemeasurable
      (h.trans_le (measure_mono fun y hy => ?_)).ne'
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hy, ENNReal.ofReal_zero, ENNReal.inv_zero]
  rw [layerHarmonic, h1, ENNReal.inv_top, ENNReal.toReal_zero]

/-- **Theorem 1, `τ_tr^eff > 0` with `τ_{tr,H} = 0`.** In the unit slab there is a conservative
medium for which every layer except possibly `z = 1/2` meets the vacuum in a set of positive
measure, so that the harmonic depth is `0`, but the homogenized resistance is positive. -/
theorem exists_tauH_eq_zero_tauEff_pos :
    ∃ M : Medium SlabPos, M.Conservative ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, z ≠ 1 / 2 → 0 < cellProb 1 1 {y | M.χtr (y, z) = 0}) ∧
      unitSlab.tauH M = 0 ∧ 0 < unitSlab.tauEff M := by
  classical
  have hc : Measurable fun p : SlabPos => if p ∈ staggeredVoids then (0 : ℝ) else 1 :=
    Measurable.ite measurableSet_staggeredVoids measurable_const measurable_const
  set M := isotropicMedium (fun p => if p ∈ staggeredVoids then (0 : ℝ) else 1) hc
    (fun p => by split_ifs <;> norm_num) ⟨1, fun p => by split_ifs <;> norm_num⟩ with hMdef
  have hM : ∀ p, M.χtr p = if p ∈ staggeredVoids then (0 : ℝ) else 1 := fun p => by
    rw [hMdef, isotropicMedium_χtr]
  have hpos : ∀ z ∈ Ioo (0 : ℝ) 1, z ≠ 1 / 2 → 0 < cellProb 1 1 {y | M.χtr (y, z) = 0} := by
    intro z hz hz2
    rcases lt_or_gt_of_ne hz2 with h | h
    · refine (cellProb_strip_pos (a := 0) (b := 1 / 4) le_rfl (by norm_num) (by norm_num)).trans_le
        (measure_mono fun y hy => ?_)
      have hf : Int.fract y.1 = y.1 :=
        Int.fract_eq_self.2 ⟨hy.1.1.le, hy.1.2.trans (by norm_num)⟩
      have hmem : (y, z) ∈ staggeredVoids := Or.inl ⟨by rw [hf]; exact hy.1.2, h⟩
      rw [mem_ofPred_eq, hM, ite_eq_left hmem]
    · refine (cellProb_strip_pos (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num)).trans_le (measure_mono fun y hy => ?_)
      have hf : Int.fract y.1 = y.1 :=
        Int.fract_eq_self.2 ⟨by linarith [hy.1.1], hy.1.2.trans (by norm_num)⟩
      have hmem : (y, z) ∈ staggeredVoids :=
        Or.inr ⟨⟨by rw [hf]; exact hy.1.1, by rw [hf]; exact hy.1.2⟩, h⟩
      rw [mem_ofPred_eq, hM, ite_eq_left hmem]
  have hχm : Measurable M.χtr := by
    have : M.χtr = fun p => if p ∈ staggeredVoids then (0 : ℝ) else 1 := funext hM
    rw [this]
    exact hc
  refine ⟨M, fun _ => rfl, hpos, ?_, ?_⟩
  · refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ), Measure.ae_ne volume (1 : ℝ)]
      with z h2 h1 hz
    rw [uIoc_of_le unitSlab.L_pos.le] at hz
    exact layerHarmonic_eq_zero hχm (hpos z ⟨hz.1, lt_of_le_of_ne hz.2 h1⟩ h2)
  · refine tauEff_pos_of_inclusions unitSlab M (V := staggeredVoids) (χmin := 1) one_pos ?_
      staggerPotential_H1 ?_
    · refine Eventually.of_forall fun p hp => ?_
      rw [hM, ite_eq_right hp]
    · filter_upwards [ae_unitSlab_fst_mem] with p hp hV
      exact slabGrad_staggerPotential hp hV

/-! ### Named phase functions -/

private lemma henyeyGreenstein_denom_pos {g t : ℝ} (hg : |g| < 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < 1 + g ^ 2 - 2 * g * t := by
  have h1 : |g * t| ≤ |g| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ht)
  have h2 := le_abs_self (g * t)
  have h3 : 0 < (1 - |g|) ^ 2 := by
    have : 0 < 1 - |g| := by linarith
    positivity
  have h4 := sq_abs g
  nlinarith

private lemma continuousOn_henyeyGreensteinPhase {g : ℝ} (hg : |g| < 1) :
    ContinuousOn (henyeyGreensteinPhase g) (uIcc (-1 : ℝ) 1) := by
  rw [uIcc_of_le (by norm_num)]
  unfold henyeyGreensteinPhase
  refine ContinuousOn.div continuousOn_const (ContinuousOn.rpow_const (by fun_prop) fun t ht => ?_)
    fun t ht => ?_
  · exact Or.inl (henyeyGreenstein_denom_pos hg ht).ne'
  · exact (Real.rpow_pos_of_pos (henyeyGreenstein_denom_pos hg ht) _).ne'

private lemma intervalIntegrable_henyeyGreenstein_mul {g : ℝ} (hg : |g| < 1) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun t => henyeyGreensteinPhase g t * f t) volume (-1) 1 :=
  ((continuousOn_henyeyGreensteinPhase hg).mul hf.continuousOn).intervalIntegrable

/-- Integration by parts against the Henyey-Greenstein phase function `H`: with
`D = 1 + g² - 2 g t` one has `((1 - g²) D^{-1/2} P)' = H (D P' + g P)`. -/
private lemma henyeyGreenstein_by_parts {g : ℝ} (hg : |g| < 1) (P : Polynomial ℝ) :
    ∫ t in (-1 : ℝ)..1, henyeyGreensteinPhase g t *
        ((1 + g ^ 2 - 2 * g * t) * P.derivative.eval t + g * P.eval t) =
      (1 + g) * P.eval 1 - (1 - g) * P.eval (-1) := by
  have hder : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => (1 - g ^ 2) * (1 + g ^ 2 - 2 * g * t) ^ (-(1 / 2) : ℝ) * P.eval t)
        (henyeyGreensteinPhase g t *
          ((1 + g ^ 2 - 2 * g * t) * P.derivative.eval t + g * P.eval t)) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have hD := henyeyGreenstein_denom_pos hg ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + g ^ 2 - 2 * g * t) (-(2 * g)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * g)).const_sub (1 + g ^ 2)
    have h2 := h1.rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl hD.ne')
    have h3 := (h2.const_mul (1 - g ^ 2)).mul (P.hasDerivAt t)
    refine h3.congr_deriv ?_
    have e1 : (1 + g ^ 2 - 2 * g * t) ^ ((-(1 / 2) : ℝ) - 1) =
        ((1 + g ^ 2 - 2 * g * t) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hD.le]
      norm_num
    have e2 : (1 + g ^ 2 - 2 * g * t) ^ (-(1 / 2) : ℝ) =
        (1 + g ^ 2 - 2 * g * t) * ((1 + g ^ 2 - 2 * g * t) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hD.le, ← Real.rpow_one_add' hD.le (by norm_num)]
      norm_num
    rw [e1, e2, henyeyGreensteinPhase, div_eq_mul_inv]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (intervalIntegrable_henyeyGreenstein_mul hg (by fun_prop))]
  obtain ⟨hg1, hg2⟩ := abs_lt.1 hg
  have hp : ∀ s : ℝ, 0 < s → (s ^ 2) ^ (-(1 / 2) : ℝ) = s⁻¹ := fun s hs => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one]
  have h1 : (1 + g ^ 2 - 2 * g * 1) ^ (-(1 / 2) : ℝ) = (1 - g)⁻¹ := by
    rw [← hp _ (by linarith)]
    ring_nf
  have h2 : (1 + g ^ 2 - 2 * g * (-1)) ^ (-(1 / 2) : ℝ) = (1 + g)⁻¹ := by
    rw [← hp _ (by linarith)]
    ring_nf
  have h3 : 1 - g ≠ 0 := by linarith
  have h4 : 1 + g ≠ 0 := by linarith
  simp only [h1, h2]
  field_simp
  ring

/-- The Legendre moments of the Henyey-Greenstein phase function are `g_ℓ = g^ℓ`, for `|g| < 1`. -/
theorem henyeyGreenstein_moment {g : ℝ} (hg : |g| < 1) (l : ℕ) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, henyeyGreensteinPhase g t * (legendreP l).eval t = g ^ l := by
  have hint : ∀ l, IntervalIntegrable
      (fun t => henyeyGreensteinPhase g t * (legendreP l).eval t) volume (-1) 1 := fun l =>
    intervalIntegrable_henyeyGreenstein_mul hg (by fun_prop)
  set m : ℕ → ℝ := fun l =>
    ∫ t in (-1 : ℝ)..1, henyeyGreensteinPhase g t * (legendreP l).eval t with hm
  change 1 / 2 * m l = g ^ l
  rcases eq_or_ne g 0 with rfl | h0
  · have h := integral_legendreP_mul 0 l
    have h1 : m l = ∫ t in (-1 : ℝ)..1, (legendreP 0).eval t * (legendreP l).eval t := by
      simp [hm, henyeyGreensteinPhase, legendreP_zero]
    rw [h1, h]
    rcases l with - | l <;> simp
  -- the first two moments
  have hm0 : g * m 0 = 2 * g := by
    have h := henyeyGreenstein_by_parts hg 1
    simp only [Polynomial.derivative_one, Polynomial.eval_zero, mul_zero, zero_add,
      Polynomial.eval_one, mul_one] at h
    have h1 : g * m 0 = ∫ t in (-1 : ℝ)..1, henyeyGreensteinPhase g t * g := by
      simp only [hm, legendreP_zero, Polynomial.eval_one, mul_one]
      rw [intervalIntegral.integral_mul_const, mul_comm]
    rw [h1, h]
    ring
  have hm1 : (1 + g ^ 2) * m 0 - g * m 1 = 2 := by
    have h := henyeyGreenstein_by_parts hg Polynomial.X
    have h1 : (1 + g ^ 2) * m 0 - g * m 1 = ∫ t in (-1 : ℝ)..1, henyeyGreensteinPhase g t *
        ((1 + g ^ 2 - 2 * g * t) * (Polynomial.derivative Polynomial.X).eval t
          + g * Polynomial.X.eval t) := by
      simp only [hm]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hint 0).const_mul _) ((hint 1).const_mul _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [legendreP_zero, legendreP_one, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.derivative_X]
      ring
    rw [h1, h]
    simp only [Polynomial.eval_X]
    ring
  -- the recursion of the moments
  have hrec : ∀ l, (1 + g ^ 2) * m (l + 1) - g * m (l + 2) - g * m l = 0 := by
    intro l
    have h := henyeyGreenstein_by_parts hg (legendreP (l + 2) - legendreP l)
    have hb : (legendreP (l + 2) - legendreP l).eval (-1) = 0 := by
      have h1 := legendreP_eval_neg (l + 2) 1
      have h2 := legendreP_eval_neg l 1
      rw [legendreP_eval_one] at h1 h2
      rw [Polynomial.eval_sub, h1, h2, pow_add]
      ring
    have hb' : (legendreP (l + 2) - legendreP l).eval 1 = 0 := by
      rw [Polynomial.eval_sub, legendreP_eval_one, legendreP_eval_one, sub_self]
    rw [hb, hb'] at h
    have h1 : (2 * (l : ℝ) + 3) * ((1 + g ^ 2) * m (l + 1) - g * m (l + 2) - g * m l) =
        ∫ t in (-1 : ℝ)..1, henyeyGreensteinPhase g t *
          ((1 + g ^ 2 - 2 * g * t) *
              (Polynomial.derivative (legendreP (l + 2) - legendreP l)).eval t
            + g * (legendreP (l + 2) - legendreP l).eval t) := by
      simp only [hm]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hint _).const_mul _) ((hint _).const_mul _),
        ← intervalIntegral.integral_sub (((hint _).const_mul _).sub ((hint _).const_mul _))
          ((hint _).const_mul _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hB := congrArg (Polynomial.eval t) (legendreP_bonnet l)
      have hD1 := congrArg (Polynomial.eval t) (derivative_legendreP_succ (l + 1))
      have hD2 := congrArg (Polynomial.eval t) (X_mul_derivative_legendreP_succ l)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_add, Nat.cast_add, Nat.cast_one] at hB hD1 hD2
      have hD : (Polynomial.derivative (legendreP (l + 2) - legendreP l)).eval t =
          (2 * (l : ℝ) + 3) * (legendreP (l + 1)).eval t := by
        rw [Polynomial.derivative_sub, Polynomial.eval_sub, show l + 2 = l + 1 + 1 from rfl, hD1,
          hD2]
        ring
      simp only [hD, Polynomial.eval_sub]
      linear_combination (-2 * g * henyeyGreensteinPhase g t) * hB
    rw [h] at h1
    have h3 : (2 * (l : ℝ) + 3) ≠ 0 := by positivity
    have h4 : (2 * (l : ℝ) + 3) * ((1 + g ^ 2) * m (l + 1) - g * m (l + 2) - g * m l) = 0 := by
      rw [h1]
      ring
    exact (mul_eq_zero.1 h4).resolve_left h3
  have hm0' : m 0 = 2 := mul_left_cancel₀ h0 (by rw [hm0]; ring)
  have hm1' : m 1 = 2 * g := mul_left_cancel₀ h0 (by rw [hm0'] at hm1; linarith)
  have hall : ∀ l, m l = 2 * g ^ l ∧ m (l + 1) = 2 * g ^ (l + 1) := by
    intro l
    induction l with
    | zero => exact ⟨by simpa using hm0', by simpa using hm1'⟩
    | succ l ih =>
      refine ⟨ih.2, mul_left_cancel₀ h0 ?_⟩
      have h := hrec l
      rw [ih.1, ih.2] at h
      rw [show l + 1 + 1 = l + 2 from rfl]
      rw [pow_succ] at h
      rw [pow_add]
      linear_combination -h
  rw [(hall l).1]
  ring

/-- The moments of a finite Legendre expansion vanish outside of the expansion. -/
private lemma integral_legendreP_pair_mul {l : ℕ} (hl : 3 ≤ l) (a b c : ℝ) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, (a + b * t + c * (legendreP 2).eval t) * (legendreP l).eval t
      = 0 := by
  have h0 := integral_legendreP_mul 0 l
  have h1 := integral_legendreP_mul 1 l
  have h2 := integral_legendreP_mul 2 l
  rw [ite_eq_right (by omega)] at h0 h1 h2
  simp only [legendreP_zero, legendreP_one, Polynomial.eval_one, Polynomial.eval_X] at h0 h1
  have hi : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun t => f t * (legendreP l).eval t) volume (-1) 1 := fun f hf =>
    (Continuous.mul hf (by fun_prop)).intervalIntegrable _ _
  have i0 := (hi (fun _ => 1) continuous_const).const_mul a
  have i1 := (hi (fun t => t) continuous_id).const_mul b
  have i2 := (hi (fun t => (legendreP 2).eval t) (by fun_prop)).const_mul c
  have h : ∫ t in (-1 : ℝ)..1, (a + b * t + c * (legendreP 2).eval t) * (legendreP l).eval t =
      a * (∫ t in (-1 : ℝ)..1, 1 * (legendreP l).eval t)
        + b * (∫ t in (-1 : ℝ)..1, t * (legendreP l).eval t)
        + c * ∫ t in (-1 : ℝ)..1, (legendreP 2).eval t * (legendreP l).eval t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i0 i1,
      ← intervalIntegral.integral_add (i0.add i1) i2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [h]
  linear_combination a * h0 + b * h1 + c * h2

/-- **Theorem 1 (2), named phase functions.** `τ_* = τ` if at every position the phase function is
one of these: isotropic, Rayleigh, Eddington, or Henyey-Greenstein with `0 ≤ g < 1`. -/
theorem tauStar_eq_tau_of_named (D : Slab) (M : Medium SlabPos)
    (hp : ∀ x, (∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = 1) ∨
      (∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = rayleighPhase t) ∨
      (∃ g, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = eddingtonPhase g t) ∨
      ∃ g ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = henyeyGreensteinPhase g t) :
    D.tauStar M = D.tau M := by
  refine (tau_le_tauStar D M).2 fun k x => ?_
  have hcongr : ∀ f : ℝ → ℝ, (∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = f t) →
      M.g (2 * k + 3) x =
        (1 / 2) * ∫ t in (-1 : ℝ)..1, f t * (legendreP (2 * k + 3)).eval t := by
    intro f hf
    unfold Medium.g
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [hf t ht]
  have hzero : ∀ a b c : ℝ,
      (∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = a + b * t + c * (legendreP 2).eval t) →
      0 ≤ M.g (2 * k + 3) x := fun a b c h => by
    rw [hcongr _ h, integral_legendreP_pair_mul (by omega)]
  have h2 : ∀ t : ℝ, (legendreP 2).eval t = 3 / 2 * t ^ 2 - 1 / 2 := fun t => by
    have h := congrArg (Polynomial.eval t) (legendreP_bonnet 0)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
      Nat.cast_zero, zero_add, legendreP_zero, legendreP_one, Polynomial.eval_one] at h
    linear_combination (1 / 2) * h
  rcases hp x with h | h | ⟨g, h⟩ | ⟨g, hg, h⟩
  · exact hzero 1 0 0 fun t ht => by rw [h t ht]; ring
  · exact hzero 1 0 (1 / 2) fun t ht => by rw [h t ht, h2, rayleighPhase]; ring
  · exact hzero 1 (3 * g) 0 fun t ht => by rw [h t ht, eddingtonPhase]; ring
  · rw [hcongr _ h, henyeyGreenstein_moment (abs_lt.2 ⟨by linarith [hg.1], hg.2⟩)]
    exact pow_nonneg hg.1 _

end RadiativeBounds
