-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1

/-!
# Trial functions in the slab

If `u ∈ H¹` and `s` is a bounded measurable function of the direction, then `u(x) s(Ω)` lies in the
transport space, with derivative `s(Ω) Ω·∇u`. The constant function and the primitives of bounded
functions of the height belong to `H¹`. Integrals of functions of the cosine `μ` reduce to
integrals over `[0, 1]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- The vertical direction. -/
def vertDir : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩

theorem inner_vertDir_left (v : E3) : ⟪(vertDir : E3), v⟫ = v 2 := by
  simp [vertDir, EuclideanSpace.inner_single_left]

theorem inner_vertDir (Ω : S2) : ⟪(vertDir : E3), (Ω : E3)⟫ = mu Ω := inner_vertDir_left _

theorem mu_mem_Icc (Ω : S2) : mu Ω ∈ Icc (-1 : ℝ) 1 := by
  rw [← inner_vertDir]
  exact inner_sphere_mem_Icc _ _

theorem mu_neg (Ω : S2) : mu (-Ω) = -mu Ω := by
  rw [← inner_vertDir, ← inner_vertDir, coe_neg_sphere, inner_neg_right]

private theorem cont_mu : Continuous mu := by
  have h : mu = fun Ω : S2 => ⟪(vertDir : E3), (Ω : E3)⟫ := funext fun Ω => (inner_vertDir Ω).symm
  rw [h]
  fun_prop

theorem measurable_cosine : Measurable mu := cont_mu.measurable

/-! ### Integrals of functions of the cosine -/

/-- The mean over the sphere of a function of `μ`. -/
theorem integral_comp_mu {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) :
    ∫ Ω, h (mu Ω) ∂sphereProb = (1 / 2) * ∫ t in (-1 : ℝ)..1, h t := by
  simp only [← inner_vertDir]
  refine integral_inner_sphereProb vertDir ?_
  have := hi.1.aestronglyMeasurable
  exact this

theorem integrable_comp_mu {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) :
    Integrable (fun Ω => h (mu Ω)) sphereProb := by
  simp only [← inner_vertDir]
  exact integrable_inner_sphereProb vertDir hi

private theorem split_neg_one {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) :
    ∫ t in (-1 : ℝ)..1, h t = (∫ t in (0 : ℝ)..1, h (-t)) + ∫ t in (0 : ℝ)..1, h t := by
  have h1 : IntervalIntegrable h volume (-1) 0 :=
    hi.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; gcongr; norm_num)
  have h2 : IntervalIntegrable h volume 0 1 :=
    hi.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; gcongr; norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  congr 1
  rw [intervalIntegral.integral_comp_neg]
  simp

/-- The mean over the sphere of an even function of `μ`. -/
theorem integral_comp_mu_even {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1)
    (he : ∀ t, h (-t) = h t) : ∫ Ω, h (mu Ω) ∂sphereProb = ∫ t in (0 : ℝ)..1, h t := by
  rw [integral_comp_mu hi, split_neg_one hi]
  simp only [he]
  ring

/-- The mean over the sphere of an odd function of `μ`. -/
theorem integral_comp_mu_odd {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1)
    (he : ∀ t, h (-t) = -h t) : ∫ Ω, h (mu Ω) ∂sphereProb = 0 := by
  rw [integral_comp_mu hi, split_neg_one hi]
  simp only [he, intervalIntegral.integral_neg]
  ring

variable (D : Slab)

/-- The half-range face integral of a function of `μ`. -/
theorem half_comp_mu {h : ℝ → ℝ} (hi : IntervalIntegrable h volume (-1) 1) :
    D.data.half (fun q => h (mu q.2)) = ∫ t in (0 : ℝ)..1, t * h t := by
  have hprob : IsProbabilityMeasure (cellProb D.Lx D.Ly) := D.valid.prob_ν
  have hi2 : IntervalIntegrable (fun t => max t 0 * h t) volume (-1) 1 :=
    hi.continuousOn_mul (by fun_prop)
  have h1 : D.data.half (fun q => h (mu q.2)) =
      2 * ∫ q : (ℝ × ℝ) × S2, max (mu q.2) 0 * h (mu q.2)
        ∂((cellProb D.Lx D.Ly).prod sphereProb) := rfl
  have h2 := integral_fun_snd (μ := cellProb D.Lx D.Ly) (ν := sphereProb)
    (fun Ω : S2 => max (mu Ω) 0 * h (mu Ω))
  rw [h1, h2, integral_comp_mu hi2, split_neg_one hi2]
  have h3 : ∫ t in (0 : ℝ)..1, max (-t) 0 * h (-t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [max_eq_right (neg_nonpos.2 ht.1), zero_mul]
  have h4 : ∫ t in (0 : ℝ)..1, max t 0 * h t = ∫ t in (0 : ℝ)..1, t * h t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [max_eq_left ht.1]
  rw [h3, h4]
  simp

/-- Bounded measurable functions are integrable on `[-1, 1]`. -/
theorem intervalIntegrable_of_bounded {h : ℝ → ℝ} (hm : Measurable h) (hb : ∃ C, ∀ t, |h t| ≤ C)
    (a b : ℝ) : IntervalIntegrable h volume a b := by
  obtain ⟨C, hC⟩ := hb
  refine (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact (hC t).trans (le_abs_self C)

/-! ### Depths as integrals over the phase space -/

instance Slab.isProbabilityMeasure_cell : IsProbabilityMeasure (cellProb D.Lx D.Ly) :=
  D.valid.prob_ν

theorem integrable_position {f : SlabPos → ℝ} (hm : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    Integrable f D.posMeasure := by
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

/-- The depth of `f` is its integral over the slab. -/
theorem Slab.depth_eq_integral {f : SlabPos → ℝ} (hf : Integrable f D.posMeasure) :
    D.depth f = ∫ x, f x ∂D.posMeasure := by
  rw [Slab.depth, Slab.posMeasure, integral_prod_symm _ hf,
    intervalIntegral.integral_of_le D.L_pos.le, integral_Ioc_eq_integral_Ioo]

/-! ### The space `H¹` of the slab -/

/-- The mean of a product of two linear functions of the direction. -/
theorem integral_inner_mul_inner_sphereProb (a b : E3) :
    ∫ Ω : S2, ⟪a, (Ω : E3)⟫ * ⟪b, (Ω : E3)⟫ ∂sphereProb = ⟪a, b⟫ / 3 := by
  have h1 := integral_inner_sq_sphereProb (a + b)
  have h2 := integral_inner_sq_sphereProb a
  have h3 := integral_inner_sq_sphereProb b
  have i : ∀ v w : E3, Integrable (fun Ω : S2 => ⟪v, (Ω : E3)⟫ * ⟪w, (Ω : E3)⟫) sphereProb :=
    fun v w => integrable_sphereProb_of_continuous (by fun_prop)
  have h4 : ∀ Ω : S2, ⟪a + b, (Ω : E3)⟫ ^ 2 =
      (⟪a, (Ω : E3)⟫ * ⟪a, (Ω : E3)⟫ + ⟪b, (Ω : E3)⟫ * ⟪b, (Ω : E3)⟫) +
        2 * (⟪a, (Ω : E3)⟫ * ⟪b, (Ω : E3)⟫) := fun Ω => by
    rw [inner_add_left]
    ring
  have i2 : Integrable (fun Ω : S2 => ⟪a, (Ω : E3)⟫ * ⟪a, (Ω : E3)⟫ +
      ⟪b, (Ω : E3)⟫ * ⟪b, (Ω : E3)⟫) sphereProb := (i a a).add (i b b)
  simp only [h4] at h1
  rw [integral_add i2 ((i a b).const_mul 2), integral_add (i a a) (i b b),
    integral_const_mul] at h1
  simp only [← pow_two] at h1
  rw [h2, h3, norm_add_sq_real] at h1
  linarith

/-- The displacement of slab positions along a direction, as a linear map. -/
def slabDirLin : E3 →L[ℝ] SlabPos :=
  ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).prod
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).prod
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)

theorem slabDirLin_apply (e : E3) : slabDirLin e = slabDir e := rfl

/-- The streaming derivative of `g(w) v(x)` for a linear function `g`. -/
theorem slabStream_linear_mul {v : SlabPos → ℝ} (hv : ContDiff ℝ 1 v) (g : E3 →L[ℝ] ℝ)
    (q : SlabPos × S2) :
    slabStream (fun p => g p.2 * v p.1) q = g q.2 * fderiv ℝ v q.1 (slabDir q.2) := by
  have h1 : HasFDerivAt (fun p : SlabPos × E3 => g p.2)
      (g.comp (ContinuousLinearMap.snd ℝ SlabPos E3)) (q.1, (q.2 : E3)) :=
    g.hasFDerivAt.comp _ hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : SlabPos × E3 => v p.1)
      ((fderiv ℝ v q.1).comp (ContinuousLinearMap.fst ℝ SlabPos E3)) (q.1, (q.2 : E3)) :=
    ((hv.differentiable one_ne_zero) q.1).hasFDerivAt.comp (q.1, (q.2 : E3)) hasFDerivAt_fst
  rw [slabStream, (h1.fun_mul h2).fderiv]
  simp

/-- At a fixed direction vector a test function is a test function of the position. -/
theorem fderiv_slab_slice {t : SlabPos × E3 → ℝ} (ht : ContDiff ℝ 1 t) (w : E3) (x : SlabPos) :
    fderiv ℝ (fun y => t (y, w)) x (slabDir w) = fderiv ℝ t (x, w) (slabDir w, 0) := by
  have h1 : HasFDerivAt (fun y => t (y, w))
      ((fderiv ℝ t (x, w)).comp (ContinuousLinearMap.inl ℝ SlabPos E3)) x :=
    ((ht.differentiable one_ne_zero) (x, w)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x w)
  rw [h1.fderiv]
  simp

/-- The divergence theorem in the slab: the constant function lies in `H¹`. -/
theorem Slab.H1_one : D.H1 (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) := by
  refine ⟨memLp_const _, MemLp.zero', memLp_const _, memLp_const _, fun v hv hx hy e => ?_⟩
  simp only [one_mul, inner_zero_left, zero_mul, add_zero]
  set g : E3 →L[ℝ] ℝ := innerSL ℝ e with hg
  have hga : ∀ w, g w = ⟪e, w⟫ := fun w => rfl
  have ht : SlabTest D.Lx D.Ly (fun p : SlabPos × E3 => g p.2 * v p.1) :=
    ⟨(g.contDiff.comp contDiff_snd).mul (hv.comp contDiff_fst),
      fun x y z Ω => by simp only [hx], fun x y z Ω => by simp only [hy]⟩
  have hcore : D.data.Core _ _ _ _ := ⟨_, ht, rfl, rfl, rfl, rfl⟩
  have h1 := D.valid.core_div hcore
  have i1 : Integrable (slabStream fun p : SlabPos × E3 => g p.2 * v p.1)
      (D.posMeasure.prod sphereProb) := (D.valid.core_integrable hcore).2
  have h2 : ∫ q, slabStream (fun p : SlabPos × E3 => g p.2 * v p.1) q
      ∂(D.posMeasure.prod sphereProb) = ∫ x, fderiv ℝ v x (slabDir e) / 3 ∂D.posMeasure := by
    rw [integral_prod _ i1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [slabStream_linear_mul hv]
    have h3 : ∀ w : E3, fderiv ℝ v x (slabDir w) =
        ⟪(InnerProductSpace.toDual ℝ E3).symm ((fderiv ℝ v x).comp slabDirLin), w⟫ := fun w => by
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    simp only [h3, hga]
    rw [integral_inner_mul_inner_sphereProb, real_inner_comm]
  have h4 : ∀ c : ℝ, ∫ q : (ℝ × ℝ) × S2, mu q.2 * (g q.2 * v (q.1, c))
      ∂((cellProb D.Lx D.Ly).prod sphereProb) = e 2 / 3 * ∫ y, v (y, c) ∂cellProb D.Lx D.Ly := by
    intro c
    have h5 : ∀ q : (ℝ × ℝ) × S2, mu q.2 * (g q.2 * v (q.1, c)) =
        v (q.1, c) * (⟪(vertDir : E3), (q.2 : E3)⟫ * ⟪e, (q.2 : E3)⟫) := fun q => by
      rw [inner_vertDir, hga]
      ring
    simp only [h5]
    rw [integral_prod_mul (fun y => v (y, c))
      (fun Ω : S2 => ⟪(vertDir : E3), (Ω : E3)⟫ * ⟪e, (Ω : E3)⟫),
      integral_inner_mul_inner_sphereProb, inner_vertDir_left]
    ring
  have h6 : ∫ q, slabStream (fun p : SlabPos × E3 => g p.2 * v p.1) q
      ∂(D.posMeasure.prod sphereProb) =
      1 * (∫ q : (ℝ × ℝ) × S2, mu q.2 * (g q.2 * v (q.1, D.L))
        ∂((cellProb D.Lx D.Ly).prod sphereProb)) -
      1 * ∫ q : (ℝ × ℝ) × S2, mu q.2 * (g q.2 * v (q.1, 0))
        ∂((cellProb D.Lx D.Ly).prod sphereProb) := h1
  rw [h2, h4, h4, integral_div] at h6
  linarith

private theorem ae_box : ∀ᵐ x ∂D.posMeasure, x ∈ (Icc 0 D.Lx ×ˢ Icc 0 D.Ly) ×ˢ Icc 0 D.L := by
  have h1 : ∀ᵐ y ∂cellProb D.Lx D.Ly, y ∈ Ioc 0 D.Lx ×ˢ Ioc 0 D.Ly := by
    rw [cellProb]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)) _
  have h2 : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), z ∈ Ioo 0 D.L := ae_restrict_mem measurableSet_Ioo
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h2] with x q1 q2
  exact ⟨⟨Ioc_subset_Icc_self q1.1, Ioc_subset_Icc_self q1.2⟩, Ioo_subset_Icc_self q2⟩

/-- Functions that are continuous on the whole space are bounded in the slab. -/
theorem Slab.memLp_of_continuous {f : SlabPos → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p D.posMeasure := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc :
    IsCompact ((Icc 0 D.Lx ×ˢ Icc 0 D.Ly) ×ˢ Icc 0 D.L)).exists_bound_of_continuousOn
      hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_box D] with x hx using hC x hx

/-- Partial integration with the primitives of two integrable functions. -/
theorem integral_primitive_mul {h F : ℝ → ℝ} {L : ℝ} (hh : IntervalIntegrable h volume 0 L)
    (hF : IntervalIntegrable F volume 0 L) :
    ∫ z in (0 : ℝ)..L, (∫ s in (0 : ℝ)..z, h s) * F z =
      ∫ s in (0 : ℝ)..L, h s * ((∫ z in (0 : ℝ)..L, F z) - ∫ z in (0 : ℝ)..s, F z) := by
  have m0 : (0 : ℝ) ∈ uIcc 0 L := left_mem_uIcc
  have a1 := hh.absolutelyContinuousOnInterval_intervalIntegral m0
  have a2 := hF.absolutelyContinuousOnInterval_intervalIntegral m0
  have h1 := a1.integral_mul_deriv_eq_deriv_mul a2
  have h2 : ∫ z in (0 : ℝ)..L, (∫ s in (0 : ℝ)..z, h s) * deriv (fun z => ∫ s in (0 : ℝ)..z, F s) z =
      ∫ z in (0 : ℝ)..L, (∫ s in (0 : ℝ)..z, h s) * F z := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hF.ae_hasDerivAt_integral] with z hz hz'
    rw [(hz (uIoc_subset_uIcc hz') 0 m0).deriv]
  have h3 : ∫ z in (0 : ℝ)..L, deriv (fun z => ∫ s in (0 : ℝ)..z, h s) z * ∫ s in (0 : ℝ)..z, F s =
      ∫ z in (0 : ℝ)..L, h z * ∫ s in (0 : ℝ)..z, F s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hh.ae_hasDerivAt_integral] with z hz hz'
    rw [(hz (uIoc_subset_uIcc hz') 0 m0).deriv]
  rw [h2, h3] at h1
  have i1 : IntervalIntegrable (fun z => h z * ∫ s in (0 : ℝ)..z, F s) volume 0 L :=
    hh.mul_continuousOn a2.continuousOn
  simp only [mul_sub]
  rw [h1, intervalIntegral.integral_sub (hh.mul_const _) i1, intervalIntegral.integral_mul_const]
  simp

/-- The divergence theorem in the part of the slab above the height `s`. -/
theorem Slab.div_above {v : SlabPos → ℝ} (hv : ContDiff ℝ 1 v)
    (hx : ∀ x y z, v ((x + D.Lx, y), z) = v ((x, y), z))
    (hy : ∀ x y z, v ((x, y + D.Ly), z) = v ((x, y), z)) (e : E3) {s : ℝ} (hs : s < D.L) :
    ∫ z in s..D.L, ∫ y, fderiv ℝ v (y, z) (slabDir e) ∂cellProb D.Lx D.Ly =
      e 2 * ((∫ y, v (y, D.L) ∂cellProb D.Lx D.Ly) - ∫ y, v (y, s) ∂cellProb D.Lx D.Ly) := by
  let D' : Slab := ⟨D.Lx, D.Ly, D.L - s, D.Lx_pos, D.Ly_pos, sub_pos.2 hs⟩
  have hv' : ContDiff ℝ 1 fun x : SlabPos => v (x + (0, s)) := hv.comp (contDiff_id.add contDiff_const)
  have hc : Continuous fun x : SlabPos => fderiv ℝ v (x + (0, s)) (slabDir e) :=
    ((hv.continuous_fderiv one_ne_zero).comp (continuous_id.add continuous_const)).clm_apply
      continuous_const
  have h1 := D'.H1_one.green (fun x => v (x + (0, s))) hv'
    (fun x y z => by simpa using hx x y (z + s)) (fun x y z => by simpa using hy x y (z + s)) e
  simp only [one_mul, inner_zero_left, zero_mul, add_zero, fderiv_comp_add_right] at h1
  rw [← D'.depth_eq_integral ((D'.memLp_of_continuous hc 1).integrable le_rfl)] at h1
  have h2 : D'.depth (fun x => fderiv ℝ v (x + (0, s)) (slabDir e)) =
      ∫ z in (0 : ℝ)..D.L - s,
        (fun z => ∫ y, fderiv ℝ v (y, z) (slabDir e) ∂cellProb D.Lx D.Ly) (z + s) := by
    simp only [Slab.depth, D', Prod.mk_add_mk, add_zero]
  have h3 := intervalIntegral.integral_comp_add_right (a := 0) (b := D.L - s)
    (fun z => ∫ y, fderiv ℝ v (y, z) (slabDir e) ∂cellProb D.Lx D.Ly) s
  rw [h2, h3] at h1
  simpa [D'] using h1

/-- A bounded measurable function times an integrable one. -/
theorem intervalIntegrable_bounded_mul {h F : ℝ → ℝ} (hm : Measurable h)
    (hb : ∃ C, ∀ t, |h t| ≤ C) {a b : ℝ} (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun t => h t * F t) volume a b := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hF.1.bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ hC),
    hF.2.bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ hC)⟩

/-- The primitive of a bounded function of the height lies in `H¹`. -/
theorem Slab.H1_primitive {h : ℝ → ℝ} (hm : Measurable h) (hb : ∃ C, ∀ z, |h z| ≤ C) :
    D.H1 (fun x => ∫ s in (0 : ℝ)..x.2, h s) (fun x => h x.2 • (vertDir : E3)) (fun _ => 0)
      (fun _ => ∫ s in (0 : ℝ)..D.L, h s) := by
  have hi : ∀ a b, IntervalIntegrable h volume a b := intervalIntegrable_of_bounded hm hb
  have hU : Continuous fun z : ℝ => ∫ s in (0 : ℝ)..z, h s :=
    intervalIntegral.continuous_primitive hi 0
  have hU2 : Continuous fun x : SlabPos => ∫ s in (0 : ℝ)..x.2, h s := hU.comp continuous_snd
  obtain ⟨C, hC⟩ := hb
  have hdu : MemLp (fun x : SlabPos => h x.2 • (vertDir : E3)) 2 D.posMeasure := by
    refine MemLp.of_bound ((hm.comp measurable_snd).smul_const _).aestronglyMeasurable C
      (ae_of_all _ fun x => ?_)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
    exact hC _
  refine ⟨D.memLp_of_continuous hU2 2, hdu, MemLp.zero', memLp_const _, fun v hv hx hy e => ?_⟩
  have hdv : Continuous fun x : SlabPos => fderiv ℝ v x (slabDir e) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set F : ℝ → ℝ := fun z => ∫ y, fderiv ℝ v (y, z) (slabDir e) ∂cellProb D.Lx D.Ly with hF
  set V : ℝ → ℝ := fun z => ∫ y, v (y, z) ∂cellProb D.Lx D.Ly with hV
  have iF0 : Integrable (fun x : SlabPos => fderiv ℝ v x (slabDir e)) D.posMeasure :=
    (D.memLp_of_continuous hdv 1).integrable le_rfl
  have iV0 : Integrable v D.posMeasure := (D.memLp_of_continuous hv.continuous 1).integrable le_rfl
  have iF : IntervalIntegrable F volume 0 D.L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le D.L_pos.le]
    exact iF0.integral_prod_right
  have iV : IntervalIntegrable V volume 0 D.L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le D.L_pos.le]
    exact iV0.integral_prod_right
  have i1 : Integrable (fun x : SlabPos => (∫ s in (0 : ℝ)..x.2, h s) * fderiv ℝ v x (slabDir e))
      D.posMeasure := (D.memLp_of_continuous (hU2.mul hdv) 1).integrable le_rfl
  have i2 : Integrable (fun x : SlabPos => h x.2 * e 2 * v x) D.posMeasure := by
    refine (iV0.const_mul (e 2)).bdd_mul (c := C) (hm.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun x => hC _) |>.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp]
    ring
  have e1 : ∀ x : SlabPos, (∫ s in (0 : ℝ)..x.2, h s) * fderiv ℝ v x (slabDir e) +
      ⟪h x.2 • (vertDir : E3), e⟫ * v x =
      (∫ s in (0 : ℝ)..x.2, h s) * fderiv ℝ v x (slabDir e) + h x.2 * e 2 * v x := fun x => by
    rw [real_inner_smul_left, inner_vertDir_left]
  simp only [e1]
  rw [integral_add i1 i2, ← D.depth_eq_integral i1, ← D.depth_eq_integral i2]
  have e2 : D.depth (fun x : SlabPos => (∫ s in (0 : ℝ)..x.2, h s) * fderiv ℝ v x (slabDir e)) =
      ∫ z in (0 : ℝ)..D.L, (∫ s in (0 : ℝ)..z, h s) * F z := by
    simp only [Slab.depth, integral_const_mul, hF]
  have e3 : D.depth (fun x : SlabPos => h x.2 * e 2 * v x) =
      ∫ z in (0 : ℝ)..D.L, h z * (e 2 * V z) := by
    simp only [Slab.depth, integral_const_mul, hV, mul_assoc]
  have e4 : ∫ s in (0 : ℝ)..D.L, h s * ((∫ z in (0 : ℝ)..D.L, F z) - ∫ z in (0 : ℝ)..s, F z) =
      ∫ s in (0 : ℝ)..D.L, h s * (e 2 * (V D.L - V s)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s : ℝ, s ≠ D.L := Measure.ae_ne volume D.L
    filter_upwards [hne] with s hs hs'
    rw [uIoc_of_le D.L_pos.le] at hs'
    have h1 := D.div_above hv hx hy e (lt_of_le_of_ne hs'.2 hs)
    rw [intervalIntegral.integral_interval_sub_left iF (iF.mono_set _), h1]
    rw [uIcc_of_le hs'.1.le, uIcc_of_le D.L_pos.le]
    exact Icc_subset_Icc_right hs'.2
  have i3 : IntervalIntegrable (fun s => h s * (e 2 * (V D.L - V s))) volume 0 D.L :=
    intervalIntegrable_bounded_mul hm ⟨C, hC⟩
      (((intervalIntegrable_const (c := V D.L)).sub iV).const_mul (e 2))
  have i4 : IntervalIntegrable (fun s => h s * (e 2 * V s)) volume 0 D.L :=
    intervalIntegrable_bounded_mul hm ⟨C, hC⟩ (iV.const_mul (e 2))
  rw [e2, e3, integral_primitive_mul (hi 0 D.L) iF, e4, ← intervalIntegral.integral_add i3 i4]
  have e5 : ∀ s, h s * (e 2 * (V D.L - V s)) + h s * (e 2 * V s) = h s * (e 2 * V D.L) :=
    fun s => by ring
  simp only [e5, intervalIntegral.integral_mul_const, zero_mul, integral_zero, sub_zero,
    integral_const_mul]
  ring

variable {D} in
/-- `H¹` functions times bounded functions of the direction lie in the transport space. -/
theorem Slab.H1.mul_dir {u : SlabPos → ℝ} {du : SlabPos → E3} {u0 uL : ℝ × ℝ → ℝ}
    (hu : D.H1 u du u0 uL) {s : S2 → ℝ} (hs : Measurable s) (hsb : ∃ C, ∀ Ω, |s Ω| ≤ C) :
    D.data.W (fun q => u q.1 * s q.2) (fun q => s q.2 * ⟪du q.1, (q.2 : E3)⟫)
      (fun q => u0 q.1 * s q.2) (fun q => uL q.1 * s q.2) := by
  obtain ⟨C, hC⟩ := hsb
  have hsF : Measurable fun q : (ℝ × ℝ) × S2 => s q.2 := hs.comp measurable_snd
  have hsP : Measurable fun q : SlabPos × S2 => s q.2 := hs.comp measurable_snd
  have m1 : MemLp (fun q : SlabPos × S2 => u q.1 * s q.2) 2 D.phase :=
    memLp_two_mul_bdd (hu.memLp.comp_fst sphereProb) hsP.aestronglyMeasurable
      (ae_of_all _ fun q => hC _)
  have m2 : MemLp (fun q : SlabPos × S2 => ⟪du q.1, (q.2 : E3)⟫) 2 D.phase := by
    have h1 : MemLp (fun q : SlabPos × S2 => du q.1) 2 D.phase := hu.memLp_grad.comp_fst sphereProb
    refine h1.of_le (h1.aestronglyMeasurable.inner
      (measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable) (ae_of_all _ fun q => ?_)
    have := norm_inner_le_norm (𝕜 := ℝ) (du q.1) (q.2 : E3)
    rwa [norm_eq_of_mem_sphere, mul_one] at this
  have m3 : MemLp (fun q : SlabPos × S2 => s q.2 * ⟪du q.1, (q.2 : E3)⟫) 2 D.phase := by
    simpa only [mul_comm] using
      memLp_two_mul_bdd m2 hsP.aestronglyMeasurable (ae_of_all _ fun q => hC _)
  have m4 : ∀ {w : ℝ × ℝ → ℝ}, MemLp w 2 (cellProb D.Lx D.Ly) →
      MemLp (fun q : (ℝ × ℝ) × S2 => w q.1 * s q.2) 2 ((cellProb D.Lx D.Ly).prod sphereProb) :=
    fun hw => memLp_two_mul_bdd (hw.comp_fst sphereProb) hsF.aestronglyMeasurable
      (ae_of_all _ fun q => hC _)
  have hle : D.data.face ≤ (cellProb D.Lx D.Ly).prod sphereProb := by
    calc D.data.face ≤ D.data.F.withDensity 1 := by
          refine withDensity_mono (ae_of_all _ fun q => ?_)
          rw [Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (D.valid.c_abs_le q)
      _ = _ := withDensity_one
  refine ⟨m1, m3, (m4 hu.memLp_trace0).mono_measure hle, (m4 hu.memLp_traceL).mono_measure hle, ?_⟩
  rintro _ _ _ _ ⟨t, ht, rfl, rfl, rfl, rfl⟩
  have hcore : D.data.Core _ _ _ _ := ⟨t, ht, rfl, rfl, rfl, rfl⟩
  obtain ⟨n1, n2, -, -⟩ := D.valid.core_memLp hcore
  obtain ⟨-, -, k0, kL⟩ := D.valid.core_measurable hcore
  obtain ⟨B, -, hB⟩ := D.valid.core_bounded hcore
  have i1 : Integrable (fun q : SlabPos × S2 => u q.1 * s q.2 * slabStream t q +
      s q.2 * ⟪du q.1, (q.2 : E3)⟫ * t (q.1, (q.2 : E3))) (D.posMeasure.prod sphereProb) :=
    (m1.integrable_mul_two n2).add (m3.integrable_mul_two n1)
  have i2 : ∀ {w : ℝ × ℝ → ℝ} {c : ℝ}, MemLp w 2 (cellProb D.Lx D.Ly) →
      AEStronglyMeasurable (fun q : (ℝ × ℝ) × S2 => t ((q.1, c), (q.2 : E3)))
        ((cellProb D.Lx D.Ly).prod sphereProb) →
      (∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), |t ((q.1, c), (q.2 : E3))| ≤ B) →
      Integrable (fun q : (ℝ × ℝ) × S2 => mu q.2 * (w q.1 * s q.2) * t ((q.1, c), (q.2 : E3)))
        ((cellProb D.Lx D.Ly).prod sphereProb) := by
    intro w c hw hm hb
    have j1 : MemLp (fun q : (ℝ × ℝ) × S2 => mu q.2 * t ((q.1, c), (q.2 : E3))) 2
        ((cellProb D.Lx D.Ly).prod sphereProb) := by
      refine MemLp.of_bound ((measurable_cosine.comp measurable_snd).aestronglyMeasurable.mul hm) B ?_
      filter_upwards [hb] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (D.valid.c_abs_le q)).trans hq
    refine ((m4 hw).integrable_mul_two j1).congr (ae_of_all _ fun q => ?_)
    simp only
    ring
  have iL := i2 hu.memLp_traceL kL (hB.mono fun q hq => hq.2)
  have i0 := i2 hu.memLp_trace0 k0 (hB.mono fun q hq => hq.1)
  change ∫ q : SlabPos × S2, (u q.1 * s q.2 * slabStream t q +
      s q.2 * ⟪du q.1, (q.2 : E3)⟫ * t (q.1, (q.2 : E3))) ∂(D.posMeasure.prod sphereProb) =
    1 * (∫ q : (ℝ × ℝ) × S2, mu q.2 * (uL q.1 * s q.2) * t ((q.1, D.L), (q.2 : E3))
      ∂((cellProb D.Lx D.Ly).prod sphereProb)) -
    1 * ∫ q : (ℝ × ℝ) × S2, mu q.2 * (u0 q.1 * s q.2) * t ((q.1, 0), (q.2 : E3))
      ∂((cellProb D.Lx D.Ly).prod sphereProb)
  rw [one_mul, one_mul, integral_prod_symm _ i1, integral_prod_symm _ iL, integral_prod_symm _ i0,
    ← integral_sub iL.integral_prod_right i0.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun Ω => ?_)
  have h1 := hu.green (fun x => t (x, (Ω : E3)))
    (ht.1.comp (contDiff_id.prodMk contDiff_const)) (fun x y z => ht.2.1 x y z _)
    (fun x y z => ht.2.2 x y z _) Ω
  simp only [fderiv_slab_slice ht.1] at h1
  have e1 : ∀ x, u x * s Ω * slabStream t (x, Ω) + s Ω * ⟪du x, (Ω : E3)⟫ * t (x, (Ω : E3)) =
      s Ω * (u x * fderiv ℝ t (x, (Ω : E3)) (slabDir Ω, 0) + ⟪du x, (Ω : E3)⟫ * t (x, (Ω : E3))) :=
    fun x => by
      simp only [slabStream]
      ring
  have e2 : ∀ (w : ℝ × ℝ → ℝ) (c : ℝ) (y : ℝ × ℝ), mu Ω * (w y * s Ω) * t ((y, c), (Ω : E3)) =
      mu Ω * s Ω * (w y * t ((y, c), (Ω : E3))) := fun w c y => by ring
  simp only [e1, e2, integral_const_mul]
  rw [h1]
  simp only [mu]
  ring

end RadiativeBounds
