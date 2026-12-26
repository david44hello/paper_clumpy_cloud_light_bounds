-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Transport.WeakStrong
public import RadiativeBounds.Transport.SlabSystem

/-!
# Sobolev functions of the slab as transport functions

A function of position in `H¹` is a transport function with derivative `Ω·∇u`. The Green identity of
the transport space, applied to `u` and `μ z u`, gives Poincaré's inequality for functions with zero
traces. Therefore the gradients of the `H¹` functions with fixed constant traces form a closed convex
subset of `L²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

namespace TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : TransportData X Y}

/-- The product of a transport function and a core function is a transport function. -/
theorem W.mul_core {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hT : T.Valid)
    (hu : T.W u Du u0 uL) {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ} (hv : T.Core v Dv v0 vL) :
    T.W (fun q => u q * v q) (fun q => u q * Dv q + Du q * v q) (fun q => u0 q * v0 q)
      (fun q => uL q * vL q) := by
  obtain ⟨K, hK, hK'⟩ := hT.core_bounded hv
  obtain ⟨m1, m2, m3, m4⟩ := hT.core_measurable hv
  have hf : ∀ᵐ q ∂T.face, |v0 q| ≤ K ∧ |vL q| ≤ K := T.face_ac.ae_le hK'
  refine ⟨memLp_two_mul_bdd hu.memLp m1 (hK.mono fun _ h => h.1),
    (memLp_two_mul_bdd hu.memLp m2 (hK.mono fun _ h => h.2)).add
      (memLp_two_mul_bdd hu.memLp_deriv m1 (hK.mono fun _ h => h.1)),
    memLp_two_mul_bdd hu.memLp_trace0 (m3.mono_ac T.face_ac) (hf.mono fun _ h => h.1),
    memLp_two_mul_bdd hu.memLp_traceL (m4.mono_ac T.face_ac) (hf.mono fun _ h => h.2),
    fun w Dw w0 wL hw => ?_⟩
  have key := hu.green _ _ _ _ (hT.core_mul hv hw)
  have e1 : ∀ q, u q * v q * Dw q + (u q * Dv q + Du q * v q) * w q =
      u q * (v q * Dw q + Dv q * w q) + Du q * (v * w) q := fun q => by
    simp only [Pi.mul_apply]
    ring
  have e2 : ∀ q, T.c q * (uL q * vL q) * wL q = T.c q * uL q * (vL * wL) q := fun q => by
    simp only [Pi.mul_apply]
    ring
  have e3 : ∀ q, T.c q * (u0 q * v0 q) * w0 q = T.c q * u0 q * (v0 * w0) q := fun q => by
    simp only [Pi.mul_apply]
    ring
  simp only [e1, e2, e3]
  exact key

end TransportData

namespace Slab

variable (D : Slab)

instance : IsProbabilityMeasure (cellProb D.Lx D.Ly) :=
  isProbabilityMeasure_cellProb D.Lx_pos D.Ly_pos

theorem ae_mem_box : ∀ᵐ x ∂D.posMeasure,
    x ∈ (Icc 0 D.Lx ×ˢ Icc 0 D.Ly) ×ˢ Icc 0 D.L := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_cell (Lx := D.Lx) (Ly := D.Ly)),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := D.L)))] with p hp1 hp2
  exact ⟨⟨Ioc_subset_Icc_self hp1.1, Ioc_subset_Icc_self hp1.2⟩, Ioo_subset_Icc_self hp2⟩

/-- Continuous functions are square integrable on the slab. -/
theorem memLp_pos_of_continuous {g : SlabPos → ℝ} (hg : Continuous g) :
    MemLp g 2 D.posMeasure := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  exact integrable_of_ae_mem_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    D.ae_mem_box (hg.pow 2) (hg.pow 2).aestronglyMeasurable

theorem memLp_cell_of_continuous {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (cellProb D.Lx D.Ly) := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  exact integrable_cell (hg.pow 2)

theorem continuous_fderiv_slabDir {v : SlabPos → ℝ} (hv : ContDiff ℝ 1 v) (e : E3) :
    Continuous fun x => fderiv ℝ v x (slabDir e) :=
  (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const

variable {D} {u v : SlabPos → ℝ} {du dv : SlabPos → E3} {u0 uL v0 vL : ℝ × ℝ → ℝ}

theorem memLp_grad_inner {m : Measure SlabPos} (h : MemLp du 2 m) (e : E3) :
    MemLp (fun x => ⟪du x, e⟫) 2 m := h.inner_const e

/-- Linear combinations of `H¹` functions. -/
theorem H1.lincomb (hu : D.H1 u du u0 uL) (hv : D.H1 v dv v0 vL) (a b : ℝ) :
    D.H1 (fun x => a * u x + b * v x) (fun x => a • du x + b • dv x)
      (fun y => a * u0 y + b * v0 y) (fun y => a * uL y + b * vL y) := by
  refine ⟨(hu.memLp.const_mul a).add (hv.memLp.const_mul b),
    (hu.memLp_grad.const_smul a).add (hv.memLp_grad.const_smul b),
    (hu.memLp_trace0.const_mul a).add (hv.memLp_trace0.const_mul b),
    (hu.memLp_traceL.const_mul a).add (hv.memLp_traceL.const_mul b),
    fun w hw hwx hwy e => ?_⟩
  have g1 := D.memLp_pos_of_continuous (continuous_fderiv_slabDir hw e)
  have g2 := D.memLp_pos_of_continuous hw.continuous
  have f0 := D.memLp_cell_of_continuous (hw.continuous.comp (by fun_prop :
    Continuous fun y : ℝ × ℝ => ((y, 0) : SlabPos)))
  have fL := D.memLp_cell_of_continuous (hw.continuous.comp (by fun_prop :
    Continuous fun y : ℝ × ℝ => ((y, D.L) : SlabPos)))
  have h1 := hu.green w hw hwx hwy e
  have h2 := hv.green w hw hwx hwy e
  have i1 : Integrable (fun x => u x * fderiv ℝ w x (slabDir e) + ⟪du x, e⟫ * w x) D.posMeasure :=
    (hu.memLp.integrable_mul_two g1).add
      ((memLp_grad_inner hu.memLp_grad e).integrable_mul_two g2)
  have i2 : Integrable (fun x => v x * fderiv ℝ w x (slabDir e) + ⟪dv x, e⟫ * w x) D.posMeasure :=
    (hv.memLp.integrable_mul_two g1).add
      ((memLp_grad_inner hv.memLp_grad e).integrable_mul_two g2)
  have j1 : Integrable (fun y => u0 y * w (y, 0)) (cellProb D.Lx D.Ly) :=
    hu.memLp_trace0.integrable_mul_two f0
  have j2 : Integrable (fun y => uL y * w (y, D.L)) (cellProb D.Lx D.Ly) :=
    hu.memLp_traceL.integrable_mul_two fL
  have j3 : Integrable (fun y => v0 y * w (y, 0)) (cellProb D.Lx D.Ly) :=
    hv.memLp_trace0.integrable_mul_two f0
  have j4 : Integrable (fun y => vL y * w (y, D.L)) (cellProb D.Lx D.Ly) :=
    hv.memLp_traceL.integrable_mul_two fL
  have e1 : ∀ x, (a * u x + b * v x) * fderiv ℝ w x (slabDir e) +
      ⟪a • du x + b • dv x, e⟫ * w x =
      a * (u x * fderiv ℝ w x (slabDir e) + ⟪du x, e⟫ * w x) +
        b * (v x * fderiv ℝ w x (slabDir e) + ⟪dv x, e⟫ * w x) := fun x => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have e2 : ∀ y, (a * uL y + b * vL y) * w (y, D.L) =
      a * (uL y * w (y, D.L)) + b * (vL y * w (y, D.L)) := fun y => by ring
  have e3 : ∀ y, (a * u0 y + b * v0 y) * w (y, 0) =
      a * (u0 y * w (y, 0)) + b * (v0 y * w (y, 0)) := fun y => by ring
  simp only [e1, e2, e3]
  rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_add (j2.const_mul a) (j4.const_mul b),
    integral_add (j1.const_mul a) (j3.const_mul b)]
  simp only [integral_const_mul]
  rw [h1, h2]
  ring

theorem H1.congr (hu : D.H1 u du u0 uL) (h1 : u =ᵐ[D.posMeasure] v)
    (h2 : du =ᵐ[D.posMeasure] dv) : D.H1 v dv u0 uL := by
  refine ⟨(memLp_congr_ae h1).1 hu.memLp, (memLp_congr_ae h2).1 hu.memLp_grad, hu.memLp_trace0,
    hu.memLp_traceL, fun w hw hwx hwy e => ?_⟩
  rw [← hu.green w hw hwx hwy e]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]

theorem slabFace_le : slabFace D.Lx D.Ly ≤ (cellProb D.Lx D.Ly).prod sphereProb := by
  have h : slabFace D.Lx D.Ly ≤ ((cellProb D.Lx D.Ly).prod sphereProb).withDensity 1 := by
    refine withDensity_mono (Eventually.of_forall fun q => ?_)
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_mu_le q.2)
  rwa [withDensity_one] at h

/-- An `H¹` function is a transport function with derivative `Ω·∇u`. -/
theorem H1.transport (hu : D.H1 u du u0 uL) :
    D.data.W (fun q => u q.1) (fun q => ⟪du q.1, (q.2 : E3)⟫) (fun q => u0 q.1)
      (fun q => uL q.1) := by
  have := isFiniteMeasure_sphereProb
  have hP : D.data.P = D.posMeasure.prod sphereProb := rfl
  have k1 : MemLp (fun q : SlabPos × S2 => u q.1) 2 D.data.P := hu.memLp.comp_fst sphereProb
  have k2 : MemLp (fun q : SlabPos × S2 => ⟪du q.1, (q.2 : E3)⟫) 2 D.data.P := by
    have h1 : MemLp (fun q : SlabPos × S2 => du q.1) 2 D.data.P := hu.memLp_grad.comp_fst sphereProb
    refine h1.mono (h1.aestronglyMeasurable.inner
      (by fun_prop : Continuous fun q : SlabPos × S2 => (q.2 : E3)).aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_eq_of_mem_sphere, mul_one]
  have k3 : MemLp (fun q : (ℝ × ℝ) × S2 => u0 q.1) 2 D.data.F := hu.memLp_trace0.comp_fst sphereProb
  have k4 : MemLp (fun q : (ℝ × ℝ) × S2 => uL q.1) 2 D.data.F := hu.memLp_traceL.comp_fst sphereProb
  refine D.data_W_iff.2 ⟨k1, k2, k3.mono_measure slabFace_le, k4.mono_measure slabFace_le,
    fun t ht => ?_⟩
  have hc : D.data.Core (fun q => t (q.1, (q.2 : E3))) (slabStream t)
      (fun q => t ((q.1, 0), (q.2 : E3))) (fun q => t ((q.1, D.L), (q.2 : E3))) :=
    ⟨t, ht, rfl, rfl, rfl, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := D.valid.core_memLp hc
  obtain ⟨-, -, m3, m4⟩ := D.valid.core_measurable hc
  obtain ⟨K, -, hK⟩ := D.valid.core_bounded hc
  have := D.valid.isFiniteMeasure_F
  have hmu : AEStronglyMeasurable (fun q : (ℝ × ℝ) × S2 => mu q.2) D.data.F :=
    (measurable_mu.comp measurable_snd).aestronglyMeasurable
  have hface : ∀ {f g : (ℝ × ℝ) × S2 → ℝ}, MemLp f 2 D.data.F → AEStronglyMeasurable g D.data.F →
      (∀ᵐ q ∂D.data.F, |g q| ≤ K) → Integrable (fun q => mu q.2 * f q * g q) D.data.F := by
    intro f g hf hg hgK
    have h1 : MemLp (fun q => f q * mu q.2) 2 D.data.F :=
      memLp_two_mul_bdd hf hmu (Eventually.of_forall fun q => abs_mu_le q.2)
    have h2 := (memLp_two_mul_bdd h1 hg hgK).integrable one_le_two
    simpa only [mul_comm (mu _)] using h2
  have i1 : Integrable (fun q : SlabPos × S2 => u q.1 * slabStream t q +
      ⟪du q.1, (q.2 : E3)⟫ * t (q.1, (q.2 : E3))) (D.posMeasure.prod sphereProb) :=
    (k1.integrable_mul_two c2).add (k2.integrable_mul_two c1)
  have i2 : Integrable (fun q : (ℝ × ℝ) × S2 => mu q.2 * uL q.1 * t ((q.1, D.L), (q.2 : E3)))
      ((cellProb D.Lx D.Ly).prod sphereProb) := hface k4 m4 (hK.mono fun _ h => h.2)
  have i3 : Integrable (fun q : (ℝ × ℝ) × S2 => mu q.2 * u0 q.1 * t ((q.1, 0), (q.2 : E3)))
      ((cellProb D.Lx D.Ly).prod sphereProb) := hface k3 m3 (hK.mono fun _ h => h.1)
  change ∫ q, _ ∂(D.posMeasure.prod sphereProb) = _
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, integral_prod_symm _ i3,
    ← integral_sub i2.integral_prod_right i3.integral_prod_right]
  refine integral_congr_ae (Eventually.of_forall fun Ω => ?_)
  have hv : ContDiff ℝ 1 fun x : SlabPos => t (x, (Ω : E3)) :=
    ht.1.comp (contDiff_id.prodMk contDiff_const)
  have h := hu.green (fun x => t (x, (Ω : E3))) hv (fun x y z => ht.2.1 x y z Ω)
    (fun x y z => ht.2.2 x y z Ω) (Ω : E3)
  have hd : ∀ x : SlabPos, fderiv ℝ (fun x : SlabPos => t (x, (Ω : E3))) x (slabDir (Ω : E3)) =
      slabStream t (x, Ω) := by
    intro x
    have h1 : HasFDerivAt (fun x : SlabPos => (x, (Ω : E3)))
        (ContinuousLinearMap.inl ℝ SlabPos E3) x := hasFDerivAt_prodMk_left x (Ω : E3)
    have h2 := ((ht.1.differentiable one_ne_zero (x, (Ω : E3))).hasFDerivAt.comp x h1).fderiv
    have h3 : (t ∘ fun x : SlabPos => (x, (Ω : E3))) = fun x => t (x, (Ω : E3)) := rfl
    rw [h3] at h2
    rw [h2]
    rfl
  simp only [hd] at h
  simp only [h, mul_assoc, integral_const_mul]
  rw [← mul_sub]
  rfl

/-- The core function `μ z`. -/
theorem core_mu_height (D : Slab) : D.data.Core (fun q => mu q.2 * q.1.2) (fun q => mu q.2 * mu q.2)
    (fun q => mu q.2 * 0) (fun q => mu q.2 * D.L) := by
  have h1 : ContDiff ℝ 1 fun p : SlabPos × E3 => p.2 2 * p.1.2 :=
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ SlabPos E3)).contDiff.mul (contDiff_snd.comp contDiff_fst)
  refine ⟨fun p => p.2 2 * p.1.2, ⟨h1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, ?_, rfl, rfl⟩
  funext q
  have h3 : HasFDerivAt (fun p : SlabPos × E3 => p.2 2)
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ SlabPos E3))
      (q.1, (q.2 : E3)) := ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ SlabPos E3)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : SlabPos × E3 => p.1.2)
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ SlabPos E3))
      (q.1, (q.2 : E3)) := ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ SlabPos E3)).hasFDerivAt
  have h5 : HasFDerivAt (fun p : SlabPos × E3 => p.2 2 * p.1.2) _ (q.1, (q.2 : E3)) := h3.mul h4
  rw [slabStream, h5.fderiv]
  simp [slabDir, mu]

theorem integral_mu_sq : ∫ Ω, mu Ω ^ 2 ∂sphereProb = 1 / 3 := by
  have h := integral_inner_sq_sphereProb (EuclideanSpace.single 2 1)
  simpa [mu, EuclideanSpace.inner_single_left] using h

/-- **Poincaré's inequality** for `H¹` functions of the slab with zero traces. -/
theorem H1.poincare (hu : D.H1 u du (fun _ => 0) (fun _ => 0)) :
    ∫ x, u x ^ 2 ∂D.posMeasure ≤ 4 * D.L ^ 2 * ∫ x, ‖du x‖ ^ 2 ∂D.posMeasure := by
  have := isFiniteMeasure_sphereProb
  have hW := hu.transport
  have hg := hW.mul_core D.valid D.core_mu_height
  have h := D.valid.green hW hg
  simp only [mul_zero, zero_mul, integral_zero, sub_zero] at h
  have s1 : Integrable (fun q : SlabPos × S2 => u q.1 ^ 2 * mu q.2 ^ 2)
      (D.posMeasure.prod sphereProb) := by
    have h1 : MemLp (fun q : SlabPos × S2 => u q.1 * mu q.2) 2 D.data.P :=
      memLp_two_mul_bdd hW.memLp (measurable_mu.comp measurable_snd).aestronglyMeasurable
        (Eventually.of_forall fun q => abs_mu_le q.2)
    refine h1.integrable_sq.congr (Eventually.of_forall fun q => ?_)
    simp only [mul_pow]
  have s2 : Integrable (fun q : SlabPos × S2 => ⟪du q.1, (q.2 : E3)⟫ ^ 2)
      (D.posMeasure.prod sphereProb) := hW.memLp_deriv.integrable_sq
  have hle : (1 / 2) * ∫ q, u q.1 ^ 2 * mu q.2 ^ 2 ∂(D.posMeasure.prod sphereProb) -
      2 * D.L ^ 2 * ∫ q, ⟪du q.1, (q.2 : E3)⟫ ^ 2 ∂(D.posMeasure.prod sphereProb) ≤ 0 := by
    rw [← h, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (s1.const_mul _) (s2.const_mul _)]
    refine integral_mono_ae ((s1.const_mul _).sub (s2.const_mul _))
      ((hW.memLp.integrable_mul_two hg.memLp_deriv).add
        (hW.memLp_deriv.integrable_mul_two hg.memLp)) ?_
    have hz : ∀ᵐ q ∂(D.posMeasure.prod sphereProb), q.1.2 ∈ Icc 0 D.L :=
      Measure.quasiMeasurePreserving_fst.ae (D.ae_mem_box.mono fun _ hx => hx.2)
    filter_upwards [hz] with q hq
    set d := ⟪du q.1, (q.2 : E3)⟫
    have h1 : q.1.2 ^ 2 ≤ D.L ^ 2 := pow_le_pow_left₀ hq.1 hq.2 2
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg d)
    nlinarith [sq_nonneg (u q.1 * mu q.2 + 2 * (d * q.1.2))]
  have f1 : ∫ q, u q.1 ^ 2 * mu q.2 ^ 2 ∂(D.posMeasure.prod sphereProb) =
      (∫ x, u x ^ 2 ∂D.posMeasure) * (1 / 3) := by
    rw [integral_prod_mul (fun x => u x ^ 2) (fun Ω => mu Ω ^ 2), integral_mu_sq]
  have f2 : ∫ q, ⟪du q.1, (q.2 : E3)⟫ ^ 2 ∂(D.posMeasure.prod sphereProb) =
      (∫ x, ‖du x‖ ^ 2 ∂D.posMeasure) * (1 / 3) := by
    rw [integral_prod _ s2, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [integral_inner_sq_sphereProb]
    ring
  rw [f1, f2] at hle
  linarith

variable (D)

/-- The gradients of the `H¹` functions with the constant traces `0` on `z = 0` and `1` on
`z = L`. -/
def potentialGradients : Set (Lp E3 2 D.posMeasure) :=
  {d | ∃ u, D.H1 u d (fun _ => 0) (fun _ => 1)}

variable {D}

theorem midpoint_mem_potentialGradients {d d' : Lp E3 2 D.posMeasure}
    (h : d ∈ D.potentialGradients) (h' : d' ∈ D.potentialGradients) :
    (1 / 2 : ℝ) • (d + d') ∈ D.potentialGradients := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  have h1 := hu.lincomb hu' (1 / 2) (1 / 2)
  refine ⟨fun x => 1 / 2 * u x + 1 / 2 * u' x,
    H1.congr (u := fun x => 1 / 2 * u x + 1 / 2 * u' x)
      (du := fun x => (1 / 2 : ℝ) • d x + (1 / 2 : ℝ) • d' x) ?_ (ae_eq_refl _) ?_⟩
  · convert h1 using 2 <;> norm_num
  · filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (d + d'), Lp.coeFn_add d d'] with x h2 h3
    rw [h2, Pi.smul_apply, h3, Pi.add_apply, smul_add]

/-- The gradients of the `H¹` functions with fixed constant traces are closed in `L²`. -/
theorem isClosed_potentialGradients : IsClosed D.potentialGradients := by
  refine IsSeqClosed.isClosed fun d d' hd hlim => ?_
  choose u hu using hd
  set U : ℕ → Lp ℝ 2 D.posMeasure := fun n => (hu n).memLp.toLp (u n) with hU
  have hUu : ∀ n, U n =ᵐ[D.posMeasure] u n := fun n => (hu n).memLp.coeFn_toLp
  have hL := D.L_pos
  have hdist : ∀ n m, ‖U n - U m‖ ≤ 2 * D.L * ‖d n - d m‖ := by
    intro n m
    have h1 := (hu n).lincomb (hu m) 1 (-1)
    have h2 : D.H1 (U n - U m : Lp ℝ 2 D.posMeasure) (d n - d m : Lp E3 2 D.posMeasure)
        (fun _ => 0) (fun _ => 0) := by
      refine H1.congr (u := fun x => 1 * u n x + -1 * u m x)
        (du := fun x => (1 : ℝ) • d n x + (-1 : ℝ) • d m x) ?_ ?_ ?_
      · convert h1 using 2 <;> norm_num
      · filter_upwards [Lp.coeFn_sub (U n) (U m), hUu n, hUu m] with x k1 k2 k3
        rw [k1, Pi.sub_apply, k2, k3]
        ring
      · filter_upwards [Lp.coeFn_sub (d n) (d m)] with x k1
        rw [k1, Pi.sub_apply, one_smul, neg_one_smul, sub_eq_add_neg]
    have h3 := h2.poincare
    have n1 : ‖U n - U m‖ ^ 2 = ∫ x, (U n - U m : Lp ℝ 2 D.posMeasure) x ^ 2 ∂D.posMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have n2 : ‖d n - d m‖ ^ 2 =
        ∫ x, ‖(d n - d m : Lp E3 2 D.posMeasure) x‖ ^ 2 ∂D.posMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [real_inner_self_eq_norm_sq]
    rw [← n1, ← n2] at h3
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ _ := h3
      _ = _ := by ring
  have hcau : CauchySeq U := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε / (2 * D.L)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1 ⊢
    refine (hdist n N).trans_lt ?_
    rwa [lt_div_iff₀' (by positivity)] at h1
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨V, Lp.memLp V, Lp.memLp d', (hu 0).memLp_trace0, (hu 0).memLp_traceL,
    fun w hw hwx hwy e => ?_⟩
  have g1 := D.memLp_pos_of_continuous (continuous_fderiv_slabDir hw e)
  have g2 := D.memLp_pos_of_continuous hw.continuous
  have g3 : MemLp (fun x => w x • e) 2 D.posMeasure := by
    refine (g2.const_mul ‖e‖).mono (hw.continuous.smul continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, norm_norm, mul_comm]
  have key : ∀ (A : Lp ℝ 2 D.posMeasure) (b : Lp E3 2 D.posMeasure),
      ∫ x, (A x * fderiv ℝ w x (slabDir e) + ⟪b x, e⟫ * w x) ∂D.posMeasure =
        ⟪A, g1.toLp _⟫ + ⟪b, g3.toLp _⟫ := by
    intro A b
    rw [integral_add ((Lp.memLp A).integrable_mul_two g1)
      ((memLp_grad_inner (Lp.memLp b) e).integrable_mul_two g2), L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [g1.coeFn_toLp] with x hx
      rw [hx]
      simp [mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [g3.coeFn_toLp] with x hx
      rw [hx, real_inner_smul_right, mul_comm]
  rw [key]
  have hn : ∀ n, ⟪U n, g1.toLp _⟫ + ⟪d n, g3.toLp _⟫ =
      e 2 * ((∫ y, (1 : ℝ) * w (y, D.L) ∂cellProb D.Lx D.Ly)
        - ∫ y, (0 : ℝ) * w (y, 0) ∂cellProb D.Lx D.Ly) := by
    intro n
    rw [← key]
    exact ((hu n).congr (hUu n).symm (ae_eq_refl _)).green w hw hwx hwy e
  have hl : Tendsto (fun n => ⟪U n, g1.toLp _⟫ + ⟪d n, g3.toLp _⟫) atTop
      (𝓝 (⟪V, g1.toLp _⟫ + ⟪d', g3.toLp _⟫)) :=
    (hV.inner tendsto_const_nhds).add (hlim.inner tendsto_const_nhds)
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun n => (hn n).symm)

end Slab

end RadiativeBounds
