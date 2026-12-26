-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.AbsorptionCalculus
public import RadiativeBounds.Transport.Absorption
public import RadiativeBounds.Transport.LayerTrials

/-!
# The trial functions of the absorption bounds

The odd profile `μ/(2|μ| + x)` in the antisymmetric slab problem, the hyperbolic even trial
function in the symmetric one, and the exponentially decaying trial functions in the half-space and
in thick slabs. The transmittance of a thick slab tends to zero, and the reflectance of a
half-space is non-negative.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds.LayerTrial

theorem cosine_neg (Ω : S2) : mu (-Ω) = -mu Ω := by simp [mu]

/-! ### Collision energy of an odd profile -/

theorem depth_nonneg (D : Slab) {f : SlabPos → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ D.depth f :=
  intervalIntegral.integral_nonneg D.L_pos.le fun _ _ => integral_nonneg fun _ => hf _

theorem gMinOdd3_mem (M : Medium SlabPos) (x : SlabPos) :
    -1 ≤ M.gMinOdd3 x ∧ M.gMinOdd3 x ≤ 0 :=
  ⟨le_min (by norm_num) (le_ciInf fun k => (M.g_mem _ x).1), min_le_left _ _⟩

theorem starCoeff_mem (M : Medium SlabPos) (x : SlabPos) :
    0 ≤ M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) ∧
      M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) ≤ 2 * M.χ x := by
  obtain ⟨h1, h2⟩ := gMinOdd3_mem M x
  obtain ⟨h3, h4⟩ := M.ω₀_mem x
  have h5 := M.χ_nonneg x
  have h6 : M.ω₀ x * M.gMinOdd3 x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3 h2
  have h7 : -1 ≤ M.ω₀ x * M.gMinOdd3 x := by nlinarith
  constructor
  · exact mul_nonneg h5 (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - M.ω₀ x * M.gMinOdd3 x ≤ 2) h5]

theorem tauStar_nonneg (D : Slab) (M : Medium SlabPos) : 0 ≤ D.tauStar M :=
  depth_nonneg D fun x => (starCoeff_mem M x).1

theorem tauTr_nonneg (D : Slab) (M : Medium SlabPos) : 0 ≤ D.tauTr M :=
  depth_nonneg D fun x => M.χtr_nonneg x

theorem tauAbs_nonneg (D : Slab) (M : Medium SlabPos) : 0 ≤ D.tauAbs M :=
  depth_nonneg D fun x => M.χa_nonneg x

/-- The collision energy of an odd profile `f(μ)` in a slab. -/
theorem energy_profile_le (D : Slab) (M : Medium SlabPos) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∃ C, ∀ t, |f t| ≤ C) (hodd : ∀ t, f (-t) = -f t) :
    D.data.energy M (fun q => f (mu q.2)) ≤
      D.tauStar M * ((∫ t in (0 : ℝ)..1, f t ^ 2) - 3 * (∫ t in (0 : ℝ)..1, t * f t) ^ 2)
        + 3 * D.tauTr M * (∫ t in (0 : ℝ)..1, t * f t) ^ 2 := by
  have hν : IsProbabilityMeasure (cellProb D.Lx D.Ly) := D.valid.prob_ν
  have hfin : IsFiniteMeasure (strip D.Lx D.Ly (Ioo 0 D.L)) := inferInstance
  have hφc : Continuous fun Ω : S2 => f (mu Ω) := hf.comp continuous_cosine
  have hφ : MemLp (fun Ω : S2 => f (mu Ω)) 2 sphereProb := memLp_of_continuous_sphere hφc
  have hF : MemLp (fun q : SlabPos × S2 => f (mu q.2)) 2
      ((strip D.Lx D.Ly (Ioo 0 D.L)).prod sphereProb) := by
    obtain ⟨C, hC⟩ := hb
    exact MemLp.of_bound (hφc.comp continuous_snd).aestronglyMeasurable C
      (Eventually.of_forall fun q => hC _)
  have e1 : ∫ Ω, f (mu Ω) ^ 2 ∂sphereProb = ∫ t in (0 : ℝ)..1, f t ^ 2 :=
    integral_cosine_of_even (f := fun t => f t ^ 2) (by fun_prop) fun t => by
      rw [hodd, neg_sq]
  have e2 : ∫ Ω, mu Ω * f (mu Ω) ∂sphereProb = ∫ t in (0 : ℝ)..1, t * f t :=
    integral_cosine_of_even (f := fun t => t * f t) (by fun_prop) fun t => by
      rw [hodd, neg_mul_neg]
  set a2 := ∫ t in (0 : ℝ)..1, f t ^ 2
  set m := ∫ t in (0 : ℝ)..1, t * f t
  have hK : Integrable (fun q : SlabPos × S2 => f (mu q.2) *
      M.collision (fun q => f (mu q.2)) q) ((strip D.Lx D.Ly (Ioo 0 D.L)).prod sphereProb) :=
    hF.integrable_mul (M.memLp_collision hF)
  obtain ⟨C, hC⟩ := M.χ_bounded
  have d1 := integral_eq_depth D (f := fun x => M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x))
    (M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul M.measurable_gMinOdd3)))
    (C := 2 * C) fun x => by
      rw [abs_of_nonneg (starCoeff_mem M x).1]
      linarith [(starCoeff_mem M x).2, hC x]
  have d2 := integral_orderCoeff D M 1
  have hpt : ∀ x : SlabPos, ∫ Ω, f (mu Ω) * M.collision (fun q => f (mu q.2)) (x, Ω) ∂sphereProb ≤
      M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) * (a2 - 3 * m ^ 2)
        + orderCoeff M 1 x * (3 * m ^ 2) := fun x => by
    have h1 := M.integral_mul_collision_slice x (f := fun q => f (mu q.2)) hφ hφ
    have h2 := M.zonal_scatter_ge_three x vertical hf.measurable hb hodd
    simp only [inner_vertical] at h2
    rw [e1, e2] at h2
    have h3 : ∫ Ω, f (mu Ω) * f (mu Ω) ∂sphereProb = a2 := by
      rw [← e1]
      simp only [sq]
    have h4 : ∫ Ω, f (mu Ω) * sphereConv (M.p x) (fun Ω => f (mu Ω)) Ω ∂sphereProb =
        ∫ Ω : S2, f (mu Ω) * ∫ Ω' : S2, M.p x ⟪(Ω : E3), (Ω' : E3)⟫ * f (mu Ω') ∂sphereProb
          ∂sphereProb := rfl
    rw [h1, h3, h4]
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (M.χ_nonneg x) (M.ω₀_mem x).1)
    simp only [orderCoeff]
    linarith
  have h6 : D.data.energy M (fun q => f (mu q.2)) =
      ∫ x, ∫ Ω, f (mu Ω) * M.collision (fun q => f (mu q.2)) (x, Ω) ∂sphereProb
        ∂strip D.Lx D.Ly (Ioo 0 D.L) := by
    change ∫ q : SlabPos × S2, _ ∂((strip D.Lx D.Ly (Ioo 0 D.L)).prod sphereProb) = _
    exact integral_prod _ hK
  have i1 := d1.1.mul_const (a2 - 3 * m ^ 2)
  have i2 := d2.1.mul_const (3 * m ^ 2)
  have h7 : ∫ x, (M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) * (a2 - 3 * m ^ 2)
      + orderCoeff M 1 x * (3 * m ^ 2)) ∂D.posMeasure =
      D.tauStar M * (a2 - 3 * m ^ 2) + 3 * D.tauTr M * m ^ 2 := by
    rw [integral_add i1 i2, integral_mul_const, integral_mul_const, d1.2, d2.2, orderCoeff_one]
    simp only [Slab.tauStar, Slab.tauTr]
    ring
  rw [h6, ← h7]
  exact integral_mono hK.integral_prod_left (i1.add i2) hpt

/-! ### The profile `t/(2|t| + x)` -/

/-- The optimal odd profile of the dual problem. -/
def oddProfile (x t : ℝ) : ℝ := t / (2 * |t| + x)

section Profile

variable {x : ℝ}

theorem oddProfile_neg (x t : ℝ) : oddProfile x (-t) = -oddProfile x t := by
  simp [oddProfile, neg_div]

theorem hasDerivAt_oddProfile (hx : 0 < x) (t : ℝ) :
    HasDerivAt (oddProfile x) (x / (2 * |t| + x) ^ 2) t := by
  have hp : ∀ {t : ℝ}, 0 ≤ t → HasDerivAt (fun t : ℝ => t / (2 * t + x))
      (x / (2 * t + x) ^ 2) t := fun {t} ht => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t + x) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const x
    have h2 : HasDerivAt (fun t : ℝ => t / (2 * t + x))
        ((1 * (2 * t + x) - t * 2) / (2 * t + x) ^ 2) t :=
      (hasDerivAt_id t).div h1 (by positivity)
    refine h2.congr_deriv ?_
    ring
  have hn : ∀ {t : ℝ}, t ≤ 0 → HasDerivAt (fun t : ℝ => t / (2 * -t + x))
      (x / (2 * -t + x) ^ 2) t := fun {t} ht => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * -t + x) (-2) t := by
      simpa using ((hasDerivAt_id t).neg.const_mul 2).add_const x
    have h2 : HasDerivAt (fun t : ℝ => t / (2 * -t + x))
        ((1 * (2 * -t + x) - t * -2) / (2 * -t + x) ^ 2) t :=
      (hasDerivAt_id t).div h1 (by linarith)
    refine h2.congr_deriv ?_
    ring
  rcases lt_trichotomy t 0 with h | h | h
  · rw [abs_of_neg h]
    refine (hn h.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [oddProfile, abs_of_neg hy]
  · subst h
    have h1 : HasDerivWithinAt (oddProfile x) (x / (2 * |0| + x) ^ 2) (Iic 0) 0 := by
      have h2 := (hn le_rfl).hasDerivWithinAt (s := Iic 0)
      rw [neg_zero] at h2
      rw [abs_zero]
      exact h2.congr (fun y hy => by rw [oddProfile, abs_of_nonpos hy]) (by simp [oddProfile])
    have h3 : HasDerivWithinAt (oddProfile x) (x / (2 * |0| + x) ^ 2) (Ici 0) 0 := by
      have h2 := (hp le_rfl).hasDerivWithinAt (s := Ici 0)
      rw [abs_zero]
      exact h2.congr (fun y hy => by rw [oddProfile, abs_of_nonneg hy]) (by simp [oddProfile])
    simpa [Iic_union_Ici] using h1.union h3
  · rw [abs_of_pos h]
    refine (hp h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [oddProfile, abs_of_pos hy]

theorem contDiff_oddProfile (hx : 0 < x) : ContDiff ℝ 1 (oddProfile x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_oddProfile hx t).differentiableAt, ?_⟩
  rw [show deriv (oddProfile x) = fun t => x / (2 * |t| + x) ^ 2 from
    funext fun t => (hasDerivAt_oddProfile hx t).deriv]
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  positivity

theorem abs_oddProfile_le (hx : 0 < x) (t : ℝ) : |oddProfile x t| ≤ 1 := by
  have h1 : 0 < 2 * |t| + x := by positivity
  rw [oddProfile, abs_div, abs_of_pos h1, div_le_one h1]
  linarith [abs_nonneg t]

end Profile

/-! ### The antisymmetric problem -/

/-- The value of the dual bound of the antisymmetric problem at the optimal multiple of
`μ/(2|μ| + x)`, for every `x ≥ τ_*`. -/
theorem Lstar_le_net (D : Slab) (M : Medium SlabPos) {I DI : SlabPos × S2 → ℝ}
    {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.data.Solution M 1 (-1) I DI I0 IL) {x : ℝ} (hx : 0 < x)
    (hτ : D.tauStar M ≤ x) : Lstar x (D.tauTr M) ≤ D.data.net 1 (-1) I0 IL := by
  set l := Lfun x with hl
  have hl0 : 0 < l := AbsorptionCalculus.Lfun_pos hx
  have hl1 : 3 / 4 * x * l < 1 := AbsorptionCalculus.mul_Lfun_lt hx
  have hmean := AbsorptionCalculus.Lfun_eq_mean hx
  rw [← hl] at hmean
  have hτtr := tauTr_nonneg D M
  set k := 1 - 3 / 4 * (x - D.tauTr M) * l with hk
  have hk0 : 0 < k := by
    have : 0 ≤ D.tauTr M * l := mul_nonneg hτtr hl0.le
    rw [hk]
    linarith
  set C := 2 / k with hC
  have hCk : C * k = 2 := by rw [hC]; field_simp
  have hfc := (contDiff_oddProfile hx).continuous
  -- the trial function
  have hW := slab_W D (h := fun _ => C) (p := oddProfile x) contDiff_const (contDiff_oddProfile hx)
  have hodd : ∀ {Z : Type} (q : Z × S2), parity (fun q : Z × S2 => C * oddProfile x (mu q.2)) q =
      -(C * oddProfile x (mu q.2)) := fun q => by
    simp only [parity, cosine_neg, oddProfile_neg, mul_neg]
  have hQ : D.data.DualEnergyEven M
      (fun q => deriv (fun _ => C) q.1.2 * mu q.2 * oddProfile x (mu q.2)) 0 := by
    intro g hg _
    have h1 := D.valid.energy_nonneg M hg
    simpa using h1
  have hb := hI.dual_bound D.valid hW (Eventually.of_forall fun q => hodd q)
    (Eventually.of_forall fun q => hodd q) (Eventually.of_forall fun q => hodd q) hQ
  have w0 : D.data.w0 = 1 := rfl
  have wL : D.data.wL = 1 := rfl
  have hE := energy_profile_le D M (f := fun t => C * oddProfile x t) (by fun_prop)
    ⟨|C|, fun t => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_oddProfile_le hx t)⟩
    fun t => by rw [oddProfile_neg, mul_neg]
  have s1 := slab_half_cosine D (h := fun t => C * oddProfile x t) (by fun_prop)
  have s2 := slab_half_cosine D (h := fun t => (C * oddProfile x t) ^ 2) (by fun_prop)
  rw [w0, wL, s1, s2] at hb
  -- the three integrals
  set m := ∫ t in (0 : ℝ)..1, t * (C * oddProfile x t) with hm
  set b := ∫ t in (0 : ℝ)..1, t * (C * oddProfile x t) ^ 2 with hbdef
  set a2 := ∫ t in (0 : ℝ)..1, (C * oddProfile x t) ^ 2 with ha2
  have hprof : ∀ t ∈ uIcc (0 : ℝ) 1, oddProfile x t = t / (2 * t + x) ∧ 2 * t + x ≠ 0 :=
    fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      refine ⟨by rw [oddProfile, abs_of_nonneg ht.1], ?_⟩
      linarith [ht.1]
  have v1 : m = C * (l / 4) := by
    rw [hm, ← hmean, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [(hprof t ht).1]
    ring
  have v2 : 2 * b + x * a2 = C ^ 2 * (l / 4) := by
    rw [hbdef, ha2, ← hmean, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h2 := (hprof t ht).2
    simp only [(hprof t ht).1]
    field_simp
  have v3 : 3 * m ^ 2 ≤ a2 := by
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..1, (C * oddProfile x t - 3 * m * t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h2 : ∫ t in (0 : ℝ)..1, (C * oddProfile x t - 3 * m * t) ^ 2 =
        a2 - 6 * m * m + 9 * m ^ 2 * (1 / 3) := by
      have h3 : ∀ t : ℝ, (C * oddProfile x t - 3 * m * t) ^ 2 =
          ((C * oddProfile x t) ^ 2 - 6 * m * (t * (C * oddProfile x t))) + 9 * m ^ 2 * t ^ 2 :=
        fun t => by ring
      simp only [h3]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      rfl
    rw [h2] at h1
    linarith
  have v4 := mul_le_mul_of_nonneg_right hτ (sub_nonneg.2 v3)
  have v5 : Lstar x (D.tauTr M) = C * l / 2 := by
    rw [Lstar, ← hl, ← hk, hC]
    field_simp
  have v6 : 4 * m - C ^ 2 * (l / 4) + 3 * (x - D.tauTr M) * m ^ 2 = C * l / 2 := by
    have h1 : 4 * m - C ^ 2 * (l / 4) + 3 * (x - D.tauTr M) * m ^ 2 =
        C * l - C * l / 4 * (C * k) := by
      rw [v1, hk]
      ring
    rw [h1, hCk]
    ring
  rw [v5, ← v6, ← v2]
  linarith

/-- The dual bound of the antisymmetric problem. -/
theorem Lstar_tauStar_le_net (D : Slab) (M : Medium SlabPos) {I DI : SlabPos × S2 → ℝ}
    {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.data.Solution M 1 (-1) I DI I0 IL) :
    Lstar (D.tauStar M) (D.tauTr M) ≤ D.data.net 1 (-1) I0 IL := by
  rcases (tauStar_nonneg D M).eq_or_lt with h0 | h0
  · have hτtr := tauTr_nonneg D M
    have h1 : Tendsto (fun x => Lstar x (D.tauTr M)) (𝓝[>] 0) (𝓝 (Lstar 0 (D.tauTr M))) := by
      have hL := AbsorptionCalculus.tendsto_Lfun_zero
      have hL0 : Lfun 0 = 1 := by simp [Lfun]
      have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simp only [Lstar, hL0]
      refine hL.div (tendsto_const_nhds.sub (((hid.sub_const _).const_mul _).mul hL)) ?_
      have : 0 ≤ 3 / 4 * D.tauTr M := by positivity
      linarith
    rw [← h0]
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Lstar_le_net D M hI hx (h0 ▸ le_of_lt hx)
  · exact Lstar_le_net D M hI h0 le_rfl

/-! ### Exponentially decaying trial functions -/

section Decay

variable {S : Set ℝ} {k c : ℝ}

/-- The amplitude `c e^{-k z}`. -/
def decay (c k z : ℝ) : ℝ := c * Real.exp (-k * z)

theorem hasDerivAt_decay (c k z : ℝ) : HasDerivAt (decay c k) (decay (-(c * k)) k z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -k * z) (-k) z := by
    simpa using (hasDerivAt_id z).const_mul (-k)
  have h2 : HasDerivAt (decay c k) (c * (Real.exp (-k * z) * -k)) z := h1.exp.const_mul c
  refine h2.congr_deriv ?_
  unfold decay
  ring

theorem deriv_decay (c k : ℝ) : deriv (decay c k) = decay (-(c * k)) k :=
  funext fun z => (hasDerivAt_decay c k z).deriv

theorem contDiff_decay (c k : ℝ) : ContDiff ℝ 1 (decay c k) := by
  unfold decay
  fun_prop

theorem integral_decay_sq (hk : 0 < k) (hS : S ⊆ Ioi 0) (c : ℝ) :
    IntegrableOn (fun z => decay c k z ^ 2) S ∧
      ∫ z in S, decay c k z ^ 2 = c ^ 2 * ∫ z in S, Real.exp (-k * z) ^ 2 ∧
      ∫ z in S, Real.exp (-k * z) ^ 2 ≤ 1 / (2 * k) := by
  obtain ⟨h1, h2⟩ := AbsorptionCalculus.integral_exp_two_mul_Ioi hk
  have h3 : ∀ z, decay c k z ^ 2 = c ^ 2 * Real.exp (-k * z) ^ 2 := fun z => by
    rw [decay, mul_pow]
  simp only [h3]
  refine ⟨(h1.mono_set hS).const_mul _, integral_const_mul _ _, ?_⟩
  rw [← h2]
  exact setIntegral_mono_set h1 (Eventually.of_forall fun z => sq_nonneg _)
    (Eventually.of_forall hS)

theorem memLp_decay (hk : 0 < k) (hS : S ⊆ Ioi 0) (c : ℝ) :
    MemLp (decay c k) 2 (volume.restrict S) :=
  (memLp_two_iff_integrable_sq (contDiff_decay c k).continuous.aestronglyMeasurable).2
    (integral_decay_sq hk hS c).1

variable {Lx Ly : ℝ} [IsProbabilityMeasure (cellProb Lx Ly)]

/-- The even trial function `c e^{-κ z}`: collision energy and dual energy. -/
theorem primal_decay (M : Medium SlabPos) (hS : S ⊆ Ioi 0) {a H : ℝ}
    (ha : 0 < a) (hH : 0 < H)
    (hA : ∀ᵐ z ∂volume.restrict S, ∫ y, M.χa (y, z) ∂cellProb Lx Ly ≤ a)
    (hHr : ∀ᵐ z ∂volume.restrict S, H ≤ layerHarmonic Lx Ly M.χtr z) (c : ℝ) :
    ∃ Q : ℝ, (∀ f, MemLp f 2 ((strip Lx Ly S).prod sphereProb) →
        -2 * ∫ q, f q * (deriv (decay c (√(3 * a * H))) q.1.2 * mu q.2 *
            (legendreP 0).eval (mu q.2)) ∂((strip Lx Ly S).prod sphereProb) ≤
          (∫ q, f q * M.collision f q ∂((strip Lx Ly S).prod sphereProb)) + Q) ∧
      (∫ q, decay c (√(3 * a * H)) q.1.2 * (legendreP 0).eval (mu q.2) *
          M.collision (fun q => decay c (√(3 * a * H)) q.1.2 * (legendreP 0).eval (mu q.2)) q
            ∂((strip Lx Ly S).prod sphereProb)) + Q ≤ c ^ 2 * √(a / (3 * H)) := by
  set κ := √(3 * a * H) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ2 : κ ^ 2 = 3 * a * H := Real.sq_sqrt (by positivity)
  obtain ⟨i1, e1, b1⟩ := integral_decay_sq hκ0 hS c
  obtain ⟨i2, e2, -⟩ := integral_decay_sq hκ0 hS (-(c * κ))
  set J := ∫ z in S, Real.exp (-κ * z) ^ 2 with hJ
  refine ⟨1 / 3 / H * ((c * κ) ^ 2 * J), fun f hf => ?_, ?_⟩
  · have h := dual_energy_two_orders M (j := 1) (l := 1) (α := 1) (β := 0) (Or.inl (by simp))
      (memLp_decay hκ0 hS (-(c * κ))) hH hH hHr hHr hf
    rw [e2] at h
    have h2 : ∀ q : SlabPos × S2, deriv (decay c κ) q.1.2 * mu q.2 * (legendreP 0).eval (mu q.2) =
        decay (-(c * κ)) κ q.1.2 *
          (1 * (legendreP 1).eval (mu q.2) + 0 * (legendreP 1).eval (mu q.2)) := fun q => by
      rw [deriv_decay, legendreP_zero, legendreP_one]
      simp
    simp only [h2]
    refine h.trans (le_of_eq ?_)
    norm_num
  · have h := energy_order_le (Lx := Lx) (Ly := Ly) M 0 i1 (A := a) (by
      rw [orderCoeff_zero]
      exact hA)
    rw [e1] at h
    have h3 : a * (c ^ 2 * J) / (2 * ((0 : ℕ) : ℝ) + 1) + 1 / 3 / H * ((c * κ) ^ 2 * J) =
        c ^ 2 * (2 * a * J) := by
      rw [mul_pow, hκ2]
      push_cast
      field_simp
      ring
    have h4 : 2 * a * J ≤ √(a / (3 * H)) := by
      have h5 : √(a / (3 * H)) = a / κ := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, hκ2]
        field_simp
      rw [h5]
      calc 2 * a * J ≤ 2 * a * (1 / (2 * κ)) := by gcongr
        _ = a / κ := by field_simp
    calc _ ≤ a * (c ^ 2 * J) / (2 * ((0 : ℕ) : ℝ) + 1) + 1 / 3 / H * ((c * κ) ^ 2 * J) := by
          gcongr
      _ = c ^ 2 * (2 * a * J) := h3
      _ ≤ _ := by gcongr

theorem eval_legendreP_two (t : ℝ) : (legendreP 2).eval t = (3 * t ^ 2 - 1) / 2 := by
  simp [legendreP]
  ring

/-- The odd trial function `c μ e^{-k z}`: collision energy and dual energy. -/
theorem dual_decay (M : Medium SlabPos) (hS : S ⊆ Ioi 0) {t Ha H2 : ℝ}
    (ht : 0 ≤ t) (hHa : 0 < Ha) (hH2 : 0 < H2)
    (hT : ∀ᵐ z ∂volume.restrict S, ∫ y, M.χtr (y, z) ∂cellProb Lx Ly ≤ t)
    (h0 : ∀ᵐ z ∂volume.restrict S, Ha ≤ layerHarmonic Lx Ly M.χa z)
    (h2 : ∀ᵐ z ∂volume.restrict S,
      H2 ≤ layerHarmonic Lx Ly (fun x => M.χ x * (1 - M.ω₀ x * M.g 2 x)) z) (c : ℝ) (hk : 0 < k) :
    ∃ Q : ℝ, (∀ f, MemLp f 2 ((strip Lx Ly S).prod sphereProb) →
        -2 * ∫ q, f q * (deriv (decay c k) q.1.2 * mu q.2 *
            (legendreP 1).eval (mu q.2)) ∂((strip Lx Ly S).prod sphereProb) ≤
          (∫ q, f q * M.collision f q ∂((strip Lx Ly S).prod sphereProb)) + Q) ∧
      (∫ q, decay c k q.1.2 * (legendreP 1).eval (mu q.2) *
          M.collision (fun q => decay c k q.1.2 * (legendreP 1).eval (mu q.2)) q
            ∂((strip Lx Ly S).prod sphereProb)) + Q ≤
        c ^ 2 * (t / (6 * k) + k / 2 * (1 / (9 * Ha) + 4 / (45 * H2))) := by
  obtain ⟨i1, e1, b1⟩ := integral_decay_sq hk hS c
  obtain ⟨i2, e2, -⟩ := integral_decay_sq hk hS (-(c * k))
  set J := ∫ z in S, Real.exp (-k * z) ^ 2 with hJ
  refine ⟨(1 / (9 * Ha) + 4 / (45 * H2)) * ((c * k) ^ 2 * J), fun f hf => ?_, ?_⟩
  · have h := dual_energy_two_orders M (j := 0) (l := 2) (α := 1 / 3) (β := 2 / 3)
      (Or.inr (by norm_num)) (memLp_decay hk hS (-(c * k))) hHa hH2
      (by rw [orderCoeff_zero]; exact h0) h2 hf
    rw [e2] at h
    have h3 : ∀ q : SlabPos × S2, deriv (decay c k) q.1.2 * mu q.2 * (legendreP 1).eval (mu q.2) =
        decay (-(c * k)) k q.1.2 *
          (1 / 3 * (legendreP 0).eval (mu q.2) + 2 / 3 * (legendreP 2).eval (mu q.2)) := fun q => by
      rw [deriv_decay, legendreP_zero, legendreP_one, eval_legendreP_two]
      simp
      ring
    simp only [h3]
    refine h.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  · have h := energy_order_le (Lx := Lx) (Ly := Ly) M 1 i1 (A := t) hT
    rw [e1] at h
    have h3 : t * (c ^ 2 * J) / (2 * ((1 : ℕ) : ℝ) + 1)
        + (1 / (9 * Ha) + 4 / (45 * H2)) * ((c * k) ^ 2 * J) =
        c ^ 2 * ((t / 3 + k ^ 2 * (1 / (9 * Ha) + 4 / (45 * H2))) * J) := by
      push_cast
      ring
    calc _ ≤ t * (c ^ 2 * J) / (2 * ((1 : ℕ) : ℝ) + 1)
          + (1 / (9 * Ha) + 4 / (45 * H2)) * ((c * k) ^ 2 * J) := by gcongr
      _ = c ^ 2 * ((t / 3 + k ^ 2 * (1 / (9 * Ha) + 4 / (45 * H2))) * J) := h3
      _ ≤ c ^ 2 * ((t / 3 + k ^ 2 * (1 / (9 * Ha) + 4 / (45 * H2))) * (1 / (2 * k))) := by gcongr
      _ = _ := by
        field_simp
        ring

end Decay

/-! ### Even and odd height functions -/

theorem parity_heightP0 {Z : Type*} (u : Z → ℝ) :
    parity (fun q : Z × S2 => u q.1 * (legendreP 0).eval (mu q.2)) =
      fun q => u q.1 * (legendreP 0).eval (mu q.2) := by
  funext q
  simp [parity, legendreP_zero]

theorem parity_heightP1 {Z : Type*} (u : Z → ℝ) :
    parity (fun q : Z × S2 => u q.1 * (legendreP 1).eval (mu q.2)) =
      -fun q => u q.1 * (legendreP 1).eval (mu q.2) := by
  funext q
  simp [parity, legendreP_one, cosine_neg]

theorem contDiff_legendreP_eval (l : ℕ) : ContDiff ℝ 1 fun t : ℝ => (legendreP l).eval t := by
  simpa only [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) (legendreP l) 1

/-! ### The sandwich in the half-space -/

section HalfSpace

variable {Lx Ly : ℝ} {M : Medium SlabPos} {I DI : SlabPos × S2 → ℝ} {I0 : (ℝ × ℝ) × S2 → ℝ}

/-- An admissible half-space solution is a solution in the transport system of the half-space. -/
theorem halfData_solution (hI : IsHalfSolution Lx Ly M I DI I0) :
    (halfData Lx Ly).Solution M 1 0 I DI I0 (fun _ => 0) :=
  ⟨halfData_W_of Lx Ly hI.mem_W2, hI.transfer, hI.incoming0, Eventually.of_forall fun _ _ => rfl⟩

theorem half_primal (hx : 0 < Lx) (hy : 0 < Ly) (hI : IsHalfSolution Lx Ly M I DI I0) {a H : ℝ}
    (ha : 0 < a) (hH : 0 < H)
    (hA : ∀ᵐ z ∂volume.restrict (Ioi 0), ∫ y, M.χa (y, z) ∂cellProb Lx Ly ≤ a)
    (hHr : ∀ᵐ z ∂volume.restrict (Ioi 0), H ≤ layerHarmonic Lx Ly M.χtr z) (c : ℝ) :
    (1 - fluxDown Lx Ly I0) / 4 ≤ (1 - c) ^ 2 / 2 + c ^ 2 * √(a / (3 * H)) := by
  have hV := halfData_valid hx hy
  have hν : IsProbabilityMeasure (cellProb Lx Ly) := hV.prob_ν
  obtain ⟨Q, hQ, hle⟩ := primal_decay (Lx := Lx) (Ly := Ly) M Subset.rfl ha hH
    hA hHr c
  have hκ : 0 < √(3 * a * H) := by positivity
  have hW := half_W hx hy (contDiff_decay c (√(3 * a * H))) (contDiff_legendreP_eval 0)
    (memLp_decay hκ Subset.rfl _)
    (by rw [deriv_decay]; exact memLp_decay hκ Subset.rfl _)
  have hb := (halfData_solution hI).primal_bound hV hW
    (.of_eq (parity_heightP0 fun x : SlabPos => decay c (√(3 * a * H)) x.2))
    (.of_eq (parity_heightP0 fun _ : ℝ × ℝ => decay c (√(3 * a * H)) 0)) (.of_eq rfl)
    (Q := Q) fun f hf _ => hQ f hf
  have w0 : (halfData Lx Ly).w0 = 1 := rfl
  have wL : (halfData Lx Ly).wL = 0 := rfl
  have hn : (halfData Lx Ly).net 1 0 I0 (fun _ => 0) = (1 - fluxDown Lx Ly I0) / 4 := by
    rw [TransportData.net, w0, wL]
    change 1 * (1 * (1 - fluxDown Lx Ly I0) / 4) + _ = _
    ring
  have h0 : (halfData Lx Ly).half
      (fun q => (1 - decay c (√(3 * a * H)) 0 * (legendreP 0).eval (mu q.2)) ^ 2) =
        (1 - c) ^ 2 / 2 := by
    rw [← hV.half_const]
    congr 1
    funext q
    simp [decay, legendreP_zero]
  rw [hn, w0, wL, h0] at hb
  have hE : (halfData Lx Ly).energy M
      (fun q => decay c (√(3 * a * H)) q.1.2 * (legendreP 0).eval (mu q.2)) + Q ≤
        c ^ 2 * √(a / (3 * H)) := hle
  linarith

theorem half_dual (hx : 0 < Lx) (hy : 0 < Ly) (hI : IsHalfSolution Lx Ly M I DI I0) {t Ha H2 : ℝ}
    (ht : 0 ≤ t) (hHa : 0 < Ha) (hH2 : 0 < H2)
    (hT : ∀ᵐ z ∂volume.restrict (Ioi 0), ∫ y, M.χtr (y, z) ∂cellProb Lx Ly ≤ t)
    (h0 : ∀ᵐ z ∂volume.restrict (Ioi 0), Ha ≤ layerHarmonic Lx Ly M.χa z)
    (h2 : ∀ᵐ z ∂volume.restrict (Ioi 0),
      H2 ≤ layerHarmonic Lx Ly (fun x => M.χ x * (1 - M.ω₀ x * M.g 2 x)) z)
    (c : ℝ) {k : ℝ} (hk : 0 < k) :
    2 / 3 * c - c ^ 2 * (1 / 4 + t / (6 * k) + k / 2 * (1 / (9 * Ha) + 4 / (45 * H2))) ≤
      (1 - fluxDown Lx Ly I0) / 4 := by
  have hV := halfData_valid hx hy
  have hν : IsProbabilityMeasure (cellProb Lx Ly) := hV.prob_ν
  obtain ⟨Q, hQ, hle⟩ := dual_decay (Lx := Lx) (Ly := Ly) M Subset.rfl ht hHa hH2
    hT h0 h2 c hk
  have hW := half_W hx hy (contDiff_decay c k) (contDiff_legendreP_eval 1)
    (memLp_decay hk Subset.rfl _)
    (by rw [deriv_decay]; exact memLp_decay hk Subset.rfl _)
  have hb := (halfData_solution hI).dual_bound hV hW
    (.of_eq (parity_heightP1 fun x : SlabPos => decay c k x.2))
    (.of_eq (parity_heightP1 fun _ : ℝ × ℝ => decay c k 0))
    (.of_eq (by funext q; simp [parity])) (Q := Q) fun f hf _ => hQ f hf
  have w0 : (halfData Lx Ly).w0 = 1 := rfl
  have wL : (halfData Lx Ly).wL = 0 := rfl
  have hn : (halfData Lx Ly).net 1 0 I0 (fun _ => 0) = (1 - fluxDown Lx Ly I0) / 4 := by
    rw [TransportData.net, w0, wL]
    change 1 * (1 * (1 - fluxDown Lx Ly I0) / 4) + _ = _
    ring
  have hd0 : decay c k 0 = c := by simp [decay]
  have s1 : (halfData Lx Ly).half (fun q => decay c k 0 * (legendreP 1).eval (mu q.2)) =
      c / 3 := by
    rw [halfSpace_half_cosine hx hy (h := fun t => decay c k 0 * (legendreP 1).eval t)
      (by fun_prop), hd0]
    have : ∀ t : ℝ, t * (c * (legendreP 1).eval t) = c * t ^ 2 := fun t => by
      rw [legendreP_one, Polynomial.eval_X]
      ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have s2 : (halfData Lx Ly).half
      (fun q => (decay c k 0 * (legendreP 1).eval (mu q.2)) ^ 2) = c ^ 2 / 4 := by
    rw [halfSpace_half_cosine hx hy (h := fun t => (decay c k 0 * (legendreP 1).eval t) ^ 2)
      (by fun_prop), hd0]
    have : ∀ t : ℝ, t * (c * (legendreP 1).eval t) ^ 2 = c ^ 2 * t ^ 3 := fun t => by
      rw [legendreP_one, Polynomial.eval_X]
      ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [hn, w0, wL, s1, s2] at hb
  have hE : (halfData Lx Ly).energy M
      (fun q => decay c k q.1.2 * (legendreP 1).eval (mu q.2)) + Q ≤
        c ^ 2 * (t / (6 * k) + k / 2 * (1 / (9 * Ha) + 4 / (45 * H2))) := hle
  linarith

/-- The reflectance of a half-space is non-negative. -/
theorem half_flux_nonneg (hx : 0 < Lx) (hy : 0 < Ly) (hI : IsHalfSolution Lx Ly M I DI I0) :
    0 ≤ fluxDown Lx Ly I0 := by
  have hV := halfData_valid hx hy
  let u : ℕ → ℝ → ℝ := fun n z => TransportData.negSq (z / (n + 1) - 1)
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hd : ∀ (n : ℕ) (z : ℝ), HasDerivAt (u n) (2 * min (z / (n + 1) - 1) 0 * (1 / (n + 1))) z := by
    intro n z
    have h1 : HasDerivAt (fun z : ℝ => z / ((n : ℝ) + 1) - 1) (1 / (n + 1)) z :=
      ((hasDerivAt_id z).div_const _).sub_const 1
    exact (TransportData.hasDerivAt_negSq _).comp z h1
  have hu : ∀ n, ContDiff ℝ 1 (u n) := fun n =>
    TransportData.contDiff_negSq.comp (by fun_prop)
  have hz : ∀ᵐ q ∂(halfData Lx Ly).P, 0 < q.1.2 := by
    have : ∀ᵐ x ∂halfPos Lx Ly, 0 < x.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    exact Medium.ae_fst this
  have hmin : ∀ (n : ℕ) {z : ℝ}, 0 < z → |min (z / (n + 1) - 1) 0| ≤ 1 := fun n z hz => by
    have h1 : 0 < z / ((n : ℝ) + 1) := div_pos hz (hn n)
    rw [abs_le]
    exact ⟨le_min (by linarith) (by norm_num), (min_le_right _ _).trans zero_le_one⟩
  refine (halfData_solution hI).out0_nonneg_of_cutoff hV rfl rfl zero_le_one
    (v := fun n q => heightTest (u n) (fun _ => 1) (q.1, (q.2 : E3)))
    (Dv := fun n => slabStream (heightTest (u n) fun _ => 1))
    (v0 := fun n q => heightTest (u n) (fun _ => 1) ((q.1, 0), (q.2 : E3)))
    (vL := fun _ _ => 0) (K := 1) (d := fun n => 2 * (1 / ((n : ℝ) + 1)))
    (fun n => ⟨heightTest (u n) fun _ => 1, slabTest_heightTest (hu n) contDiff_const,
      ⟨n + 1, fun y z Ω hz => ?_⟩, rfl, rfl, rfl, rfl⟩) (fun n => ?_) (fun q => ?_) (fun n q => ?_)
      (fun n => ?_) ?_
  · have h1 : 0 ≤ z / ((n : ℝ) + 1) - 1 := by
      rw [sub_nonneg, one_le_div (hn n)]
      exact hz
    simp [heightTest, u, TransportData.negSq_of_nonneg h1]
  · filter_upwards [hz] with q hq
    simp only [heightTest, u, TransportData.negSq, mul_one, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hmin n hq)
  · simp only [heightTest, mul_one, u]
    have h1 : Tendsto (fun n : ℕ => q.1.2 / ((n : ℝ) + 1) - 1) atTop (𝓝 (-1)) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul q.1.2
      simpa [div_eq_mul_inv] using h2.sub_const 1
    have h3 := (TransportData.contDiff_negSq.continuous.tendsto (-1)).comp h1
    have h4 : TransportData.negSq (-1) = 1 := by simp [TransportData.negSq]
    rw [h4] at h3
    exact h3
  · simp [heightTest, u, TransportData.negSq]
  · filter_upwards [hz] with q hq
    rw [slabStream_heightTest (hu n) contDiff_const, (hd n _).deriv, mul_one, abs_mul, abs_mul,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1)), abs_two]
    have h1 := hmin n hq
    have h2 := abs_cosine_le q.2
    have h3 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    calc 2 * |min (q.1.2 / (n + 1) - 1) 0| * (1 / ((n : ℝ) + 1)) * |mu q.2|
        ≤ 2 * 1 * (1 / ((n : ℝ) + 1)) * 1 := by gcongr
      _ = 2 * (1 / ((n : ℝ) + 1)) := by ring
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

end HalfSpace

/-! ### The sandwich in a finite slab -/

section FiniteSlab

variable (D : Slab) {M : Medium SlabPos} {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}

theorem slab_net (a b : ℝ) (I0 IL : (ℝ × ℝ) × S2 → ℝ) :
    D.data.net a b I0 IL =
      a * (a - fluxDown D.Lx D.Ly I0) / 4 + b * (b - fluxUp D.Lx D.Ly IL) / 4 := by
  change 1 * (a * (a - fluxDown D.Lx D.Ly I0) / 4) + 1 * (b * (b - fluxUp D.Lx D.Ly IL) / 4) = _
  ring

theorem slab_primal (hI : D.data.Solution M 1 0 I DI I0 IL) {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hA : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), ∫ y, M.χa (y, z) ∂cellProb D.Lx D.Ly ≤ a)
    (hHr : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), H ≤ layerHarmonic D.Lx D.Ly M.χtr z) (c : ℝ) :
    (1 - fluxDown D.Lx D.Ly I0) / 4 ≤ (1 - c) ^ 2 / 2 + c ^ 2 * √(a / (3 * H))
      + decay c (√(3 * a * H)) D.L ^ 2 / 2 := by
  have hV := D.valid
  have hν : IsProbabilityMeasure (cellProb D.Lx D.Ly) := hV.prob_ν
  obtain ⟨Q, hQ, hle⟩ := primal_decay (Lx := D.Lx) (Ly := D.Ly) M
    Ioo_subset_Ioi_self ha hH hA hHr c
  have hW := slab_W D (contDiff_decay c (√(3 * a * H))) (contDiff_legendreP_eval 0)
  have hb := hI.primal_bound hV hW
    (.of_eq (parity_heightP0 fun x : SlabPos => decay c (√(3 * a * H)) x.2))
    (.of_eq (parity_heightP0 fun _ : ℝ × ℝ => decay c (√(3 * a * H)) 0))
    (.of_eq (parity_heightP0 fun _ : ℝ × ℝ => decay c (√(3 * a * H)) D.L))
    (Q := Q) fun f hf _ => hQ f hf
  have w0 : D.data.w0 = 1 := rfl
  have wL : D.data.wL = 1 := rfl
  have h0 : D.data.half
      (fun q => (1 - decay c (√(3 * a * H)) 0 * (legendreP 0).eval (mu q.2)) ^ 2) =
        (1 - c) ^ 2 / 2 := by
    rw [← hV.half_const]
    congr 1
    funext q
    simp [decay, legendreP_zero]
  have h1 : D.data.half
      (fun q => (0 - decay c (√(3 * a * H)) D.L * (legendreP 0).eval (mu q.2)) ^ 2) =
        decay c (√(3 * a * H)) D.L ^ 2 / 2 := by
    rw [← hV.half_const]
    congr 1
    funext q
    simp [legendreP_zero]
  rw [slab_net, w0, wL, h0, h1] at hb
  have hE : D.data.energy M
      (fun q => decay c (√(3 * a * H)) q.1.2 * (legendreP 0).eval (mu q.2)) + Q ≤
        c ^ 2 * √(a / (3 * H)) := hle
  linarith

theorem slab_dual (hI : D.data.Solution M 1 0 I DI I0 IL) {t Ha H2 : ℝ}
    (ht : 0 ≤ t) (hHa : 0 < Ha) (hH2 : 0 < H2)
    (hT : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), ∫ y, M.χtr (y, z) ∂cellProb D.Lx D.Ly ≤ t)
    (h0 : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), Ha ≤ layerHarmonic D.Lx D.Ly M.χa z)
    (h2 : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L),
      H2 ≤ layerHarmonic D.Lx D.Ly (fun x => M.χ x * (1 - M.ω₀ x * M.g 2 x)) z)
    (c : ℝ) {k : ℝ} (hk : 0 < k) :
    2 / 3 * c - c ^ 2 * (1 / 4 + t / (6 * k) + k / 2 * (1 / (9 * Ha) + 4 / (45 * H2)))
      - decay c k D.L ^ 2 / 4 ≤ (1 - fluxDown D.Lx D.Ly I0) / 4 := by
  have hV := D.valid
  have hν : IsProbabilityMeasure (cellProb D.Lx D.Ly) := hV.prob_ν
  obtain ⟨Q, hQ, hle⟩ := dual_decay (Lx := D.Lx) (Ly := D.Ly) M
    Ioo_subset_Ioi_self ht hHa hH2 hT h0 h2 c hk
  have hW := slab_W D (contDiff_decay c k) (contDiff_legendreP_eval 1)
  have hb := hI.dual_bound hV hW
    (.of_eq (parity_heightP1 fun x : SlabPos => decay c k x.2))
    (.of_eq (parity_heightP1 fun _ : ℝ × ℝ => decay c k 0))
    (.of_eq (parity_heightP1 fun _ : ℝ × ℝ => decay c k D.L)) (Q := Q) fun f hf _ => hQ f hf
  have w0 : D.data.w0 = 1 := rfl
  have wL : D.data.wL = 1 := rfl
  have hd0 : decay c k 0 = c := by simp [decay]
  have s1 : ∀ d : ℝ, D.data.half (fun q => d * (legendreP 1).eval (mu q.2)) = d / 3 := fun d => by
    rw [slab_half_cosine D (h := fun t => d * (legendreP 1).eval t) (by fun_prop)]
    have : ∀ t : ℝ, t * (d * (legendreP 1).eval t) = d * t ^ 2 := fun t => by
      rw [legendreP_one, Polynomial.eval_X]
      ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have s2 : ∀ d : ℝ, D.data.half (fun q => (d * (legendreP 1).eval (mu q.2)) ^ 2) = d ^ 2 / 4 :=
    fun d => by
      rw [slab_half_cosine D (h := fun t => (d * (legendreP 1).eval t) ^ 2) (by fun_prop)]
      have : ∀ t : ℝ, t * (d * (legendreP 1).eval t) ^ 2 = d ^ 2 * t ^ 3 := fun t => by
        rw [legendreP_one, Polynomial.eval_X]
        ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
  rw [slab_net, w0, wL, s1, s2, s2, hd0] at hb
  have hE : D.data.energy M
      (fun q => decay c k q.1.2 * (legendreP 1).eval (mu q.2)) + Q ≤
        c ^ 2 * (t / (6 * k) + k / 2 * (1 / (9 * Ha) + 4 / (45 * H2))) := hle
  linarith

/-- The hyperbolic trial function in the symmetric problem. -/
theorem slab_symmetric_primal (hI : D.data.Solution M 1 1 I DI I0 IL) {a H : ℝ} (ha : 0 ≤ a)
    (hH : 0 < H)
    (hA : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), ∫ y, M.χa (y, z) ∂cellProb D.Lx D.Ly ≤ a)
    (hHr : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), H ≤ layerHarmonic D.Lx D.Ly M.χtr z) (c : ℝ) :
    D.data.net 1 1 I0 IL ≤
      c ^ 2 * (2 / √3 * √(a / H) * Real.tanh (√(3 * a * H) * D.L / 2)) + (1 - c) ^ 2 := by
  have hV := D.valid
  have hν : IsProbabilityMeasure (cellProb D.Lx D.Ly) := hV.prob_ν
  set κ := √(3 * a * H) with hκ
  set C := Real.cosh (κ * D.L / 2) with hC
  have hC0 : 0 < C := Real.cosh_pos _
  let u : ℝ → ℝ := fun z => c * Real.cosh (κ * (z - D.L / 2)) / C
  let u' : ℝ → ℝ := fun z => c * κ * Real.sinh (κ * (z - D.L / 2)) / C
  have hd : ∀ z, HasDerivAt u (u' z) z := by
    intro z
    have h2 : HasDerivAt (fun z : ℝ => κ * (z - D.L / 2)) κ z := by
      simpa using ((hasDerivAt_id z).sub_const (D.L / 2)).const_mul κ
    convert (h2.cosh.const_mul c).div_const C using 1
    simp only [u']
    ring
  have hu : ContDiff ℝ 1 u := by fun_prop
  have hu'c : Continuous u' := by fun_prop
  have hderiv : deriv u = u' := funext fun z => (hd z).deriv
  have hu0 : u 0 = c := by
    have h1 : κ * (0 - D.L / 2) = -(κ * D.L / 2) := by ring
    simp only [u, h1, Real.cosh_neg]
    rw [← hC, mul_div_cancel_right₀ _ hC0.ne']
  have huL : u D.L = c := by
    have h1 : κ * (D.L - D.L / 2) = κ * D.L / 2 := by ring
    simp only [u, h1]
    rw [← hC, mul_div_cancel_right₀ _ hC0.ne']
  have i1 : IntegrableOn (fun z => u z ^ 2) (Ioo 0 D.L) :=
    ((hu.continuous.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun z => u' z ^ 2) (Ioo 0 D.L) :=
    ((hu'c.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have m2 : MemLp u' 2 (volume.restrict (Ioo 0 D.L)) :=
    (memLp_two_iff_integrable_sq hu'c.aestronglyMeasurable).2 i2
  have hE := energy_order_le (Lx := D.Lx) (Ly := D.Ly) M 0 i1 (A := a) (by
    rw [orderCoeff_zero]
    exact hA)
  have hQ : D.data.DualEnergyOdd M
      (fun q => deriv u q.1.2 * mu q.2 * (legendreP 0).eval (mu q.2))
        (1 / 3 / H * ∫ z in Ioo 0 D.L, u' z ^ 2) := by
    intro f hf _
    have h := dual_energy_two_orders (Lx := D.Lx) (Ly := D.Ly) M (j := 1) (l := 1) (α := 1)
      (β := 0) (Or.inl (by simp)) m2 hH hH hHr hHr hf
    have h2 : ∀ q : SlabPos × S2, deriv u q.1.2 * mu q.2 * (legendreP 0).eval (mu q.2) =
        u' q.1.2 * (1 * (legendreP 1).eval (mu q.2) + 0 * (legendreP 1).eval (mu q.2)) :=
      fun q => by
        rw [hderiv, legendreP_zero, legendreP_one]
        simp
    simp only [h2]
    refine h.trans (le_of_eq ?_)
    norm_num
    rfl
  have hW := slab_W D hu (contDiff_legendreP_eval 0)
  have hb := hI.primal_bound hV hW (.of_eq (parity_heightP0 fun x : SlabPos => u x.2))
    (.of_eq (parity_heightP0 fun _ : ℝ × ℝ => u 0))
    (.of_eq (parity_heightP0 fun _ : ℝ × ℝ => u D.L)) hQ
  have w0 : D.data.w0 = 1 := rfl
  have wL : D.data.wL = 1 := rfl
  have h0 : D.data.half (fun q => (1 - c * (legendreP 0).eval (mu q.2)) ^ 2) =
        (1 - c) ^ 2 / 2 := by
    rw [← hV.half_const]
    congr 1
    funext q
    simp [legendreP_zero]
  rw [w0, wL, hu0, huL, h0] at hb
  have hcalc := AbsorptionCalculus.integral_cosh_trial (L := D.L) ha hH c
  have h3 : a * (∫ z in Ioo 0 D.L, u z ^ 2) / (2 * ((0 : ℕ) : ℝ) + 1)
      + 1 / 3 / H * ∫ z in Ioo 0 D.L, u' z ^ 2 =
        c ^ 2 * (2 / √3 * √(a / H) * Real.tanh (κ * D.L / 2)) := by
    rw [← hcalc, intervalIntegral.integral_of_le D.L_pos.le, integral_Ioc_eq_integral_Ioo]
    have h4 : ∫ z in Ioo 0 D.L, (a * u z ^ 2 + u' z ^ 2 / (3 * H)) =
        a * (∫ z in Ioo 0 D.L, u z ^ 2) + (∫ z in Ioo 0 D.L, u' z ^ 2) / (3 * H) := by
      rw [integral_add (i1.const_mul a) (i2.div_const _), integral_const_mul, integral_div]
    change _ = ∫ z in Ioo 0 D.L, (a * u z ^ 2 + u' z ^ 2 / (3 * H))
    rw [h4]
    push_cast
    field_simp
    ring
  have hE' : D.data.energy M (fun q => u q.1.2 * (legendreP 0).eval (mu q.2)) ≤
      a * (∫ z in Ioo 0 D.L, u z ^ 2) / (2 * ((0 : ℕ) : ℝ) + 1) := hE
  linarith

/-- With unit incoming intensity on the first face and none on the last one, the collision energy
of the solution is at most `1/8`. -/
theorem slab_energy_le (hI : D.data.Solution M 1 0 I DI I0 IL) : D.data.energy M I ≤ 1 / 8 := by
  have hV := D.valid
  have h1 := hV.green hI.mem_W hI.mem_W
  have i0 : Integrable (fun q => I0 q * I0 q) D.data.face :=
    hI.mem_W.memLp_trace0.integrable_mul hI.mem_W.memLp_trace0
  have iL : Integrable (fun q => IL q * IL q) D.data.face :=
    hI.mem_W.memLp_traceL.integrable_mul hI.mem_W.memLp_traceL
  have c0 := hV.integral_c i0
  have cL := hV.integral_c iL
  have z0 : ∫ q, max (D.data.c q) 0 * (I0 q * I0 q) ∂D.data.F = 1 / 4 := by
    rw [← hV.integral_max_c]
    refine integral_congr_ae ?_
    filter_upwards [hI.incoming0] with q hq
    rcases le_or_gt (D.data.c q) 0 with h | h
    · simp [h]
    · simp [hq h]
  have zL : ∫ q, max (-D.data.c q) 0 * (IL q * IL q) ∂D.data.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hI.incomingL] with q hq
    rcases le_or_gt 0 (D.data.c q) with h | h
    · simp [h]
    · simp [hq h]
  have p0 : 0 ≤ ∫ q, max (-D.data.c q) 0 * (I0 q * I0 q) ∂D.data.F :=
    integral_nonneg fun q => mul_nonneg (le_max_right _ _) (mul_self_nonneg _)
  have pL : 0 ≤ ∫ q, max (D.data.c q) 0 * (IL q * IL q) ∂D.data.F :=
    integral_nonneg fun q => mul_nonneg (le_max_right _ _) (mul_self_nonneg _)
  have w0 : D.data.w0 = 1 := rfl
  have wL : D.data.wL = 1 := rfl
  have h2 : ∫ q, (I q * DI q + DI q * I q) ∂D.data.P = -2 * D.data.energy M I := by
    unfold TransportData.energy
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hI.deriv_eq] with q hq
    rw [hq, Pi.neg_apply]
    ring
  simp only [mul_assoc] at h1
  rw [h2, w0, wL, c0, cL, z0, zL] at h1
  linarith

/-- The transmittance of a slab of thickness `L` is `O(L^{-1/2})`. -/
theorem slab_transmission_le (hI : D.data.Solution M 1 0 I DI I0 IL) {H : ℝ} (hH : 0 < H)
    (hHr : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), H ≤ layerHarmonic D.Lx D.Ly M.χtr z) :
    fluxUp D.Lx D.Ly IL ≤ 2 * (1 / 8 + 1 / (3 * H)) / √D.L := by
  have hV := D.valid
  have hν : IsProbabilityMeasure (cellProb D.Lx D.Ly) := hV.prob_ν
  have hm : IsFiniteMeasure D.data.m := D.isFiniteMeasure_posMeasure
  have hpos := hI.nonneg hV hm one_pos one_pos zero_le_one le_rfl D.escape
  have hL := D.L_pos
  have hLp := hI.mem_W.memLp
  -- Green's identity with the height
  have hW := slab_W D (h := fun z => z) (p := fun t => (legendreP 0).eval t) contDiff_id
    (contDiff_legendreP_eval 0)
  have h1 := hV.green hI.mem_W hW
  have w0 : D.data.w0 = 1 := rfl
  have wL : D.data.wL = 1 := rfl
  have hP0 : ∀ t : ℝ, (legendreP 0).eval t = 1 := fun t => by simp [legendreP_zero]
  have hzL := hW.memLp
  have e1 : ∫ q, D.data.c q * IL q * (D.L * (legendreP 0).eval (mu q.2)) ∂D.data.F =
      D.L * (fluxUp D.Lx D.Ly IL / 4) := by
    have h2 := hV.integral_c (hV.integrable_trace hI.mem_W.memLp_traceL)
    have zL : ∫ q, max (-D.data.c q) 0 * IL q ∂D.data.F = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hI.incomingL] with q hq
      rcases le_or_gt 0 (D.data.c q) with h | h
      · simp [h]
      · simp [hq h]
    have h3 : fluxUp D.Lx D.Ly IL = 4 * ∫ q, max (D.data.c q) 0 * IL q ∂D.data.F := rfl
    rw [zL, sub_zero] at h2
    rw [h3, ← h2, mul_div_cancel_left₀ _ (by norm_num), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hP0]
    ring
  have e0 : ∫ q, D.data.c q * I0 q * (0 * (legendreP 0).eval (mu q.2)) ∂D.data.F = 0 := by simp
  have e2 : ∫ q, DI q * (q.1.2 * (legendreP 0).eval (mu q.2)) ∂D.data.P ≤ 0 := by
    have h2 := M.integral_collision_mul_comm (m := D.posMeasure) hzL hLp
    have h3 : ∫ q, DI q * (q.1.2 * (legendreP 0).eval (mu q.2)) ∂D.data.P =
        -∫ q, q.1.2 * (legendreP 0).eval (mu q.2) * M.collision I q ∂D.data.P := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hI.deriv_eq] with q hq
      rw [hq, Pi.neg_apply]
      ring
    have h4 : 0 ≤ ∫ q, q.1.2 * (legendreP 0).eval (mu q.2) * M.collision I q ∂D.data.P := by
      refine le_of_le_of_eq ?_ h2.symm
      refine integral_nonneg_of_ae ?_
      have hz : ∀ᵐ q ∂D.data.P, 0 < q.1.2 := by
        have : ∀ᵐ x ∂D.posMeasure, x.2 ∈ Ioo 0 D.L :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
        exact Medium.ae_fst (this.mono fun x hx => hx.1)
      filter_upwards [hpos, hz] with q q1 q2
      rw [collision_order M (fun x => x.2) 0 q, hP0, mul_one]
      exact mul_nonneg (mul_nonneg (orderCoeff_mem M 0 q.1).1 q2.le) q1
    rw [h3]
    linarith
  -- the net flux through the layers
  set σ := 1 / √D.L with hσ
  have hsL : 0 < √D.L := Real.sqrt_pos.2 hL
  have hσ0 : 0 < σ := by positivity
  have hσ2 : σ ^ 2 * D.L = 1 := by
    rw [hσ, div_pow, Real.sq_sqrt hL.le]
    field_simp
  have hc : MemLp (fun _ : ℝ => -σ) 2 (volume.restrict (Ioo 0 D.L)) := memLp_const _
  have h5 := dual_energy_two_orders (Lx := D.Lx) (Ly := D.Ly) M (j := 1) (l := 1) (α := 1)
      (β := 0) (Or.inl (by simp)) hc hH hH hHr hHr hLp
  have h6 : ∫ _ in Ioo 0 D.L, (-σ) ^ 2 = 1 := by
    rw [setIntegral_const, neg_sq, smul_eq_mul, Real.volume_real_Ioo_of_le hL.le, sub_zero,
      mul_comm, hσ2]
  have h7 : ∫ q, I q * (-σ * (1 * (legendreP 1).eval (mu q.2)
      + 0 * (legendreP 1).eval (mu q.2))) ∂D.data.P = -σ * ∫ q, I q * mu q.2 ∂D.data.P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [legendreP_one, Polynomial.eval_X]
    ring
  have h8 : -2 * (-σ * ∫ q, I q * mu q.2 ∂D.data.P) ≤ D.data.energy M I + 1 / (3 * H) := by
    rw [← h7]
    refine h5.trans (le_of_eq ?_)
    rw [h6]
    change D.data.energy M I + _ = _
    congr 1
    norm_num
    ring
  have h9 := slab_energy_le D hI
  -- conclusion
  have j1 : Integrable (fun q : SlabPos × S2 => I q *
      (deriv (fun z : ℝ => z) q.1.2 * mu q.2 * (legendreP 0).eval (mu q.2))) D.data.P :=
    hLp.integrable_mul hW.memLp_deriv
  have j2 : Integrable (fun q : SlabPos × S2 => DI q *
      (q.1.2 * (legendreP 0).eval (mu q.2))) D.data.P :=
    hI.mem_W.memLp_deriv.integrable_mul hW.memLp
  rw [integral_add j1 j2, w0, wL, e1, e0] at h1
  have h10 : ∫ q, I q * (deriv (fun z : ℝ => z) q.1.2 * mu q.2 * (legendreP 0).eval (mu q.2))
      ∂D.data.P = ∫ q, I q * mu q.2 ∂D.data.P := by
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp [hP0]
  rw [h10] at h1
  set X := ∫ q, I q * mu q.2 ∂D.data.P
  have h11 : D.L * (fluxUp D.Lx D.Ly IL / 4) ≤ X := by linarith
  have h12 : 2 * σ * X ≤ 1 / 8 + 1 / (3 * H) := by linarith
  have h13 : 2 * σ * (D.L * (fluxUp D.Lx D.Ly IL / 4)) ≤ 1 / 8 + 1 / (3 * H) :=
    (mul_le_mul_of_nonneg_left h11 (by positivity)).trans h12
  rw [le_div_iff₀ hsL]
  have h14 : σ * D.L = √D.L := by
    rw [hσ, one_div, inv_mul_eq_iff_eq_mul₀ hsL.ne', Real.mul_self_sqrt hL.le]
  have h15 : 2 * σ * (D.L * (fluxUp D.Lx D.Ly IL / 4)) =
      fluxUp D.Lx D.Ly IL * √D.L / 2 := by
    rw [← h14]
    ring
  linarith

end FiniteSlab

end RadiativeBounds.LayerTrial
