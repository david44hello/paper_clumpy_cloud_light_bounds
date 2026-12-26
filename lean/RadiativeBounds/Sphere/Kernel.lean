-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Sphere.Facts

/-!
# Convolution with a normalized kernel on the sphere

For a non-negative kernel `k` on `[-1, 1]` with `½ ∫ k = 1`, the operator
`(S φ)(n) = ∫ k(n·Ω) φ(Ω) dΩ/(4π)` is a self-adjoint contraction of `L²` of the sphere.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- The convolution `(S φ)(n) = ∫ k(n·Ω) φ(Ω) dΩ/(4π)`. -/
def sphereConv (k : ℝ → ℝ) (φ : S2 → ℝ) (n : S2) : ℝ :=
  ∫ Ω : S2, k ⟪(n : E3), (Ω : E3)⟫ * φ Ω ∂sphereProb

/-- A measurable, non-negative and normalized kernel on `[-1, 1]`. -/
structure IsPhase (k : ℝ → ℝ) : Prop where
  measurable : Measurable k
  nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ k t
  normalized : (1 / 2) * ∫ t in (-1 : ℝ)..1, k t = 1

theorem measurable_inner_sphere (n : S2) :
    Measurable (fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫) :=
  (continuous_const.inner continuous_subtypeVal).measurable

theorem measurable_inner_sphere_prod :
    Measurable (fun z : S2 × S2 => ⟪(z.1 : E3), (z.2 : E3)⟫) :=
  ((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd)).measurable

/-- The square of the `L²` seminorm as an integral. -/
theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num) hf
  simpa using h

theorem eLpNorm_two_le_of_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (h : ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ ≤ ∫⁻ b, ‖g b‖ₑ ^ 2 ∂ν) : eLpNorm f 2 μ ≤ eLpNorm g 2 ν := by
  rw [← eLpNorm_two_sq hf, ← eLpNorm_two_sq hg] at h
  exact (ENNReal.pow_le_pow_left_iff (two_ne_zero)).1 h

theorem memLp_two_iff_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} :
    MemLp f 2 μ ↔ eLpNorm f 2 μ < ∞ :=
  memLp_iff_eLpNorm_of_ne_zero two_ne_zero

theorem integral_sq_eq_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    ∫ a, f a ^ 2 ∂μ = (∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => sq_nonneg _) (hf.pow 2)]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Cauchy-Schwarz for a weight of total mass one. -/
theorem lintegral_weight_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) (h1 : ∫⁻ x, a x ∂μ = 1) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ ∫⁻ x, a x * b x ^ 2 ∂μ := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (by constructor <;> norm_num) (f := fun x => a x ^ (1 / 2 : ℝ))
    (g := fun x => a x ^ (1 / 2 : ℝ) * b x) (ha.pow_const _) ((ha.pow_const _).mul hb)
  have hs : ∀ y : ℝ≥0∞, y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := fun y => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e1 : ∀ x, ((fun x => a x ^ (1 / 2 : ℝ)) * fun x => a x ^ (1 / 2 : ℝ) * b x) x
      = a x * b x := fun x => by
    simp only [Pi.mul_apply]; rw [← mul_assoc, hs]
  have e2 : ∀ x, (a x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (a x ^ (1 / 2 : ℝ) * b x) ^ (2 : ℝ) = a x * b x ^ 2 := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [e1, e2, e3, h1, ENNReal.one_rpow, one_mul] at hH
  calc (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ ((∫⁻ x, a x * b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [sq, hs]

/-- Products of `L²` limits converge in the mean. -/
theorem tendsto_integral_mul_of_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : ℕ → α → ℝ} {f g : α → ℝ} (hF : ∀ j, MemLp (F j) 2 μ) (hf : MemLp f 2 μ)
    (hG : ∀ j, MemLp (G j) 2 μ) (hg : MemLp g 2 μ)
    (h1 : Tendsto (fun j => eLpNorm (F j - f) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun j => eLpNorm (G j - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ a, F j a * G j a ∂μ) atTop (𝓝 (∫ a, f a * g a ∂μ)) := by
  have key : ∀ {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ),
      ⟪hv.toLp v, hu.toLp u⟫ = ∫ a, u a * v a ∂μ := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with a h1 h2
    rw [h1, h2]
    simp
  have t1 : Tendsto (fun j => (hF j).toLp (F j)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).2 h1
  have t2 : Tendsto (fun j => (hG j).toLp (G j)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG g hg).2 h2
  have t3 := t2.inner (𝕜 := ℝ) t1
  simpa only [key] using t3

namespace IsPhase

variable {k : ℝ → ℝ} (hk : IsPhase k)
include hk

theorem intervalIntegrable : IntervalIntegrable k volume (-1) 1 := by
  by_contra h
  have h1 := hk.normalized
  rw [intervalIntegral.integral_undef h] at h1
  norm_num at h1

theorem nonneg_inner (n Ω : S2) : 0 ≤ k ⟪(n : E3), (Ω : E3)⟫ :=
  hk.nonneg _ (inner_sphere_mem_Icc n Ω)

theorem measurable_left (n : S2) : Measurable (fun Ω : S2 => k ⟪(n : E3), (Ω : E3)⟫) :=
  hk.measurable.comp (measurable_inner_sphere n)

theorem measurable_prod : Measurable (fun z : S2 × S2 => k ⟪(z.1 : E3), (z.2 : E3)⟫) :=
  hk.measurable.comp measurable_inner_sphere_prod

theorem integral_inner (n : S2) : ∫ Ω : S2, k ⟪(n : E3), (Ω : E3)⟫ ∂sphereProb = 1 := by
  rw [integral_inner_sphereProb n hk.measurable.aestronglyMeasurable]
  exact hk.normalized

theorem integrable_inner (n : S2) :
    Integrable (fun Ω : S2 => k ⟪(n : E3), (Ω : E3)⟫) sphereProb := by
  by_contra h
  have h1 := hk.integral_inner n
  rw [integral_undef h] at h1
  norm_num at h1

theorem lintegral_left (n : S2) : ∫⁻ Ω : S2, ‖k ⟪(n : E3), (Ω : E3)⟫‖ₑ ∂sphereProb = 1 := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hk.integrable_inner n)]
  simp only [Real.norm_of_nonneg (hk.nonneg_inner n _), hk.integral_inner n, ENNReal.ofReal_one]

theorem lintegral_right (Ω : S2) : ∫⁻ n : S2, ‖k ⟪(n : E3), (Ω : E3)⟫‖ₑ ∂sphereProb = 1 := by
  rw [← hk.lintegral_left Ω]
  exact lintegral_congr fun n => by rw [real_inner_comm]

/-- `k(n·Ω) u(Ω)` is integrable in both directions. -/
theorem integrable_prod_snd {u : S2 → ℝ} (hu : Integrable u sphereProb) :
    Integrable (fun z : S2 × S2 => k ⟪(z.1 : E3), (z.2 : E3)⟫ * u z.2)
      (sphereProb.prod sphereProb) := by
  have hm : AEStronglyMeasurable (fun z : S2 × S2 => k ⟪(z.1 : E3), (z.2 : E3)⟫ * u z.2)
      (sphereProb.prod sphereProb) :=
    hk.measurable_prod.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
  simp only [eNorm_mul]
  have : ∀ Ω : S2, ∫⁻ n : S2, ‖k ⟪(n : E3), (Ω : E3)⟫‖ₑ * ‖u Ω‖ₑ ∂sphereProb = ‖u Ω‖ₑ := by
    intro Ω
    rw [lintegral_mul_const' _ _ eNorm_ne_top, hk.lintegral_right, one_mul]
  simp only [this]
  exact hu.hasFiniteIntegral

theorem integrable_prod_fst {u : S2 → ℝ} (hu : Integrable u sphereProb) :
    Integrable (fun z : S2 × S2 => k ⟪(z.1 : E3), (z.2 : E3)⟫ * u z.1)
      (sphereProb.prod sphereProb) := by
  have h := (hk.integrable_prod_snd hu).swap
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [Function.comp, Prod.swap]
  rw [real_inner_comm]

theorem ae_integrable {u : S2 → ℝ} (hu : Integrable u sphereProb) :
    ∀ᵐ n : S2 ∂sphereProb,
      Integrable (fun Ω : S2 => k ⟪(n : E3), (Ω : E3)⟫ * u Ω) sphereProb :=
  (hk.integrable_prod_snd hu).prod_right_ae

theorem aestronglyMeasurable_conv {φ : S2 → ℝ} (hφ : AEStronglyMeasurable φ sphereProb) :
    AEStronglyMeasurable (sphereConv k φ) sphereProb := by
  have hm : AEStronglyMeasurable (fun z : S2 × S2 => k ⟪(z.1 : E3), (z.2 : E3)⟫ * φ z.2)
      (sphereProb.prod sphereProb) :=
    hk.measurable_prod.aestronglyMeasurable.mul hφ.comp_snd
  exact hm.integral_prod_right'

/-- The contraction property, for integrals with values in `[0, ∞]`. -/
theorem lintegral_conv_sq_le {φ : S2 → ℝ} (hφ : AEStronglyMeasurable φ sphereProb) :
    ∫⁻ n, ‖sphereConv k φ n‖ₑ ^ 2 ∂sphereProb ≤ ∫⁻ n, ‖φ n‖ₑ ^ 2 ∂sphereProb := by
  have h1 : ∀ n : S2, ‖sphereConv k φ n‖ₑ ^ 2 ≤
      ∫⁻ Ω : S2, ‖k ⟪(n : E3), (Ω : E3)⟫‖ₑ * ‖φ Ω‖ₑ ^ 2 ∂sphereProb := by
    intro n
    refine le_trans ?_ (lintegral_weight_sq_le (hk.measurable_left n).eNorm.aemeasurable
      hφ.eNorm (hk.lintegral_left n))
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    simp only [eNorm_mul]
  refine (lintegral_mono h1).trans_eq ?_
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun Ω => ?_
    rw [lintegral_mul_const' _ _ (by finiteness), hk.lintegral_right, one_mul]
  · exact hk.measurable_prod.eNorm.aemeasurable.mul (hφ.comp_snd.eNorm.pow_const 2)

theorem eLpNorm_conv_le {φ : S2 → ℝ} (hφ : AEStronglyMeasurable φ sphereProb) :
    eLpNorm (sphereConv k φ) 2 sphereProb ≤ eLpNorm φ 2 sphereProb :=
  eLpNorm_two_le_of_lintegral_le (hk.aestronglyMeasurable_conv hφ) hφ (hk.lintegral_conv_sq_le hφ)

theorem memLp_conv {φ : S2 → ℝ} (hφ : MemLp φ 2 sphereProb) :
    MemLp (sphereConv k φ) 2 sphereProb :=
  memLp_two_iff_lt_top.2 ((hk.eLpNorm_conv_le hφ.aestronglyMeasurable).trans_lt
    (memLp_two_iff_lt_top.1 hφ))

theorem integral_conv_sq_le {φ : S2 → ℝ} (hφ : MemLp φ 2 sphereProb) :
    ∫ n, sphereConv k φ n ^ 2 ∂sphereProb ≤ ∫ n, φ n ^ 2 ∂sphereProb := by
  rw [integral_sq_eq_toReal (hk.memLp_conv hφ).aestronglyMeasurable,
    integral_sq_eq_toReal hφ.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ (hk.lintegral_conv_sq_le hφ.aestronglyMeasurable)
  rw [← eLpNorm_two_sq hφ.aestronglyMeasurable]
  exact ENNReal.pow_ne_top (memLp_two_iff_lt_top.1 hφ).ne

theorem conv_sub_ae {φ ψ : S2 → ℝ} (hφ : MemLp φ 2 sphereProb) (hψ : MemLp ψ 2 sphereProb) :
    sphereConv k (φ - ψ) =ᵐ[sphereProb] sphereConv k φ - sphereConv k ψ := by
  filter_upwards [hk.ae_integrable (hφ.integrable one_le_two),
    hk.ae_integrable (hψ.integrable one_le_two)] with n h1 h2
  simp only [sphereConv, Pi.sub_apply, mul_sub]
  exact integral_sub h1 h2

theorem conv_add_ae {φ ψ : S2 → ℝ} (hφ : MemLp φ 2 sphereProb) (hψ : MemLp ψ 2 sphereProb) :
    ∀ᵐ n ∂sphereProb, sphereConv k (fun Ω => φ Ω + ψ Ω) n
      = sphereConv k φ n + sphereConv k ψ n := by
  filter_upwards [hk.ae_integrable (hφ.integrable one_le_two),
    hk.ae_integrable (hψ.integrable one_le_two)] with n h1 h2
  simp only [sphereConv, mul_add]
  exact integral_add h1 h2

/-- The convolution is self-adjoint. -/
theorem integral_mul_conv_comm {φ ψ : S2 → ℝ} (hφ : MemLp φ 2 sphereProb)
    (hψ : MemLp ψ 2 sphereProb) :
    ∫ n, φ n * sphereConv k ψ n ∂sphereProb = ∫ n, sphereConv k φ n * ψ n ∂sphereProb := by
  have hint : Integrable (Function.uncurry fun n Ω : S2 =>
      φ n * (k ⟪(n : E3), (Ω : E3)⟫ * ψ Ω)) (sphereProb.prod sphereProb) := by
    refine ((hk.integrable_prod_fst hφ.integrable_sq).add
      (hk.integrable_prod_snd hψ.integrable_sq)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact hφ.aestronglyMeasurable.comp_fst.mul
        (hk.measurable_prod.aestronglyMeasurable.mul hψ.aestronglyMeasurable.comp_snd)
    · have h0 := hk.nonneg_inner z.1 z.2
      simp only [Function.uncurry, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      have h1 : |φ z.1| * |ψ z.2| ≤ φ z.1 ^ 2 + ψ z.2 ^ 2 := by
        rw [← sq_abs (φ z.1), ← sq_abs (ψ z.2)]
        nlinarith [sq_nonneg (|φ z.1| - |ψ z.2|), sq_nonneg (|φ z.1|), sq_nonneg (|ψ z.2|)]
      nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  calc ∫ n, φ n * sphereConv k ψ n ∂sphereProb
      = ∫ n, ∫ Ω, φ n * (k ⟪(n : E3), (Ω : E3)⟫ * ψ Ω) ∂sphereProb ∂sphereProb := by
        simp only [sphereConv, integral_const_mul]
    _ = ∫ Ω, ∫ n, φ n * (k ⟪(n : E3), (Ω : E3)⟫ * ψ Ω) ∂sphereProb ∂sphereProb :=
        integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun Ω => ?_)
        simp only [sphereConv]
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun n => ?_)
        simp only
        rw [real_inner_comm (Ω : E3) (n : E3)]
        ring

/-- `⟨φ, S φ⟩ ≤ ‖φ‖²`. -/
theorem integral_mul_conv_le {φ : S2 → ℝ} (hφ : MemLp φ 2 sphereProb) :
    ∫ n, φ n * sphereConv k φ n ∂sphereProb ≤ ∫ n, φ n ^ 2 ∂sphereProb := by
  have hS := hk.memLp_conv hφ
  have h1 : ∫ n, φ n * sphereConv k φ n ∂sphereProb ≤
      ∫ n, (1 / 2 * φ n ^ 2 + 1 / 2 * sphereConv k φ n ^ 2) ∂sphereProb := by
    refine integral_mono (hφ.integrable_mul hS)
      ((hφ.integrable_sq.const_mul _).add (hS.integrable_sq.const_mul _)) fun n => ?_
    simp only
    nlinarith [sq_nonneg (φ n - sphereConv k φ n)]
  rw [integral_add (hφ.integrable_sq.const_mul _) (hS.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul] at h1
  linarith [hk.integral_conv_sq_le hφ]

end IsPhase

end RadiativeBounds
