-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions

/-!
# Limits of integrals of products and of compositions, and the antipodal map

Products of `L²`-convergent sequences converge in the mean. Compositions with a `C¹` function
with Lipschitz derivative converge as well. The normalized measure on directions is finite and
invariant under `Ω ↦ -Ω`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal Pointwise

namespace RadiativeBounds

section Limits

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A square integrable function times a bounded one is square integrable. -/
theorem memLp_two_mul_bdd {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, |g x| ≤ K) : MemLp (fun x => f x * g x) 2 μ := by
  refine hf.of_le_mul (c := K) (hf.aestronglyMeasurable.mul hg) ?_
  filter_upwards [hK] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- A bounded integrable function is square integrable. -/
theorem memLp_two_of_bdd_integrable {f : α → ℝ} (hf : Integrable f μ) {K : ℝ}
    (hK : ∀ᵐ x ∂μ, |f x| ≤ K) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine (hf.norm.const_mul K).mono' (hf.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hK] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_two]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The product of two square integrable functions is integrable, in pointwise form. -/
theorem _root_.MeasureTheory.MemLp.integrable_mul_two {f g : α → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

theorem integral_mul_eq_inner {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = ⟪hf.toLp f, hg.toLp g⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- Integrals of products are continuous in `L²`. -/
theorem tendsto_integral_mul {f g : α → ℝ} {fn gn : ℕ → α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfn : ∀ n, MemLp (fn n) 2 μ)
    (hgn : ∀ n, MemLp (gn n) 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (gn n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, fn n x * gn n x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  rw [integral_mul_eq_inner hf hg]
  simp_rw [fun n => integral_mul_eq_inner (hfn n) (hgn n)]
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fn hfn f hf).2 h1).inner
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gn hgn g hg).2 h2)

/-- The case of one fixed factor. -/
theorem tendsto_integral_mul_const {f g : α → ℝ} {fn : ℕ → α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfn : ∀ n, MemLp (fn n) 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, fn n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) :=
  tendsto_integral_mul hf hg hfn (fun _ => hg) h1 (by simp)

/-- If `|hₙ| ≤ K |fₙ - f|` and `fₙ → f` in `L²`, then `hₙ → 0` in `L²`. -/
theorem tendsto_eLpNorm_of_le_mul {f : α → ℝ} {fn h : ℕ → α → ℝ} (K : ℝ≥0)
    (hm : ∀ n, AEStronglyMeasurable (h n) μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, |h n x| ≤ K * |fn n x - f x|)
    (h1 : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (h n) 2 μ) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => (K : ℝ≥0∞) * eLpNorm (fn n - f) 2 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) ?_
  intro n
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hm n) ?_ 2
  filter_upwards [hle n] with x hx
  exact_mod_cast hx

theorem memLp_of_tendsto_eLpNorm {f : α → ℝ} {fn : ℕ → α → ℝ} (hfn : ∀ n, MemLp (fn n) 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0)) : MemLp f 2 μ := by
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h2 : MemLp (fn n - f) 2 μ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn
  simpa using (hfn n).sub h2

end Limits

section Comp

variable {G : ℝ → ℝ} {C : ℝ≥0}

theorem abs_deriv_le_of_lipschitz (hG' : LipschitzWith C (deriv G)) (x : ℝ) :
    |deriv G x| ≤ |deriv G 0| + C * |x| := by
  have h := hG'.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  have h2 := abs_sub_abs_le_abs_sub (deriv G x) (deriv G 0)
  linarith

/-- The mean value bound for a `C¹` function with Lipschitz derivative. -/
theorem abs_comp_sub_le (hG : ContDiff ℝ 1 G) (hG' : LipschitzWith C (deriv G)) (a b : ℝ) :
    |G a - G b| ≤ |a - b| * (|deriv G 0| + C * |b| + C * |a - b|) := by
  have h := (convex_closedBall b |a - b|).norm_image_sub_le_of_norm_deriv_le (f := G)
    (C := |deriv G 0| + C * |b| + C * |a - b|) (x := b) (y := a)
    (fun x _ => (hG.differentiable one_ne_zero) x)
    (fun x hx => by
      rw [Metric.mem_closedBall, Real.dist_eq] at hx
      have h1 := abs_deriv_le_of_lipschitz hG' x
      have h2 : |x| ≤ |b| + |a - b| := by
        have := abs_sub_abs_le_abs_sub x b
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 C.coe_nonneg
      rw [Real.norm_eq_abs]
      linarith)
    (Metric.mem_closedBall_self (abs_nonneg _))
    (by rw [Metric.mem_closedBall, Real.dist_eq])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem integrable_comp (hG : ContDiff ℝ 1 G) (hG' : LipschitzWith C (deriv G)) {f : α → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x => G (f x)) μ := by
  have h1 : Integrable (fun x => |G 0| + |f x| * (|deriv G 0| + C * |f x|)) μ := by
    refine (integrable_const _).add ?_
    have h2 : MemLp (fun x => |f x|) 2 μ := hf.norm
    exact h2.integrable_mul ((memLp_const _).add (h2.const_mul _))
  refine h1.mono' (hG.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  filter_upwards with x
  have h3 := abs_comp_sub_le hG hG' (f x) 0
  have h4 := abs_sub_abs_le_abs_sub (G (f x)) (G 0)
  simp only [abs_zero, mul_zero, sub_zero, add_zero] at h3
  rw [Real.norm_eq_abs]
  linarith

theorem memLp_deriv_comp (hG' : LipschitzWith C (deriv G)) {f : α → ℝ}
    (hf : MemLp f 2 μ) : MemLp (fun x => deriv G (f x)) 2 μ := by
  have h2 : MemLp (fun x => |deriv G 0| + C * |f x|) 2 μ :=
    (memLp_const _).add (hf.norm.const_mul _)
  refine h2.mono' (hG'.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  filter_upwards with x
  exact abs_deriv_le_of_lipschitz hG' (f x)

theorem tendsto_deriv_comp (hG' : LipschitzWith C (deriv G)) {f : α → ℝ} {fn : ℕ → α → ℝ}
    (hf : MemLp f 2 μ) (hfn : ∀ n, MemLp (fn n) 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => deriv G (fn n x)) - fun x => deriv G (f x)) 2 μ)
      atTop (𝓝 0) := by
  refine tendsto_eLpNorm_of_le_mul C (fun n => ?_) (fun n => ?_) h1
  · exact ((memLp_deriv_comp hG' (hfn n)).sub (memLp_deriv_comp hG' hf)).aestronglyMeasurable
  · filter_upwards with x
    simpa [Real.dist_eq] using hG'.dist_le_mul (fn n x) (f x)

/-- If `fₙ → f` in `L²` of a finite measure and `w` is bounded, then
`∫ G(fₙ) w → ∫ G(f) w`. -/
theorem tendsto_integral_comp_mul (hG : ContDiff ℝ 1 G) (hG' : LipschitzWith C (deriv G))
    {f : α → ℝ} {fn : ℕ → α → ℝ} (hf : MemLp f 2 μ) (hfn : ∀ n, MemLp (fn n) 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0))
    {w : α → ℝ} (hw : AEStronglyMeasurable w μ) {K : ℝ} (hK : ∀ᵐ x ∂μ, |w x| ≤ K) :
    Tendsto (fun n => ∫ x, G (fn n x) * w x ∂μ) atTop (𝓝 (∫ x, G (f x) * w x ∂μ)) := by
  have hint : ∀ {h : α → ℝ}, MemLp h 2 μ → Integrable (fun x => G (h x) * w x) μ :=
    fun hh => (integrable_comp hG hG' hh).mul_bdd (c := K) hw hK
  have habs : ∀ n, MemLp (fun x => |fn n x - f x|) 2 μ := fun n => ((hfn n).sub hf).norm
  have hb : MemLp (fun x => |deriv G 0| + C * |f x|) 2 μ :=
    (memLp_const _).add (hf.norm.const_mul _)
  have hbn : ∀ n, MemLp (fun x => |deriv G 0| + C * |f x| + C * |fn n x - f x|) 2 μ :=
    fun n => hb.add ((habs n).const_mul _)
  have hlim : Tendsto (fun n => K * ∫ x, |fn n x - f x| *
      (|deriv G 0| + C * |f x| + C * |fn n x - f x|) ∂μ) atTop (𝓝 0) := by
    have h2 := tendsto_integral_mul (μ := μ) (f := fun _ => (0 : ℝ)) (MemLp.zero') hb habs hbn
      (tendsto_eLpNorm_of_le_mul 1 (fun n => ((habs n).sub MemLp.zero').aestronglyMeasurable)
        (fun n => by filter_upwards with x; simp) h1)
      (tendsto_eLpNorm_of_le_mul C (fun n => ((hbn n).sub hb).aestronglyMeasurable)
        (fun n => by filter_upwards with x; simp [abs_mul]) h1)
    simpa using h2.const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [← integral_sub (hint (hfn n)) (hint hf), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((habs n).integrable_mul (hbn n)).const_mul K) ?_
  filter_upwards [hK] with x hx
  have h3 := abs_comp_sub_le hG hG' (fn n x) (f x)
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul hx h3 (abs_nonneg _) ((abs_nonneg _).trans hx)

end Comp

section Antipodal

theorem isFiniteMeasure_sphereProb : IsFiniteMeasure sphereProb := by
  unfold sphereProb
  refine Measure.smul_finite _ ?_
  rw [ENNReal.inv_ne_top]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem measurePreserving_antipodal :
    MeasurePreserving (fun Ω : S2 => -Ω) sphereProb sphereProb := by
  have hmeas : Measurable (fun Ω : S2 => -Ω) := continuous_neg.measurable
  refine ⟨hmeas, ?_⟩
  unfold sphereProb
  rw [Measure.map_smul (hf := hmeas.aemeasurable)]
  congr 1
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (hmeas hs)]
  have h1 : ((↑) '' ((fun Ω : S2 => -Ω) ⁻¹' s) : Set E3) = -((↑) '' s) := by
    ext x
    simp only [mem_image, mem_preimage, Set.mem_neg]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, hy, by simp⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨-y, by simpa using hy, by simp [hyx]⟩
  have h2 : Ioo (0 : ℝ) 1 • (-((↑) '' s) : Set E3) = -(Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_neg]
    constructor
    · rintro ⟨r, hr, y, hy, rfl⟩
      exact ⟨r, hr, -y, hy, smul_neg _ _⟩
    · rintro ⟨r, hr, y, hy, hyx⟩
      exact ⟨r, hr, -y, by simpa using hy, by rw [smul_neg, hyx, neg_neg]⟩
  rw [h1, h2, Measure.measure_neg]

/-- The involution `(x, Ω) ↦ (x, -Ω)` preserves every measure `m ⊗ dΩ/(4π)`. -/
theorem measurePreserving_flip {X : Type*} [MeasurableSpace X] (m : Measure X) [SFinite m] :
    MeasurePreserving (fun q : X × S2 => (q.1, -q.2)) (m.prod sphereProb)
      (m.prod sphereProb) := by
  have := isFiniteMeasure_sphereProb
  exact (MeasurePreserving.id m).prod measurePreserving_antipodal

end Antipodal

end RadiativeBounds
