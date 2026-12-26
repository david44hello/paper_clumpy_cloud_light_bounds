-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellTrial
public import RadiativeBounds.Transport.ShellPolar
public import RadiativeBounds.Transport.ShellImpact
public import RadiativeBounds.Support.IntervalExtension

/-!
# Odd functions of the impact parameter

The function `sgn(μ) h(b(r)² (1 - μ²))` is constant along null geodesics. If `h` vanishes from
some `e² < b_esc²` on, its support stays away from the turning points `μ = 0`, and it is a `C¹`
function on the closed shell. The substitution `s = b² (1 - μ²)` at fixed radius.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-! ### A smooth sign -/

/-- A smooth odd function with the values `1` for `t ≥ a` and `-1` for `t ≤ -a`. -/
def smoothSign (a t : ℝ) : ℝ := Real.smoothTransition (t / a) - Real.smoothTransition (-t / a)

theorem smoothSign_neg (a t : ℝ) : smoothSign a (-t) = -smoothSign a t := by
  simp [smoothSign]

theorem contDiff_smoothSign (a : ℝ) : ContDiff ℝ 1 (smoothSign a) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const a)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.div_const a))

theorem smoothSign_of_le {a t : ℝ} (ha : 0 < a) (h : a ≤ t) : smoothSign a t = 1 := by
  rw [smoothSign, Real.smoothTransition.one_of_one_le ((one_le_div ha).2 h),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le),
    sub_zero]

theorem abs_smoothSign_le (a t : ℝ) : |smoothSign a t| ≤ 1 := by
  rw [smoothSign, abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg (t / a), Real.smoothTransition.le_one
    (t / a), Real.smoothTransition.nonneg (-t / a), Real.smoothTransition.le_one (-t / a)]

theorem smoothSign_sq {a t : ℝ} (ha : 0 < a) (h : a < |t|) : smoothSign a t ^ 2 = 1 := by
  rcases lt_abs.1 h with h | h
  · rw [smoothSign_of_le ha h.le, one_pow]
  · have h1 := smoothSign_neg a (-t)
    rw [neg_neg, smoothSign_of_le ha h.le] at h1
    rw [h1]
    norm_num

theorem deriv_smoothSign {a t : ℝ} (ha : 0 < a) (h : a < |t|) : deriv (smoothSign a) t = 0 := by
  rcases lt_abs.1 h with h | h
  · have h1 : smoothSign a =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with s hs using smoothSign_of_le ha (le_of_lt hs)
    rw [h1.deriv_eq, deriv_const]
  · have h1 : smoothSign a =ᶠ[𝓝 t] fun _ => -1 := by
      filter_upwards [Iio_mem_nhds (show t < -a by linarith)] with s hs
      have h2 := smoothSign_neg a (-s)
      rw [neg_neg, smoothSign_of_le (t := -s) ha (by rw [mem_Iio] at hs; linarith)] at h2
      exact h2
    rw [h1.deriv_eq, deriv_const]

/-! ### The trial function -/

/-- The profile `sgn(μ) h(β(r) (1 - μ²))` with a smooth sign. -/
def impactProfile (β h : ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  smoothSign a p.2 * h (β p.1 * (1 - p.2 ^ 2))

theorem contDiff_impactProfile {β h : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (hh : ContDiff ℝ 1 h)
    (a : ℝ) : ContDiff ℝ 1 (impactProfile β h a) :=
  ((contDiff_smoothSign a).comp contDiff_snd).mul
    (hh.comp ((hβ.comp contDiff_fst).mul (contDiff_const.sub (contDiff_snd.pow 2))))

theorem impactProfile_neg (β h : ℝ → ℝ) (a r t : ℝ) :
    impactProfile β h a (r, -t) = -impactProfile β h a (r, t) := by
  simp [impactProfile, smoothSign_neg]

namespace StaticMetric

variable (G : StaticMetric)

/-- A `C¹` extension of `b²` to all radii. -/
theorem exists_contDiff_b_sq :
    ∃ β : ℝ → ℝ, ContDiff ℝ 1 β ∧ ∀ r ∈ Icc G.Rin G.Rout, β r = G.b r ^ 2 := by
  have h : ContDiffOn ℝ (1 : ℕ) (fun r => G.b r ^ 2) (Icc G.Rin G.Rout) :=
    ((contDiffOn_id.div (G.contDiffOn_N.of_le (by norm_num))
      fun r hr => (G.N_pos r hr).ne').pow 2)
  obtain ⟨β, h1, h2⟩ := exists_contDiff_eqOn_Icc 1 G.Rin_lt_Rout h
  exact ⟨β, by exact_mod_cast h1, h2⟩

/-- The hypotheses on the trial function: `h` vanishes from `e² < b_esc² (1 - a²)` on. -/
structure IsImpactTrial (β h : ℝ → ℝ) (a e : ℝ) : Prop where
  contDiff_β : ContDiff ℝ 1 β
  β_eq : ∀ r ∈ Icc G.Rin G.Rout, β r = G.b r ^ 2
  contDiff_h : ContDiff ℝ 1 h
  bounded_h : ∃ C, ∀ s, |h s| ≤ C
  a_pos : 0 < a
  lt_besc : e ^ 2 < G.besc ^ 2 * (1 - a ^ 2)
  h_zero : ∀ s, e ^ 2 ≤ s → h s = 0

variable {G} {β h : ℝ → ℝ} {a e : ℝ}

theorem IsImpactTrial.lt_abs (hd : G.IsImpactTrial β h a e) {r t : ℝ} (hr : r ∈ Icc G.Rin G.Rout)
    (hne : h (β r * (1 - t ^ 2)) ≠ 0) : a < |t| := by
  by_contra hle
  rw [not_lt] at hle
  refine hne (hd.h_zero _ ?_)
  have h1 : t ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have h2 : G.besc ^ 2 ≤ G.b r ^ 2 := pow_le_pow_left₀ G.besc_pos.le (G.besc_le hr) 2
  have h3 : 0 < G.besc ^ 2 * (1 - a ^ 2) := (sq_nonneg e).trans_lt hd.lt_besc
  have h4 : 0 < 1 - a ^ 2 := pos_of_mul_pos_right h3 (sq_nonneg _)
  rw [hd.β_eq r hr]
  exact hd.lt_besc.le.trans (mul_le_mul h2 (by linarith) h4.le (sq_nonneg _))

/-- The trial function squared. -/
theorem IsImpactTrial.profile_sq (hd : G.IsImpactTrial β h a e) {r : ℝ}
    (hr : r ∈ Icc G.Rin G.Rout) (t : ℝ) :
    impactProfile β h a (r, t) ^ 2 = h (β r * (1 - t ^ 2)) ^ 2 := by
  by_cases hne : h (β r * (1 - t ^ 2)) = 0
  · simp [impactProfile, hne]
  · rw [impactProfile, mul_pow, smoothSign_sq hd.a_pos (hd.lt_abs hr hne), one_mul]

/-- The trial function on outward directions. -/
theorem IsImpactTrial.profile_pos (hd : G.IsImpactTrial β h a e) {r t : ℝ}
    (hr : r ∈ Icc G.Rin G.Rout) (ht : 0 ≤ t) :
    impactProfile β h a (r, t) = h (β r * (1 - t ^ 2)) := by
  by_cases hne : h (β r * (1 - t ^ 2)) = 0
  · simp [impactProfile, hne]
  · have h1 := hd.lt_abs hr hne
    rw [abs_of_nonneg ht] at h1
    rw [impactProfile, smoothSign_of_le hd.a_pos h1.le, one_mul]

/-- The trial function is constant along null geodesics. -/
theorem IsImpactTrial.profileDeriv_eq_zero (hd : G.IsImpactTrial β h a e) {q : E3 × S2}
    (hq : q.1 ∈ G.region) : G.profileDeriv (impactProfile β h a) q = 0 := by
  have hrI : ‖q.1‖ ∈ Ioo G.Rin G.Rout := hq
  have hr := Ioo_subset_Icc_self hrI
  have hB := (G.B_pos _ hr).ne'
  have hN := (G.N_pos _ hr).ne'
  set r := ‖q.1‖ with hrdef
  set μ := radialMu q.1 q.2 with hμ
  have hβ' : HasDerivAt β (r ^ 2 * (G.B r / G.N r ^ 2) * (2 * G.kappa r)) r := by
    refine (G.hasDerivAt_b_sq hrI).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hrI.1 hrI.2] with s hs using hd.β_eq s hs
  have w1 : HasFDerivAt (fun p : ℝ × ℝ => β p.1)
      ((r ^ 2 * (G.B r / G.N r ^ 2) * (2 * G.kappa r)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, μ) :=
    hβ'.comp_hasFDerivAt (r, μ) hasFDerivAt_fst
  have hsq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * μ)) μ := by
    simpa using (hasDerivAt_pow 2 μ).const_sub 1
  have w2 : HasFDerivAt (fun p : ℝ × ℝ => 1 - p.2 ^ 2)
      ((-(2 * μ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, μ) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, μ) :=
      hasFDerivAt_snd
    exact HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.2) (r, μ) hsq h1
  have w3 := w1.fun_mul w2
  have hh' : HasDerivAt h (deriv h (β r * (1 - μ ^ 2))) (β r * (1 - μ ^ 2)) :=
    (hd.contDiff_h.differentiable one_ne_zero _).hasDerivAt
  have w4 := hh'.comp_hasFDerivAt (r, μ) w3
  have hs' : HasDerivAt (smoothSign a) (deriv (smoothSign a) μ) μ :=
    ((contDiff_smoothSign a).differentiable one_ne_zero _).hasDerivAt
  have w5 : HasFDerivAt (fun p : ℝ × ℝ => smoothSign a p.2)
      (deriv (smoothSign a) μ • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, μ) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, μ) :=
      hasFDerivAt_snd
    exact HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.2) (r, μ) hs' h1
  have w6 := w5.fun_mul w4
  have hz : h (β r * (1 - μ ^ 2)) * deriv (smoothSign a) μ = 0 := by
    by_cases hne : h (β r * (1 - μ ^ 2)) = 0
    · rw [hne, zero_mul]
    · rw [deriv_smoothSign hd.a_pos (hd.lt_abs hr hne), mul_zero]
  have w7 : fderiv ℝ (impactProfile β h a) (r, μ) = _ := w6.fderiv
  rw [profileDeriv, ← hrdef, ← hμ, w7]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Function.comp]
  have hv : β r * (-(2 * μ) * (G.kappa r * (1 - μ ^ 2)))
      + (1 - μ ^ 2) * (r ^ 2 * (G.B r / G.N r ^ 2) * (2 * G.kappa r) * (μ / G.B r)) = 0 := by
    rw [hd.β_eq r hr, b]
    field_simp
    ring
  rw [hv]
  linear_combination (G.kappa r * (1 - μ ^ 2)) * hz

end StaticMetric

/-! ### The substitution `s = b² (1 - μ²)` -/

theorem image_one_sub_sq {b : ℝ} (hb : 0 < b) :
    (fun t : ℝ => b ^ 2 * (1 - t ^ 2)) '' Ioo 0 1 = Ioo 0 (b ^ 2) := by
  have hb2 : 0 < b ^ 2 := by positivity
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : 0 < t ^ 2 := by have := ht.1; positivity
    have h2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    constructor
    · exact mul_pos hb2 (by linarith)
    · nlinarith
  · intro hs
    have h1 : 0 < s / b ^ 2 := div_pos hs.1 hb2
    have h2 : s / b ^ 2 < 1 := (div_lt_one hb2).2 hs.2
    refine ⟨√(1 - s / b ^ 2), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' one_pos]
      linarith
    · simp only
      rw [Real.sq_sqrt (by linarith)]
      field_simp
      ring

theorem integral_impact_subst {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ s in Ioo 0 (b ^ 2), g s = ∫ t in Ioo (0 : ℝ) 1, 2 * b ^ 2 * t * g (b ^ 2 * (1 - t ^ 2)) := by
  have hb2 : 0 < b ^ 2 := by positivity
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => b ^ 2 * (1 - t ^ 2))
      (b ^ 2 * -(2 * t)) (Ioo 0 1) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    exact (h1.const_mul (b ^ 2)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => b ^ 2 * (1 - t ^ 2)) (Ioo 0 1) := by
    intro t ht u hu h
    have h1 := mul_left_cancel₀ hb2.ne' h
    have h2 : t ^ 2 = u ^ 2 := by linarith
    exact (pow_left_inj₀ ht.1.le hu.1.le two_ne_zero).1 h2
  rw [← image_one_sub_sq hb, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h1 : |b ^ 2 * -(2 * t)| = 2 * b ^ 2 * t := by
    rw [abs_mul, abs_of_pos hb2, abs_neg, abs_of_pos (by linarith [ht.1])]
    ring
  simp only [h1, smul_eq_mul]

/-- With the weight `μ`. -/
theorem integral_mul_impact {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, t * g (b ^ 2 * (1 - t ^ 2)) =
      1 / (2 * b ^ 2) * ∫ s in Ioo 0 (b ^ 2), g s := by
  rw [integral_impact_subst hb, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  field_simp

/-- Without weight. -/
theorem integral_impact {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, g (b ^ 2 * (1 - t ^ 2)) =
      ∫ s in Ioo 0 (b ^ 2), g s / (2 * b ^ 2 * √(1 - s / b ^ 2)) := by
  rw [integral_impact_subst hb]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h1 : 1 - b ^ 2 * (1 - t ^ 2) / b ^ 2 = t ^ 2 := by
    field_simp
    ring
  have h2 := ht.1.ne'
  rw [h1, Real.sqrt_sq ht.1.le]
  field_simp

/-- An integral over `[-1, 1]` of an even function. -/
theorem half_integral_even {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ t, g (-t) = g t) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, g t = ∫ t in Ioo (0 : ℝ) 1, g t := by
  have h1 : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    have h2 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := 1)
    simp only [he, neg_zero] at h2
    exact h2.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-1) 0)
    (hg.intervalIntegrable 0 1), h1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  ring

/-- The half-range integral of a function of `μ` over a boundary sphere. -/
theorem StaticMetric.half_profile (G : StaticMetric) {g : ℝ → ℝ} (hg : Continuous g) :
    G.data.half (fun q => g (faceMu q)) = ∫ t in Ioo (0 : ℝ) 1, t * g t := by
  have hc : Continuous fun t : ℝ => max t 0 * g t := by fun_prop
  have hi : Integrable (fun q : S2 × S2 => max (faceMu q) 0 * g (faceMu q)) sphereFaceProb :=
    integrable_sphereFaceProb_of_continuous (hc.comp continuous_faceMu)
  have h1 : ∫ q, max (faceMu q) 0 * g (faceMu q) ∂sphereFaceProb =
      (1 / 2) * ∫ t in (-1 : ℝ)..1, max t 0 * g t := by
    refine (integral_prod _ hi).trans ?_
    have h2 : ∀ n : S2, ∫ Ω : S2, max (faceMu (n, Ω)) 0 * g (faceMu (n, Ω)) ∂sphereProb =
        (1 / 2) * ∫ t in (-1 : ℝ)..1, max t 0 * g t :=
      fun n => integral_continuous_inner_sphereProb n hc
    simp only [h2, integral_const, probReal_univ, one_smul]
  change 2 * ∫ q, max (faceMu q) 0 * g (faceMu q) ∂sphereFaceProb = _
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := -1) (b := 0) (fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [max_eq_right ht.2, zero_mul]),
    intervalIntegral.integral_congr (g := fun t => t * g t) (a := 0) (b := 1) (fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [max_eq_left ht.1]),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp

end RadiativeBounds
