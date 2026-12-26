-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions

/-!
# One-variable calculus for the absorption bounds

Inequalities between exponentials and rational functions, the integrals of the hyperbolic and
exponential trial functions, the optimization of the trial amplitudes and the asymptotics of the
Bond-albedo sandwich.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace RadiativeBounds.AbsorptionCalculus

/-! ### The exponential and the rational ceiling -/

theorem one_sub_exp_lt {x : ℝ} (hx : 0 < x) : 1 - Real.exp (-2 * x) < 2 * x / (1 + x) := by
  have hpos := Real.exp_pos (-2 * x)
  rcases le_or_gt 1 x with h1 | h1
  · have : 1 ≤ 2 * x / (1 + x) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  · have h2 := Real.sum_range_le_log_div hx.le h1 2
    norm_num [Finset.sum_range_succ] at h2
    have h3 : 2 * x < Real.log ((1 + x) / (1 - x)) := by
      have : 0 < x ^ 3 := by positivity
      linarith
    have h4 : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
    have h5 := (Real.lt_log_iff_exp_lt h4).1 h3
    have h6 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]
      simp
    have h7 : 1 < Real.exp (-2 * x) * ((1 + x) / (1 - x)) :=
      h6.symm.trans_lt (mul_lt_mul_of_pos_left h5 hpos)
    have h8 : 1 - x < Real.exp (-2 * x) * (1 + x) := by
      rw [← mul_div_assoc, lt_div_iff₀ (by linarith)] at h7
      linarith
    rw [lt_div_iff₀ (by linarith)]
    linarith

theorem one_sub_exp_le {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-2 * x) ≤ min 1 (2 * x / (1 + x)) := by
  refine le_min (by linarith [Real.exp_pos (-2 * x)]) ?_
  rcases hx.eq_or_lt with rfl | h
  · simp
  · exact (one_sub_exp_lt h).le

theorem integral_mul_exp_ge {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-2 * x) / 2 ≤ ∫ t in (0 : ℝ)..1, t * Real.exp (-x / t) := by
  have h1 : ∫ t in (0 : ℝ)..1, Real.exp (-2 * x) * ((1 + 2 * x) * t - x) =
      Real.exp (-2 * x) / 2 := by
    have hi : IntervalIntegrable (fun t : ℝ => (1 + 2 * x) * t) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp
    ring
  have hi : IntervalIntegrable (fun t : ℝ => t * Real.exp (-x / t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
    · exact (measurable_id.mul (Real.measurable_exp.comp
        (measurable_const.div measurable_id))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      have h2 : Real.exp (-x / t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le (Real.exp_pos _).le)]
      calc t * Real.exp (-x / t) ≤ 1 * 1 :=
            mul_le_mul ht.2 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul _
  rw [← h1]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) hi fun t ht => ?_
  have h3 : Real.exp (-x / t) = Real.exp (-2 * x) * Real.exp (2 * x - x / t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 := Real.add_one_le_exp (2 * x - x / t)
  have h5 : (1 + 2 * x) * t - x = t * (2 * x - x / t + 1) := by
    have := ht.1.ne'
    field_simp
    ring
  rw [h3, h5]
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg ht.1.le (Real.exp_pos (-2 * x)).le)
  linarith

theorem tendsto_one_sub_exp_div :
    Tendsto (fun x : ℝ => (1 - Real.exp (-2 * x)) / (2 * x)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun x : ℝ => (1 - Real.exp (-2 * x)) / 2) 1 0 := by
    have h2 : HasDerivAt (fun x : ℝ => -2 * x) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    have h3 := (h2.exp.const_sub 1).div_const 2
    simpa using h3
  have h4 := h1.tendsto_slope_zero_right
  refine h4.congr fun x => ?_
  simp only [zero_add, mul_zero, Real.exp_zero, sub_self, zero_div, sub_zero, smul_eq_mul]
  rw [mul_comm 2 x, ← div_div, div_right_comm]
  ring

/-! ### Optimization of the amplitudes -/

theorem le_two_mul_div_of_forall {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : ℝ, A / 2 ≤ c ^ 2 * B + (1 - c) ^ 2) : A ≤ 2 * B / (1 + B) := by
  have h1 := h (1 / (1 + B))
  have hB1 : 1 + B ≠ 0 := by positivity
  have h2 : (1 / (1 + B)) ^ 2 * B + (1 - 1 / (1 + B)) ^ 2 = B / (1 + B) := by
    field_simp
    ring
  rw [h2] at h1
  rw [mul_div_assoc]
  linarith

theorem sandwich_lower_of_forall {a b A : ℝ}
    (h : ∀ c : ℝ, (1 - A) / 4 ≤ (1 - c) ^ 2 / 2 + c ^ 2 * √(a / (3 * b))) :
    (√3 - 2 * √(a / b)) / (√3 + 2 * √(a / b)) ≤ A := by
  set g := √(a / (3 * b)) with hg
  have h3 : 0 < √3 := by positivity
  have hs : √(a / b) = √3 * g := by
    rw [hg, ← Real.sqrt_mul (by norm_num)]
    congr 1
    rw [mul_comm 3 b, ← div_div]
    ring
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have h1 := h (1 / (1 + 2 * g))
  have hne : 1 + 2 * g ≠ 0 := by positivity
  have h2 : (1 - 1 / (1 + 2 * g)) ^ 2 / 2 + (1 / (1 + 2 * g)) ^ 2 * g = g / (1 + 2 * g) := by
    field_simp
    ring
  have h4 : (√3 - 2 * √(a / b)) / (√3 + 2 * √(a / b)) = 1 - 4 * (g / (1 + 2 * g)) := by
    rw [hs]
    have : √3 + 2 * (√3 * g) ≠ 0 := by positivity
    field_simp
    ring
  rw [h2] at h1
  rw [h4]
  linarith

theorem sandwich_upper_of_forall {t a b A : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ c k : ℝ, 0 < k → 2 / 3 * c
      - c ^ 2 * (1 / 4 + t / (6 * k) + k / 2 * (1 / (9 * a) + 4 / (45 * b))) ≤ (1 - A) / 4) :
    A ≤ 1 - 16 / (9 + 4 * √(3 * (t / a) + 12 / 5 * (t / b))) := by
  set e := 1 / (9 * a) + 4 / (45 * b) with he
  have he0 : 0 < e := by positivity
  set r := √(3 * (t / a) + 12 / 5 * (t / b)) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = 27 * t * e := by
    rw [hr, Real.sq_sqrt (by positivity), he]
    field_simp
    ring
  -- the best decay rate
  have hk : 0 < r / (9 * e) := by positivity
  have h1 := h ((1 / 3) / (1 / 4 + r / 9)) (r / (9 * e)) hk
  have h2 : t / (6 * (r / (9 * e))) + r / (9 * e) / 2 * e = r / 9 := by
    have ht' : t = r ^ 2 / (27 * e) := by
      rw [hr2]
      field_simp
    rw [ht']
    field_simp
    ring
  have h3 : 1 / 4 + t / (6 * (r / (9 * e))) + r / (9 * e) / 2 * e = 1 / 4 + r / 9 := by
    rw [add_assoc, h2]
  rw [h3] at h1
  have h4 : 2 / 3 * ((1 / 3) / (1 / 4 + r / 9))
      - ((1 / 3) / (1 / 4 + r / 9)) ^ 2 * (1 / 4 + r / 9) = 4 / (9 + 4 * r) := by
    field_simp
    ring
  have h5 : 16 / (9 + 4 * r) = 4 * (4 / (9 + 4 * r)) := by ring
  rw [h4] at h1
  rw [h5]
  linarith

/-! ### Integrals of the trial functions -/

/-- The bulk energy of the hyperbolic trial function. -/
theorem integral_cosh_trial {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (c : ℝ) :
    ∫ z in (0 : ℝ)..L,
        (a * (c * Real.cosh (√(3 * a * b) * (z - L / 2)) / Real.cosh (√(3 * a * b) * L / 2)) ^ 2
          + (c * √(3 * a * b) * Real.sinh (√(3 * a * b) * (z - L / 2)) /
              Real.cosh (√(3 * a * b) * L / 2)) ^ 2 / (3 * b)) =
      c ^ 2 * (2 / √3 * √(a / b) * Real.tanh (√(3 * a * b) * L / 2)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  set k := √(3 * a * b) with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = 3 * a * b := Real.sq_sqrt (by positivity)
  set C := Real.cosh (k * L / 2) with hC
  have hC0 : 0 < C := Real.cosh_pos _
  have h1 : ∀ z : ℝ, HasDerivAt (fun z => a * c ^ 2 / (C ^ 2 * k) *
      (Real.sinh (k * (z - L / 2)) * Real.cosh (k * (z - L / 2))))
      (a * (c * Real.cosh (k * (z - L / 2)) / C) ^ 2
          + (c * k * Real.sinh (k * (z - L / 2)) / C) ^ 2 / (3 * b)) z := by
    intro z
    have h2 : HasDerivAt (fun z : ℝ => k * (z - L / 2)) k z := by
      simpa using ((hasDerivAt_id z).sub_const (L / 2)).const_mul k
    have h3 := (h2.sinh.mul h2.cosh).const_mul (a * c ^ 2 / (C ^ 2 * k))
    convert h3 using 1
    simp only [mul_pow, div_pow, hk2]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h1 z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h4 : k * (L - L / 2) = k * L / 2 := by ring
  have h5 : k * (0 - L / 2) = -(k * L / 2) := by ring
  rw [h4, h5, Real.sinh_neg, Real.cosh_neg, Real.tanh_eq_sinh_div_cosh, ← hC]
  have h6 : √(a / b) = √3 * a / k := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, hk2, mul_pow,
      Real.sq_sqrt (by norm_num)]
    field_simp
  rw [h6]
  have : √3 ≠ 0 := by positivity
  field_simp
  ring

theorem integral_exp_two_mul_Ioi {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun z : ℝ => Real.exp (-k * z) ^ 2) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), Real.exp (-k * z) ^ 2 = 1 / (2 * k) := by
  have h1 : ∀ z : ℝ, Real.exp (-k * z) ^ 2 = Real.exp (-(2 * k) * z) := fun z => by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [h1]
  refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0, ?_⟩
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp

/-! ### The universal function -/

theorem continuousOn_sq_div {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => t ^ 2 / (2 * t + x)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  linarith [ht.1]

theorem Lfun_eq_mean {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) = Lfun x / 4 := by
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => t ^ 2 / 4 - x * t / 4 + x ^ 2 / 8 * Real.log (2 * t + x))
      (t ^ 2 / (2 * t + x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hp : 0 < 2 * t + x := by linarith [ht.1]
    have h2 : HasDerivAt (fun t : ℝ => 2 * t + x) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const x
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (2 * t / 4) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 4
    have h4 : HasDerivAt (fun t : ℝ => x * t / 4) (x / 4) t := by
      simpa using ((hasDerivAt_id t).const_mul x).div_const 4
    have h5 := (h3.sub h4).add ((h2.log hp.ne').const_mul (x ^ 2 / 8))
    convert h5 using 1
    have hne := hp.ne'
    generalize hy : 2 * t + x = y at hne ⊢
    obtain rfl : x = y - 2 * t := by linarith
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
  · have h6 : Real.log (1 + 2 / x) = Real.log (2 + x) - Real.log x := by
      rw [← Real.log_div (by positivity) hx.ne']
      congr 1
      field_simp
      ring
    rw [Lfun, ite_eq_right hx.ne', h6]
    simp
    ring
  · exact (continuousOn_sq_div hx).intervalIntegrable

theorem Lfun_pos {x : ℝ} (hx : 0 < x) : 0 < Lfun x := by
  have h1 := Lfun_eq_mean hx
  have h2 : 0 < ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
    · exact (continuousOn_sq_div hx).intervalIntegrable
    · have := ht.1
      positivity
  linarith

/-- `¾ x L(x) < 1`. -/
theorem mul_Lfun_lt {x : ℝ} (hx : 0 < x) : 3 / 4 * x * Lfun x < 1 := by
  have h1 := Lfun_eq_mean hx
  have hc : IntervalIntegrable (fun t : ℝ => t ^ 2 / (2 * t + x)) volume 0 1 :=
    (continuousOn_sq_div hx).intervalIntegrable
  have h2 : ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) ≤
      ∫ t in (0 : ℝ)..1, (1 / x * t ^ 2 - 2 / (x * (2 + x)) * t ^ 3) := by
    refine intervalIntegral.integral_mono_on zero_le_one hc
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have h3 : 1 / x * t ^ 2 - 2 / (x * (2 + x)) * t ^ 3 - t ^ 2 / (2 * t + x) =
        4 * t ^ 3 * (1 - t) / (x * (2 + x) * (2 * t + x)) := by
      have hp : 2 * t + x ≠ 0 := by linarith [ht.1]
      generalize hy : 2 * t + x = y at hp ⊢
      field_simp
      rw [← hy]
      ring
    have h4 : 0 ≤ 4 * t ^ 3 * (1 - t) / (x * (2 + x) * (2 * t + x)) := by
      have h5 := ht.1
      have h6 : 0 ≤ 1 - t := by linarith [ht.2]
      positivity
    linarith
  rw [h1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow] at h2
  norm_num at h2
  have h7 : 0 < 2 / (x * (2 + x)) * (1 / 4) := by positivity
  have h8 : Lfun x / 4 < x⁻¹ * (1 / 3) := by linarith
  have h9 := mul_lt_mul_of_pos_left h8 (by positivity : (0 : ℝ) < 3 * x)
  have h10 : 3 * x * (x⁻¹ * (1 / 3)) = 1 := by field_simp
  linarith

theorem tendsto_Lfun_zero : Tendsto Lfun (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    rw [Lfun, ite_eq_right hx.ne']
    have : 0 ≤ x ^ 2 / 2 * Real.log (1 + 2 / x) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_pos two_pos hx]))
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    rw [Lfun, ite_eq_right hx.ne']
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / x)
    have h3 : x ^ 2 / 2 * Real.log (1 + 2 / x) ≤ x ^ 2 / 2 * (1 + 2 / x - 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : x ^ 2 / 2 * (1 + 2 / x - 1) = x := by
      field_simp
      ring
    linarith

/-! ### Asymptotics of the sandwich -/

theorem sandwich_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a t b : ℝ, 0 < a → 0 < t → 0 < b → a / t < δ → a / b < δ →
      |(1 - (√3 - 2 * √(a / t)) / (√3 + 2 * √(a / t))) / (4 / √3 * √(a / t)) - 1| ≤ η ∧
        |(1 - (1 - 16 / (9 + 4 * √(3 * (t / a) + 12 / 5 * (t / b))))) / (4 / √3 * √(a / t)) - 1|
          ≤ η := by
  have h3 : 0 < √3 := by positivity
  let F : ℝ × ℝ → ℝ := fun p => √3 / (√3 + 2 * √p.1)
  let G : ℝ × ℝ → ℝ := fun p => 4 * √3 / (9 * √p.1 + 4 * √(3 + 12 / 5 * p.2))
  have hF : Tendsto F (𝓝 (0, 0)) (𝓝 1) := by
    have h : ContinuousAt F (0, 0) := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp
    have h0 : F (0, 0) = 1 := by simp [F, h3.ne']
    rw [← h0]
    exact h
  have hG : Tendsto G (𝓝 (0, 0)) (𝓝 1) := by
    have h : ContinuousAt G (0, 0) := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp
    have h0 : G (0, 0) = 1 := by simp [G, h3.ne']
    rw [← h0]
    exact h
  have h1 := (Metric.tendsto_nhds.1 hF η hη).and (Metric.tendsto_nhds.1 hG η hη)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, fun a t b ha ht hb h4 h5 => ?_⟩
  have hs : 0 < √(a / t) := by positivity
  have hs2 : √(a / t) ^ 2 = a / t := Real.sq_sqrt (by positivity)
  have h6 : dist ((a / t, a / b) : ℝ × ℝ) (0, 0) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact ⟨h4, h5⟩
  obtain ⟨h7, h8⟩ := h2 h6
  rw [Real.dist_eq] at h7 h8
  constructor
  · refine le_of_eq_of_le ?_ h7.le
    congr 2
    simp only [F]
    have : √3 + 2 * √(a / t) ≠ 0 := by positivity
    field_simp
    ring
  · refine le_of_eq_of_le ?_ h8.le
    congr 2
    simp only [G]
    have h9 : √(3 * (t / a) + 12 / 5 * (t / b)) = √(3 + 12 / 5 * (a / b)) / √(a / t) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
    have h10 : 0 < √(3 + 12 / 5 * (a / b)) := by positivity
    rw [h9]
    field_simp
    ring

/-- A number between two values that are both close to one is close to one. -/
theorem ratio_of_sandwich {A l u d η : ℝ} (hd : 0 < d) (hl : l ≤ A) (hu : A ≤ u)
    (h1 : |(1 - l) / d - 1| ≤ η) (h2 : |(1 - u) / d - 1| ≤ η) : |(1 - A) / d - 1| ≤ η := by
  rw [abs_le] at *
  have h3 : (1 - A) / d ≤ (1 - l) / d := by gcongr
  have h4 : (1 - u) / d ≤ (1 - A) / d := by gcongr
  constructor <;> linarith [h1.2, h2.1]

end RadiativeBounds.AbsorptionCalculus
