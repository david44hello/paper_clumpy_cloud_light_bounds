-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions

/-!
# The universal function `L`

The integral `Λ(x) = ∫₀¹ t²/(2t + x) dt = L(x)/4`, two-sided bounds of `L`, and the expansions of
the rank-one function `L_*` for thin and for thick slabs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace RadiativeBounds

/-- `t²/(2t + x)` is continuous on `[0, 1]` for `x > 0`. -/
theorem continuousOn_Lfun_integrand {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => t ^ 2 / (2 * t + x)) (uIcc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have := ht.1
  positivity

theorem Lfun_eq_four_mul_integral {x : ℝ} (hx : 0 < x) :
    Lfun x = 4 * ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) := by
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => t ^ 2 / 4 - x / 4 * t + x ^ 2 / 8 * Real.log (2 * t + x))
        (t ^ 2 / (2 * t + x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 2 * t + x := by have := ht.1; positivity
    have d1 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (2 * t / 4) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 4
    have d2 : HasDerivAt (fun t : ℝ => x / 4 * t) (x / 4) t := by
      simpa using (hasDerivAt_id t).const_mul (x / 4)
    have d3 : HasDerivAt (fun t : ℝ => 2 * t + x) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const x
    have d4 := ((d1.sub d2).add ((d3.log hpos.ne').const_mul (x ^ 2 / 8)))
    have e : t ^ 2 / (2 * t + x) = 2 * t / 4 - x / 4 + x ^ 2 / 8 * (2 / (2 * t + x)) := by
      have h2 : 2 / (2 * t + x) * (2 * t + x) = 2 := div_mul_cancel₀ _ hpos.ne'
      rw [div_eq_iff hpos.ne']
      linear_combination -(x ^ 2 / 8) * h2
    rw [e]
    exact d4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    (continuousOn_Lfun_integrand hx).intervalIntegrable, Lfun, ite_eq_right hx.ne']
  have h2 : Real.log (1 + 2 / x) = Real.log (2 + x) - Real.log x := by
    rw [← Real.log_div (by positivity) hx.ne']
    congr 1
    field_simp
    ring
  rw [h2]
  simp only [mul_one, mul_zero, zero_add]
  ring

/-- The formula with `|t|` holds for all `x ≥ 0`. -/
theorem integral_sq_div_eq_Lfun {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * |t| + x) = Lfun x / 4 := by
  have h1 : ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * |t| + x) = ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [abs_of_nonneg ht.1]
  rw [h1]
  rcases hx.eq_or_lt with rfl | hx
  · have h2 : ∀ t : ℝ, t ^ 2 / (2 * t + 0) = 1 / 2 * t := fun t => by
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
        ring
    have h3 : ∫ t in (0 : ℝ)..1, 1 / 2 * t = 1 / 4 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
    simp only [h2, h3, Lfun, ite_true]
  · rw [Lfun_eq_four_mul_integral hx]
    ring

theorem Lfun_zero : Lfun 0 = 1 := by simp [Lfun]

/-- `L` is non-negative. -/
theorem Lfun_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Lfun x := by
  have h := integral_sq_div_eq_Lfun hx
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * |t| + x) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
  linarith

/-- Integrals of the polynomials that occur below. -/
theorem integral_quartic (a b c : ℝ) :
    ∫ t in (0 : ℝ)..1, (a * t ^ 2 + b * t ^ 3 + c * t ^ 4) = a / 3 + b / 4 + c / 5 := by
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => a * t ^ 3 / 3 + b * t ^ 4 / 4 + c * t ^ 5 / 5)
        (a * t ^ 2 + b * t ^ 3 + c * t ^ 4) t := by
    intro t _
    have d := ((((hasDerivAt_pow 3 t).const_mul a).div_const 3).add
      (((hasDerivAt_pow 4 t).const_mul b).div_const 4)).add
      (((hasDerivAt_pow 5 t).const_mul c).div_const 5)
    convert d using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- A pointwise lower bound of the integrand gives a lower bound of `L`. -/
theorem le_Lfun_of_le {x : ℝ} (hx : 0 < x) (a b c : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a * t ^ 2 + b * t ^ 3 + c * t ^ 4 ≤ t ^ 2 / (2 * t + x)) :
    4 * (a / 3 + b / 4 + c / 5) ≤ Lfun x := by
  rw [Lfun_eq_four_mul_integral hx, ← integral_quartic]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuousOn_Lfun_integrand hx).intervalIntegrable h

/-- A pointwise upper bound of the integrand gives an upper bound of `L`. -/
theorem Lfun_le_of_le {x : ℝ} (hx : 0 < x) (a b c : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, t ^ 2 / (2 * t + x) ≤ a * t ^ 2 + b * t ^ 3 + c * t ^ 4) :
    Lfun x ≤ 4 * (a / 3 + b / 4 + c / 5) := by
  rw [Lfun_eq_four_mul_integral hx, ← integral_quartic]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact intervalIntegral.integral_mono_on zero_le_one
    (continuousOn_Lfun_integrand hx).intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _) h

/-- `L(x) ≥ 4/(3x + 9/2)`. -/
theorem le_Lfun {x : ℝ} (hx : 0 < x) : 8 / (6 * x + 9) ≤ Lfun x := by
  have h := le_Lfun_of_le hx (2 * (2 / (3 + 2 * x)) - (2 / (3 + 2 * x)) ^ 2 * x)
    (-(2 * (2 / (3 + 2 * x)) ^ 2)) 0 fun t ht => by
      have h1 : 0 < 2 * t + x := by have := ht.1; positivity
      rw [le_div_iff₀ h1]
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (1 - 2 / (3 + 2 * x) * (2 * t + x)))]
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

/-- `L(x) ≤ 4/(3x) - 2/x² + 16/(5x³)`. -/
theorem Lfun_le {x : ℝ} (hx : 0 < x) :
    Lfun x ≤ 4 / (3 * x) - 2 / x ^ 2 + 16 / (5 * x ^ 3) := by
  have h := Lfun_le_of_le hx (1 / x) (-(2 / x ^ 2)) (4 / x ^ 3) fun t ht => by
    have h0 := ht.1
    have h1 : 0 < 2 * t + x := by positivity
    rw [div_le_iff₀ h1]
    have h2 : (1 / x * t ^ 2 + -(2 / x ^ 2) * t ^ 3 + 4 / x ^ 3 * t ^ 4) * (2 * t + x) =
        t ^ 2 + 8 * t ^ 5 / x ^ 3 := by
      field_simp
      ring
    rw [h2]
    exact le_add_of_nonneg_right (by positivity)
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- `¾ x L(x) < 1`. -/
theorem mul_Lfun_lt_one {x : ℝ} (hx : 0 ≤ x) : 3 / 4 * x * Lfun x < 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := Lfun_le_of_le hx (1 / x) (-(2 / (x * (2 + x)))) 0 fun t ht => by
    have h0 := ht.1
    have h1 : 0 < 2 * t + x := by positivity
    rw [div_le_iff₀ h1]
    have h2 : (1 / x * t ^ 2 + -(2 / (x * (2 + x))) * t ^ 3 + 0 * t ^ 4) * (2 * t + x) =
        t ^ 2 + 4 * t ^ 3 * (1 - t) / (x * (2 + x)) := by
      field_simp
      ring
    rw [h2]
    have h3 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    exact le_add_of_nonneg_right (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 / 4 * x)
  refine h4.trans_lt ?_
  have h5 : 3 / 4 * x * (4 * (1 / x / 3 + -(2 / (x * (2 + x))) / 4 + 0 / 5)) =
      1 - 3 / (2 * (2 + x)) := by
    field_simp
    ring
  rw [h5]
  exact sub_lt_self _ (by positivity)

theorem Lfun_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Lfun x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Lfun_zero]
  · exact lt_of_lt_of_le (by positivity) (le_Lfun hx)

/-- The denominator of `L_*` is positive. -/
theorem Lstar_denominator_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < 1 - 3 / 4 * (x - y) * Lfun x := by
  have h1 := mul_Lfun_lt_one hx
  have h2 := mul_nonneg hy (Lfun_nonneg hx)
  nlinarith

/-- The rank-one bound is at least as good as the `P₁` bound. -/
theorem le_Lstar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 4 / (3 * y + 9 / 2) ≤ Lstar x y := by
  set b := 8 / (6 * x + 9) with hb
  have hb0 : 0 < b := by positivity
  have hbe : b * (3 / 4 * x + 9 / 8) = 1 := by
    rw [hb]
    field_simp
    ring
  have h1 : b ≤ Lfun x := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hb, Lfun_zero]
      norm_num
    · exact le_Lfun hx
  have d2 : 1 - 3 / 4 * (x - y) * b = (3 / 4 * y + 9 / 8) * b := by linear_combination -hbe
  have d3 : 0 < 1 - 3 / 4 * (x - y) * b := by
    rw [d2]
    positivity
  have e1 : 4 / (3 * y + 9 / 2) = b / (1 - 3 / 4 * (x - y) * b) := by
    rw [d2]
    field_simp
    ring
  rw [e1, Lstar, div_le_div_iff₀ d3 (Lstar_denominator_pos hx hy)]
  linarith

/-- Expansion of `L_*` for thin slabs. -/
theorem Lstar_thin :
    ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ τ ∈ Ioo 0 δ, ∀ g ∈ Icc (-1 : ℝ) 1,
      |Lstar τ ((1 - g) * τ) - (1 - (1 - 3 / 4 * g) * τ)| ≤ C * τ ^ 2 * |Real.log τ| := by
  refine ⟨12, 1 / 4, by norm_num, by norm_num, fun τ hτ g hg => ?_⟩
  obtain ⟨h0, h1⟩ := hτ
  have hlog : 1 ≤ |Real.log τ| := by
    rw [abs_of_neg (Real.log_neg h0 (by linarith))]
    have h2 : Real.log τ ≤ Real.log (1 / 4) := Real.log_le_log h0 h1.le
    have h3 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  set R := τ ^ 2 / 2 * Real.log (1 + 2 / τ) with hR
  have hL : Lfun τ = 1 - τ + R := by rw [Lfun, ite_eq_right h0.ne']
  have hR0 : 0 ≤ R := by
    have : 0 ≤ Real.log (1 + 2 / τ) := Real.log_nonneg (by
      have : 0 ≤ 2 / τ := by positivity
      linarith)
    positivity
  have hR1 : R ≤ τ ^ 2 * |Real.log τ| := by
    have h2 : Real.log (1 + 2 / τ) = Real.log (2 + τ) - Real.log τ := by
      rw [← Real.log_div (by positivity) h0.ne']
      congr 1
      field_simp
      ring
    have h3 : Real.log (2 + τ) ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by positivity) (by have := Real.exp_one_gt_d9; linarith)
    have h4 : Real.log (1 + 2 / τ) ≤ 2 * |Real.log τ| := by
      rw [h2]
      have := neg_abs_le (Real.log τ)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ τ ^ 2 / 2)
    rw [hR]
    linarith
  have hL1 : Lfun τ ≤ 1 := by
    have h2 : Real.log (1 + 2 / τ) ≤ 2 / τ := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / τ)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ τ ^ 2 / 2)
    have h4 : τ ^ 2 / 2 * (2 / τ) = τ := by field_simp
    rw [hL]
    linarith
  have hL0 := Lfun_nonneg h0.le
  obtain ⟨g1, g2⟩ := hg
  set l := Lfun τ
  set Λ := |Real.log τ|
  have hτl0 : 0 ≤ τ * l := by positivity
  have hτl1 : τ * l ≤ τ := mul_le_of_le_one_right h0.le hL1
  have hden : 1 / 2 ≤ 1 - 3 / 4 * (τ - (1 - g) * τ) * l := by
    have e : 3 / 4 * (τ - (1 - g) * τ) * l = 3 / 4 * (g * (τ * l)) := by ring
    have : g * (τ * l) ≤ 1 * (τ * l) := mul_le_mul_of_nonneg_right g2 hτl0
    rw [e]
    linarith
  have hden0 : 0 < 1 - 3 / 4 * (τ - (1 - g) * τ) * l := by linarith
  -- the bracket of the numerator
  set B := 1 - l + τ * l * (1 - 3 / 4 * g) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ τ * l * (1 - 3 / 4 * g) := mul_nonneg hτl0 (by linarith)
    linarith
  have hB1 : B ≤ 3 * τ := by
    have : τ * l * (1 - 3 / 4 * g) ≤ τ * 2 :=
      mul_le_mul hτl1 (by linarith) (by linarith) h0.le
    linarith
  have hnum : l - (1 - 3 / 4 * (τ - (1 - g) * τ) * l) * (1 - (1 - 3 / 4 * g) * τ) =
      R - 3 / 4 * g * τ * B := by
    rw [hB]
    linear_combination hL
  have hnum1 : |R - 3 / 4 * g * τ * B| ≤ 4 * (τ ^ 2 * Λ) := by
    have h2 : |3 / 4 * g * τ * B| ≤ 3 * τ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg hB0,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      have h3 : |g| ≤ 1 := abs_le.2 ⟨g1, g2⟩
      have h4 : |g| * (τ * B) ≤ 1 * (τ * (3 * τ)) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left hB1 h0.le) (by positivity) zero_le_one
      nlinarith
    have h3 : τ ^ 2 * 1 ≤ τ ^ 2 * Λ := mul_le_mul_of_nonneg_left hlog (by positivity)
    calc |R - 3 / 4 * g * τ * B| ≤ |R| + |3 / 4 * g * τ * B| := abs_sub _ _
      _ ≤ τ ^ 2 * Λ + 3 * τ ^ 2 := by rw [abs_of_nonneg hR0]; exact add_le_add hR1 h2
      _ ≤ _ := by linarith
  have e : Lstar τ ((1 - g) * τ) - (1 - (1 - 3 / 4 * g) * τ) =
      (R - 3 / 4 * g * τ * B) / (1 - 3 / 4 * (τ - (1 - g) * τ) * l) := by
    rw [← hnum, Lstar, eq_div_iff hden0.ne', sub_mul, div_mul_cancel₀ _ hden0.ne']
    ring
  rw [e, abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
  have h5 : 0 ≤ τ ^ 2 * Λ := by positivity
  nlinarith

/-- Expansion of `L_*` for thick slabs. -/
theorem Lstar_thick :
    ∃ C K : ℝ, 0 < K ∧ ∀ τs τtr : ℝ, K ≤ τtr → τtr ≤ 2 * τs →
      |Lstar τs τtr - 4 / (3 * τtr + 9 / 2)| ≤ C / τtr ^ 3 := by
  refine ⟨46, 2, by norm_num, fun x y hy hxy => ?_⟩
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  set l := Lfun x
  set b := 8 / (6 * x + 9) with hb
  have hb0 : 0 < b := by positivity
  have hbe : b * (3 / 4 * x + 9 / 8) = 1 := by
    rw [hb]
    field_simp
    ring
  have h1 : b ≤ l := le_Lfun hx0
  have h2 : l - b ≤ 16 / (5 * x ^ 3) := by
    have h3 := Lfun_le hx0
    have h4 : 4 / (3 * x) - 2 / x ^ 2 - b = -(6 / (x ^ 2 * (2 * x + 3))) := by
      rw [hb]
      field_simp
      ring
    have h5 : 0 ≤ 6 / (x ^ 2 * (2 * x + 3)) := by positivity
    linarith
  have hl : 3 / 4 * x * l < 1 := mul_Lfun_lt_one hx0.le
  -- both denominators
  have d1 : 3 / 4 * y * b ≤ 1 - 3 / 4 * (x - y) * l := by
    have : y * b ≤ y * l := mul_le_mul_of_nonneg_left h1 hy0.le
    nlinarith
  have d2 : 1 - 3 / 4 * (x - y) * b = (3 / 4 * y + 9 / 8) * b := by linear_combination -hbe
  have d3 : 3 / 4 * y * b ≤ 1 - 3 / 4 * (x - y) * b := by
    rw [d2]
    nlinarith
  have p : 0 < 3 / 4 * y * b := by positivity
  have e : Lstar x y - 4 / (3 * y + 9 / 2) =
      (l - b) / ((1 - 3 / 4 * (x - y) * l) * (1 - 3 / 4 * (x - y) * b)) := by
    have e1 : 4 / (3 * y + 9 / 2) = b / (1 - 3 / 4 * (x - y) * b) := by
      rw [d2]
      field_simp
      ring
    rw [e1, Lstar, div_sub_div _ _ (p.trans_le d1).ne' (p.trans_le d3).ne']
    congr 1
    ring
  rw [e, abs_of_nonneg (div_nonneg (sub_nonneg.2 h1)
    (mul_nonneg (p.le.trans d1) (p.le.trans d3)))]
  have h6 : (l - b) / ((1 - 3 / 4 * (x - y) * l) * (1 - 3 / 4 * (x - y) * b)) ≤
      16 / (5 * x ^ 3) / ((3 / 4 * y * b) * (3 / 4 * y * b)) :=
    div_le_div₀ (by positivity) h2 (by positivity) (mul_le_mul d1 d3 p.le (p.le.trans d1))
  refine h6.trans ?_
  -- `1/b ≤ 2x`
  have h7 : 1 ≤ 2 * x * b := by nlinarith
  have h8 : 16 / (5 * x ^ 3) / ((3 / 4 * y * b) * (3 / 4 * y * b)) =
      256 / 45 / (x ^ 3 * y ^ 2 * b ^ 2) := by
    field_simp
    norm_num
  rw [h8, div_le_div_iff₀ (by positivity) (by positivity)]
  have h9 : 1 ≤ (2 * x * b) ^ 2 := one_le_pow₀ h7
  have h10 : x * y ^ 2 ≤ 4 * (x ^ 3 * y ^ 2 * b ^ 2) := by
    have := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ x * y ^ 2)
    nlinarith
  have h11 : y ^ 3 ≤ 2 * (x * y ^ 2) := by
    have := mul_le_mul_of_nonneg_right hxy (by positivity : 0 ≤ y ^ 2)
    nlinarith
  nlinarith

end RadiativeBounds
