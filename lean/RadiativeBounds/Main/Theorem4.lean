-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Analysis.LFunction
public import RadiativeBounds.Main.ResistanceMeasurable
public import RadiativeBounds.Main.Theorem1

/-!
# Theorem 4: the non-gray spatial-spectral law
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-! ### Convexity -/

/-- The reciprocal is convex on the positive numbers. -/
private theorem one_div_combo_le {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 1 / (a * x + b * y) ≤ a * (1 / x) + b * (1 / y) := by
  have h1 : 0 < a * x + b * y := by positivity
  have h2 : a * (1 / x) + b * (1 / y) = (a * y + b * x) / (x * y) := by
    field_simp
  rw [h2, div_le_div_iff₀ h1 (by positivity)]
  have h3 : (a * y + b * x) * (a * x + b * y) - 1 * (x * y) = a * b * (x - y) ^ 2 := by
    have : b = 1 - a := by linarith
    subst this
    ring
  have h4 : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

/-- The reciprocal is strictly convex on the positive numbers. -/
private theorem one_div_combo_lt {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    1 / (a * x + b * y) < a * (1 / x) + b * (1 / y) := by
  have h1 : 0 < a * x + b * y := by positivity
  have h2 : a * (1 / x) + b * (1 / y) = (a * y + b * x) / (x * y) := by
    field_simp
  rw [h2, div_lt_div_iff₀ h1 (by positivity)]
  have h3 : (a * y + b * x) * (a * x + b * y) - 1 * (x * y) = a * b * (x - y) ^ 2 := by
    have : b = 1 - a := by linarith
    subst this
    ring
  have h5 : 0 < (x - y) ^ 2 := by
    have := sub_ne_zero.2 hxy
    positivity
  have h4 : 0 < a * b * (x - y) ^ 2 := by positivity
  linarith

/-- The function `p/(q x + r)` is convex on `[0, ∞)` for positive constants. -/
theorem convexOn_const_div_linear {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ConvexOn ℝ (Ici 0) fun x : ℝ => p / (q * x + r) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  rw [mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have h := one_div_combo_le ha hb hab (by positivity : 0 < q * x + r)
    (by positivity : 0 < q * y + r)
  have h1 : a * (q * x + r) + b * (q * y + r) = q * (a * x + b * y) + r := by
    linear_combination r * hab
  rw [h1] at h
  have h2 := mul_le_mul_of_nonneg_left h hp.le
  calc p / (q * (a * x + b * y) + r) = p * (1 / (q * (a * x + b * y) + r)) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

theorem continuousOn_const_div_linear {p q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    ContinuousOn (fun x : ℝ => p / (q * x + r)) (Ici 0) := by
  refine continuousOn_const.div (by fun_prop) fun x hx => ?_
  rw [mem_Ici] at hx
  positivity

/-- `t²/(2t + x)` is continuous on `[0, 1]` for `x ≥ 0`, with the value `0` at `t = x = 0`. -/
private theorem continuousOn_Lfun_integrand_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun t : ℝ => t ^ 2 / (2 * t + x)) (Icc 0 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · have h : (fun t : ℝ => t ^ 2 / (2 * t + 0)) = fun t => 1 / 2 * t := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
        ring
    rw [h]
    fun_prop
  · have h := continuousOn_Lfun_integrand hx
    rwa [uIcc_of_le zero_le_one] at h

private theorem Lfun_eq_integral_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Lfun x = 4 * ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) := by
  have h := integral_sq_div_eq_Lfun hx
  have h1 : ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * |t| + x) = ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [abs_of_nonneg ht.1]
  rw [← h1, h]
  ring

private theorem intervalIntegrable_Lfun_integrand {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => t ^ 2 / (2 * t + x)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_Lfun_integrand_nonneg hx

/-- `L` is strictly convex and strictly decreasing on `[0, ∞)`. -/
theorem Lfun_convex : StrictConvexOn ℝ (Ici 0) Lfun ∧ StrictAntiOn Lfun (Ici 0) := by
  constructor
  · refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    rw [mem_Ici] at hx hy
    simp only [smul_eq_mul]
    have hz : 0 ≤ a * x + b * y := by positivity
    have hstep : ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + (a * x + b * y)) <
        ∫ t in (0 : ℝ)..1, (a * (t ^ 2 / (2 * t + x)) + b * (t ^ 2 / (2 * t + y))) := by
      have hsum : ∀ t : ℝ, a * (2 * t + x) + b * (2 * t + y) = 2 * t + (a * x + b * y) :=
        fun t => by linear_combination 2 * t * hab
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        (continuousOn_Lfun_integrand_nonneg hz)
        ((continuousOn_const.mul (continuousOn_Lfun_integrand_nonneg hx)).add
          (continuousOn_const.mul (continuousOn_Lfun_integrand_nonneg hy)))
        (fun t ht => ?_) ⟨1, by simp, ?_⟩
      · have h0 := ht.1
        have h := one_div_combo_le ha hb hab (by positivity : 0 < 2 * t + x)
          (by positivity : 0 < 2 * t + y)
        rw [hsum] at h
        have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg t)
        calc t ^ 2 / (2 * t + (a * x + b * y)) = t ^ 2 * (1 / (2 * t + (a * x + b * y))) := by ring
          _ ≤ _ := h2
          _ = _ := by ring
      · have h := one_div_combo_lt ha hb hab (by positivity : 0 < 2 * 1 + x)
          (by positivity : 0 < 2 * 1 + y) (fun h => hxy (by linarith))
        rw [hsum] at h
        simpa using h
    rw [intervalIntegral.integral_add ((intervalIntegrable_Lfun_integrand hx).const_mul a)
      ((intervalIntegrable_Lfun_integrand hy).const_mul b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hstep
    rw [Lfun_eq_integral_nonneg hz, Lfun_eq_integral_nonneg hx, Lfun_eq_integral_nonneg hy]
    linarith
  · intro x hx y hy hxy
    rw [mem_Ici] at hx hy
    rw [Lfun_eq_integral_nonneg hx, Lfun_eq_integral_nonneg hy]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (continuousOn_Lfun_integrand_nonneg hy) (continuousOn_Lfun_integrand_nonneg hx)
      (fun t ht => ?_) ⟨1, by simp, ?_⟩
    · have h0 := ht.1
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    · exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- `L` is continuous on `[0, ∞)`; it has the Lipschitz constant `1` there. -/
theorem continuousOn_Lfun : ContinuousOn Lfun (Ici 0) := by
  have key : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), x ≤ y → |Lfun x - Lfun y| ≤ y - x := by
    intro x hx y hy hxy
    have h1 : Lfun y ≤ Lfun x := Lfun_convex.2.antitoneOn hx hy hxy
    rw [mem_Ici] at hx hy
    rw [abs_of_nonneg (sub_nonneg.2 h1), Lfun_eq_integral_nonneg hx, Lfun_eq_integral_nonneg hy]
    have h2 : ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) ≤
        ∫ t in (0 : ℝ)..1, (t ^ 2 / (2 * t + y) + (y - x) / 4) := by
      refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_Lfun_integrand hx)
        ((intervalIntegrable_Lfun_integrand hy).add intervalIntegrable_const) fun t ht => ?_
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0]
        have : 0 ≤ (y - x) / 4 := by linarith
        simpa using this
      · have hx' : 0 < 2 * t + x := by positivity
        have hy' : 0 < 2 * t + y := by positivity
        have h3 : t ^ 2 / (2 * t + x) - t ^ 2 / (2 * t + y) =
            t ^ 2 * (y - x) / ((2 * t + x) * (2 * t + y)) := by
          field_simp
          ring
        have h4 : t ^ 2 * (y - x) / ((2 * t + x) * (2 * t + y)) ≤ (y - x) / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h5 : 4 * t ^ 2 ≤ (2 * t + x) * (2 * t + y) := by
            nlinarith [mul_nonneg hx hy, mul_nonneg h0.le hx, mul_nonneg h0.le hy]
          nlinarith [mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hxy)]
        linarith
    rw [intervalIntegral.integral_add (intervalIntegrable_Lfun_integrand hy)
      intervalIntegrable_const, intervalIntegral.integral_const] at h2
    simp only [sub_zero, one_smul] at h2
    linarith
  have hL : LipschitzOnWith 1 Lfun (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
      exact key x hx y hy h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact key y hy x hx h
  exact hL.continuousOn

theorem measurable_Lfun : Measurable Lfun := by
  unfold Lfun
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem measurable_Lstar : Measurable (Function.uncurry Lstar) := by
  unfold Lstar Function.uncurry
  have h : Measurable fun q : ℝ × ℝ => Lfun q.1 := measurable_Lfun.comp measurable_fst
  exact h.div (measurable_const.sub ((measurable_const.mul
    (measurable_fst.sub measurable_snd)).mul h))

/-! ### The spectral probability measure -/

variable {D : Slab} (S : SpectralSlab D)

namespace SpectralSlab

/-- The spectral probability measure `w(ν) dν` on `(0, ∞)`. -/
def weightMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ν => ENNReal.ofReal (S.w ν)

theorem integrable_w : Integrable S.w (volume.restrict (Ioi 0)) := by
  by_contra h
  have h1 := S.w_normalized
  rw [integral_undef h] at h1
  exact zero_ne_one h1

instance : IsProbabilityMeasure S.weightMeasure := by
  refine ⟨?_⟩
  rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal S.integrable_w (Eventually.of_forall S.w_nonneg),
    S.w_normalized, ENNReal.ofReal_one]

theorem ae_weight {p : ℝ → Prop} (h : ∀ᵐ ν ∂volume.restrict (Ioi 0), p ν) :
    ∀ᵐ ν ∂S.weightMeasure, p ν :=
  (withDensity_absolutelyContinuous _ _).ae_le h

theorem integral_weight (f : ℝ → ℝ) :
    ∫ ν, f ν ∂S.weightMeasure = ∫ ν in Ioi 0, S.w ν * f ν := by
  rw [weightMeasure, integral_withDensity_eq_integral_toReal_smul S.measurable_w.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (S.w_nonneg _), smul_eq_mul]

theorem integrable_weight_iff {f : ℝ → ℝ} :
    Integrable f S.weightMeasure ↔ IntegrableOn (fun ν => S.w ν * f ν) (Ioi 0) := by
  rw [weightMeasure, integrable_withDensity_iff_integrable_smul' S.measurable_w.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (S.w_nonneg _), smul_eq_mul]
  rfl

theorem lintegral_weight {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ν, f ν ∂S.weightMeasure = ∫⁻ ν in Ioi 0, ENNReal.ofReal (S.w ν) * f ν := by
  rw [weightMeasure, lintegral_withDensity_eq_lintegral_mul _ S.measurable_w.ennreal_ofReal hf]
  rfl

theorem Abol_eq : S.Abol = ∫ ν, S.A ν ∂S.weightMeasure := (S.integral_weight _).symm

theorem Tbol_eq : S.Tbol = ∫ ν, S.T ν ∂S.weightMeasure := (S.integral_weight _).symm

theorem tauP_eq : S.tauP = ∫⁻ ν, ENNReal.ofReal (D.tau (S.M ν)) ∂S.weightMeasure :=
  (S.lintegral_weight S.measurable_tau.ennreal_ofReal).symm

theorem tauPtr_eq : S.tauPtr = ∫⁻ ν, ENNReal.ofReal (D.tauTr (S.M ν)) ∂S.weightMeasure :=
  (S.lintegral_weight S.measurable_tauTr.ennreal_ofReal).symm

theorem measurable_ofReal_tauH_inv :
    Measurable fun ν => (ENNReal.ofReal (D.tauH (S.M ν)))⁻¹ :=
  S.measurable_tauH.ennreal_ofReal.inv

theorem measurable_tauH_inv : Measurable fun ν => (D.tauH (S.M ν))⁻¹ := S.measurable_tauH.inv

theorem tauRH_eq :
    S.tauRH = (∫⁻ ν, (ENNReal.ofReal (D.tauH (S.M ν)))⁻¹ ∂S.weightMeasure)⁻¹ := by
  rw [S.lintegral_weight S.measurable_ofReal_tauH_inv]
  rfl

/-- A measurable function with values in `[0, 1]` is integrable. -/
theorem integrable_of_mem_unit {f : ℝ → ℝ} (hf : AEStronglyMeasurable f S.weightMeasure)
    (h : ∀ᵐ ν ∂S.weightMeasure, 0 ≤ f ν ∧ f ν ≤ 1) : Integrable f S.weightMeasure := by
  refine (integrable_const (1 : ℝ)).mono' hf ?_
  filter_upwards [h] with ν hν
  rw [Real.norm_eq_abs, abs_of_nonneg hν.1]
  exact hν.2

/-- The bounds of Theorem 1 at almost every frequency. -/
theorem ae_reflectance_bounds : ∀ᵐ ν ∂S.weightMeasure, (0 ≤ S.A ν ∧ S.A ν ≤ 1) ∧
    4 / (3 * D.tauTr (S.M ν) + 9 / 2) ≤ 1 - S.A ν ∧
      Lstar (D.tauStar (S.M ν)) (D.tauTr (S.M ν)) ≤ 1 - S.A ν := by
  filter_upwards [S.ae_weight S.solution] with ν hν
  obtain ⟨I, DI, I0, IL, hI, -, hA⟩ := hν
  obtain ⟨h1, h2, h3⟩ := slab_flux_bounds D (S.M ν) hI
  rw [hA]
  exact ⟨⟨h1, by linarith⟩, theorem1_part1 D (S.M ν) hI, (theorem1_part2 D (S.M ν) hI).2⟩

theorem integrable_A : Integrable S.A S.weightMeasure :=
  S.integrable_of_mem_unit (S.aemeasurable_A.mono_ac
    (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
    (S.ae_reflectance_bounds.mono fun _ h => h.1)

theorem one_sub_Abol : 1 - S.Abol = ∫ ν, (1 - S.A ν) ∂S.weightMeasure := by
  rw [integral_sub (integrable_const 1) S.integrable_A, S.Abol_eq]
  simp

theorem Abol_le_one : S.Abol ≤ 1 := by
  have h : 0 ≤ ∫ ν, (1 - S.A ν) ∂S.weightMeasure :=
    integral_nonneg_of_ae (S.ae_reflectance_bounds.mono fun ν h => sub_nonneg.2 h.1.2)
  rw [← S.one_sub_Abol] at h
  linarith

end SpectralSlab

private theorem tau_nonneg_of_medium (D : Slab) (M : Medium SlabPos) : 0 ≤ D.tau M :=
  intervalIntegral.integral_nonneg D.L_pos.le fun _ _ => integral_nonneg fun _ => M.χ_nonneg _

private theorem tauTr_nonneg_of_medium (D : Slab) (M : Medium SlabPos) : 0 ≤ D.tauTr M :=
  intervalIntegral.integral_nonneg D.L_pos.le fun _ _ => integral_nonneg fun _ => M.χtr_nonneg _

private theorem tauStar_nonneg_of_medium (D : Slab) (M : Medium SlabPos) : 0 ≤ D.tauStar M :=
  (tau_nonneg_of_medium D M).trans (tau_le_tauStar D M).1

private theorem conductance_mem_unit {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 4 / (3 * x + 4) ∧ 4 / (3 * x + 4) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

/-- **Theorem 4, measurability of `ν ↦ τ_tr^eff(ν)`,** and of the other depths, for a
frequency-dependent medium as in `SpectralSlab`: its three coefficients are jointly measurable in
frequency and position. -/
theorem theorem4_measurable :
    Measurable (fun ν => D.tauEff (S.M ν)) ∧ Measurable (fun ν => D.tau (S.M ν)) ∧
      Measurable (fun ν => D.tauTr (S.M ν)) ∧ Measurable (fun ν => D.tauStar (S.M ν)) ∧
      Measurable fun ν => D.tauH (S.M ν) :=
  ⟨S.measurable_tauEff, S.measurable_tau, S.measurable_tauTr, S.measurable_tauStar,
    S.measurable_tauH⟩

/-- **Theorem 4 (1), lower half of the frequency-integrated sandwich.** For every frequency-dependent
slab as in `SpectralSlab` (coherent scattering, jointly measurable coefficients, a normalized
measurable weight `w ≥ 0`, admissible solutions for almost every frequency, measurable `T` and `A`),
`1 - A_bol` is at least the weighted integral of `L_*(τ_*(ν), τ_tr(ν))`. The integrand is
integrable. -/
theorem theorem4_part1_lower :
    IntegrableOn (fun ν => S.w ν * Lstar (D.tauStar (S.M ν)) (D.tauTr (S.M ν))) (Ioi 0) ∧
      ∫ ν in Ioi 0, S.w ν * Lstar (D.tauStar (S.M ν)) (D.tauTr (S.M ν)) ≤ 1 - S.Abol := by
  have hm : Measurable fun ν => Lstar (D.tauStar (S.M ν)) (D.tauTr (S.M ν)) :=
    measurable_Lstar.comp (S.measurable_tauStar.prodMk S.measurable_tauTr)
  have hi : Integrable (fun ν => Lstar (D.tauStar (S.M ν)) (D.tauTr (S.M ν))) S.weightMeasure := by
    refine S.integrable_of_mem_unit hm.aestronglyMeasurable ?_
    filter_upwards [S.ae_reflectance_bounds] with ν hν
    have h1 := tauStar_nonneg_of_medium D (S.M ν)
    exact ⟨div_nonneg (Lfun_nonneg h1)
      (Lstar_denominator_pos h1 (tauTr_nonneg_of_medium D (S.M ν))).le, by linarith [hν.2.2, hν.1.1]⟩
  refine ⟨S.integrable_weight_iff.1 hi, ?_⟩
  rw [← S.integral_weight, S.one_sub_Abol]
  exact integral_mono_ae hi ((integrable_const 1).sub S.integrable_A)
    (S.ae_reflectance_bounds.mono fun _ h => h.2.2)

/-- **Theorem 4 (1), upper half.** For a frequency-dependent slab as in `SpectralSlab` that is
conservative for almost every frequency, `T_bol` is at most the weighted integral of
`4/(3 τ_tr^eff(ν) + 4)`. The integrand is integrable. -/
theorem theorem4_part1_upper (hc : ∀ᵐ ν ∂volume.restrict (Ioi 0), (S.M ν).Conservative) :
    IntegrableOn (fun ν => S.w ν * (4 / (3 * D.tauEff (S.M ν) + 4))) (Ioi 0) ∧
      S.Tbol ≤ ∫ ν in Ioi 0, S.w ν * (4 / (3 * D.tauEff (S.M ν) + 4)) := by
  have hm : Measurable fun ν => 4 / (3 * D.tauEff (S.M ν) + 4) :=
    measurable_const.div ((S.measurable_tauEff.const_mul 3).add_const 4)
  have hunit : ∀ ν, 0 ≤ 4 / (3 * D.tauEff (S.M ν) + 4) ∧ 4 / (3 * D.tauEff (S.M ν) + 4) ≤ 1 :=
    fun ν =>
      have h := tauH_le_tauEff_le_tauTr D (S.M ν)
      conductance_mem_unit (h.1.trans h.2.1)
  have hi : Integrable (fun ν => 4 / (3 * D.tauEff (S.M ν) + 4)) S.weightMeasure :=
    S.integrable_of_mem_unit hm.aestronglyMeasurable (Eventually.of_forall hunit)
  refine ⟨S.integrable_weight_iff.1 hi, ?_⟩
  have hT : ∀ᵐ ν ∂S.weightMeasure, 0 ≤ S.T ν ∧ S.T ν ≤ 4 / (3 * D.tauEff (S.M ν) + 4) := by
    filter_upwards [S.ae_weight S.solution, S.ae_weight hc] with ν hν hcν
    obtain ⟨I, DI, I0, IL, hI, hTν, -⟩ := hν
    rw [hTν]
    exact ⟨(slab_flux_bounds D (S.M ν) hI).2.1, (theorem1_part3 D (S.M ν) hcν hI).1⟩
  rw [← S.integral_weight, S.Tbol_eq]
  exact integral_mono_of_nonneg (hT.mono fun _ h => h.1) hi (hT.mono fun _ h => h.2)

/-- Jensen's inequality for a convex function of a depth with finite mean. -/
private theorem jensen_depth {τ : ℝ → ℝ} (hτ : Measurable τ) (h0 : ∀ ν, 0 ≤ τ ν)
    (hfin : ∫⁻ ν, ENNReal.ofReal (τ ν) ∂S.weightMeasure ≠ ⊤) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) (hfc : ContinuousOn f (Ici 0)) (hfm : Measurable f)
    (hf1 : ∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ 1) :
    f (∫⁻ ν, ENNReal.ofReal (τ ν) ∂S.weightMeasure).toReal ≤ ∫ ν, f (τ ν) ∂S.weightMeasure := by
  have hi : Integrable τ S.weightMeasure := by
    refine ⟨hτ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    exact hfin.lt_top
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hτ.aestronglyMeasurable]
  exact hf.map_integral_le hfc isClosed_Ici (Eventually.of_forall h0) hi
    (S.integrable_of_mem_unit (hfm.comp hτ).aestronglyMeasurable
      (Eventually.of_forall fun ν => hf1 _ (h0 ν)))

private theorem Lfun_le_one {x : ℝ} (hx : 0 ≤ x) : Lfun x ≤ 1 := by
  rw [← Lfun_zero]
  exact Lfun_convex.2.antitoneOn (mem_Ici.2 le_rfl) hx hx

/-- **Theorem 4 (2), Planck-type floors.** For every frequency-dependent slab as in `SpectralSlab`:
`1 - A_bol ≥ 4/(3 τ_{P,tr} + 9/2)`, and `1 - A_bol ≥ L(τ_P)` if the scattering is isotropic for almost
every frequency. The floors are `0` when the mean depth is infinite. -/
theorem theorem4_part2_planck :
    P1Top S.tauPtr ≤ 1 - S.Abol ∧
      ((∀ᵐ ν ∂volume.restrict (Ioi 0), (S.M ν).IsotropicScattering) → LfunTop S.tauP ≤ 1 - S.Abol) := by
  have hA := S.Abol_le_one
  have hiA : Integrable (fun ν => 1 - S.A ν) S.weightMeasure :=
    (integrable_const 1).sub S.integrable_A
  constructor
  · unfold P1Top
    split_ifs with h
    · linarith
    rw [S.tauPtr_eq] at h ⊢
    have hunit : ∀ x : ℝ, 0 ≤ x → 0 ≤ 4 / (3 * x + 9 / 2) ∧ 4 / (3 * x + 9 / 2) ≤ 1 := by
      intro x hx
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith
    refine (jensen_depth S S.measurable_tauTr (fun ν => tauTr_nonneg_of_medium D (S.M ν)) h
      (convexOn_const_div_linear four_pos three_pos (by norm_num))
      (continuousOn_const_div_linear three_pos (by norm_num)) (by fun_prop) hunit).trans ?_
    rw [S.one_sub_Abol]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ν =>
      (hunit _ (tauTr_nonneg_of_medium D (S.M ν))).1) hiA
      (S.ae_reflectance_bounds.mono fun _ h => h.2.1)
  · intro hiso
    unfold LfunTop
    split_ifs with h
    · linarith
    rw [S.tauP_eq] at h ⊢
    refine (jensen_depth S S.measurable_tau (fun ν => tau_nonneg_of_medium D (S.M ν)) h
      Lfun_convex.1.convexOn continuousOn_Lfun measurable_Lfun
      fun x hx => ⟨Lfun_nonneg hx, Lfun_le_one hx⟩).trans ?_
    rw [S.one_sub_Abol]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ν =>
      Lfun_nonneg (tau_nonneg_of_medium D (S.M ν))) hiA ?_
    filter_upwards [S.ae_reflectance_bounds, S.ae_weight hiso] with ν hν hisoν
    have h1 : D.tauStar (S.M ν) = D.tau (S.M ν) :=
      (tau_le_tauStar D (S.M ν)).2 fun k x => (hisoν (2 * k + 3) (by omega) x).ge
    have h2 : D.tauTr (S.M ν) = D.tau (S.M ν) := by
      unfold Slab.tauTr Slab.tau
      congr 1
      funext x
      rw [Medium.χtr, hisoν 1 le_rfl x, mul_zero, sub_zero, mul_one]
    have h3 := hν.2.2
    rw [h1, h2, Lstar, sub_self, mul_zero, zero_mul, sub_zero, div_one] at h3
    exact h3

private theorem tauH_nonneg_of_medium (D : Slab) (M : Medium SlabPos) : 0 ≤ D.tauH M :=
  (tauH_le_tauEff_le_tauTr D M).1

/-- The spectral mean of `1/τ_{tr,H}` is positive. -/
private theorem lintegral_inv_tauH_ne_zero :
    ∫⁻ ν, (ENNReal.ofReal (D.tauH (S.M ν)))⁻¹ ∂S.weightMeasure ≠ 0 := by
  intro h
  rw [lintegral_eq_zero_iff S.measurable_ofReal_tauH_inv] at h
  obtain ⟨ν, hν⟩ := h.exists
  exact ENNReal.ofReal_ne_top (ENNReal.inv_eq_zero.1 hν)

/-- **Theorem 4 (2), Rosseland-type ceiling.** For a frequency-dependent slab as in `SpectralSlab` that
is conservative for almost every frequency, `T_bol` is at most the weighted integral of
`4/(3 τ_{tr,H}(ν) + 4)`, which is at most `4/(3 τ_{R,H} + 4) ≤ 1`. For `τ_{R,H} > 0` this is at most
`4/(3 τ_{R,H})`. -/
theorem theorem4_part2_rosseland (hc : ∀ᵐ ν ∂volume.restrict (Ioi 0), (S.M ν).Conservative) :
    S.Tbol ≤ ∫ ν in Ioi 0, S.w ν * (4 / (3 * D.tauH (S.M ν) + 4)) ∧
      ∫ ν in Ioi 0, S.w ν * (4 / (3 * D.tauH (S.M ν) + 4)) ≤ 4 / (3 * S.tauRH.toReal + 4) ∧
      4 / (3 * S.tauRH.toReal + 4) ≤ 1 ∧
      (0 < S.tauRH.toReal → 4 / (3 * S.tauRH.toReal + 4) ≤ 4 / (3 * S.tauRH.toReal)) := by
  have hm : Measurable fun ν => 4 / (3 * D.tauH (S.M ν) + 4) :=
    measurable_const.div ((S.measurable_tauH.const_mul 3).add_const 4)
  have hunit := fun ν => conductance_mem_unit (tauH_nonneg_of_medium D (S.M ν))
  have hi : Integrable (fun ν => 4 / (3 * D.tauH (S.M ν) + 4)) S.weightMeasure :=
    S.integrable_of_mem_unit hm.aestronglyMeasurable (Eventually.of_forall hunit)
  refine ⟨?_, ?_, (conductance_mem_unit ENNReal.toReal_nonneg).2, fun h => ?_⟩
  · have hT : ∀ᵐ ν ∂S.weightMeasure, 0 ≤ S.T ν ∧ S.T ν ≤ 4 / (3 * D.tauH (S.M ν) + 4) := by
      filter_upwards [S.ae_weight S.solution, S.ae_weight hc] with ν hν hcν
      obtain ⟨I, DI, I0, IL, hI, hTν, -⟩ := hν
      obtain ⟨h1, h2, -⟩ := theorem1_part3 D (S.M ν) hcν hI
      rw [hTν]
      exact ⟨(slab_flux_bounds D (S.M ν) hI).2.1, h1.trans h2⟩
    rw [← S.integral_weight, S.Tbol_eq]
    exact integral_mono_of_nonneg (hT.mono fun _ h => h.1) hi (hT.mono fun _ h => h.2)
  · rw [← S.integral_weight, S.tauRH_eq]
    set J := ∫⁻ ν, (ENNReal.ofReal (D.tauH (S.M ν)))⁻¹ ∂S.weightMeasure with hJ
    have hJ0 : J ≠ 0 := lintegral_inv_tauH_ne_zero S
    by_cases hJt : J = ⊤
    · rw [hJt, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_add, div_self four_ne_zero]
      refine (integral_mono hi (integrable_const 1) fun ν => (hunit ν).2).trans ?_
      simp
    -- the depth is positive almost everywhere, and its inverse is integrable
    have hpos : ∀ᵐ ν ∂S.weightMeasure, 0 < D.tauH (S.M ν) := by
      filter_upwards [ae_lt_top S.measurable_ofReal_tauH_inv hJt] with ν hν
      rwa [ENNReal.inv_lt_top, ENNReal.ofReal_pos] at hν
    have hJ' : J = ∫⁻ ν, ENNReal.ofReal (D.tauH (S.M ν))⁻¹ ∂S.weightMeasure :=
      lintegral_congr_ae (hpos.mono fun ν hν => (ENNReal.ofReal_inv_of_pos hν).symm)
    have hunit3 : ∀ y : ℝ, 0 ≤ y → 0 ≤ 3 / (4 * y + 3) ∧ 3 / (4 * y + 3) ≤ 1 := by
      intro y hy
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith
    have hjensen := jensen_depth S S.measurable_tauH_inv
      (fun ν => inv_nonneg.2 (tauH_nonneg_of_medium D (S.M ν))) (hJ' ▸ hJt)
      (convexOn_const_div_linear three_pos four_pos three_pos)
      (continuousOn_const_div_linear four_pos three_pos) (by fun_prop) hunit3
    rw [← hJ'] at hjensen
    have hj : 0 < J.toReal := ENNReal.toReal_pos hJ0 hJt
    have hm3 : Measurable fun ν => 3 / (4 * (D.tauH (S.M ν))⁻¹ + 3) :=
      measurable_const.div ((S.measurable_tauH_inv.const_mul 4).add_const 3)
    have hi3 : Integrable (fun ν => 3 / (4 * (D.tauH (S.M ν))⁻¹ + 3)) S.weightMeasure :=
      S.integrable_of_mem_unit hm3.aestronglyMeasurable (Eventually.of_forall fun ν =>
        hunit3 _ (inv_nonneg.2 (tauH_nonneg_of_medium D (S.M ν))))
    have h1 : ∫ ν, 4 / (3 * D.tauH (S.M ν) + 4) ∂S.weightMeasure =
        1 - ∫ ν, 3 / (4 * (D.tauH (S.M ν))⁻¹ + 3) ∂S.weightMeasure := by
      have h2 : ∫ ν, 4 / (3 * D.tauH (S.M ν) + 4) ∂S.weightMeasure =
          ∫ ν, (1 - 3 / (4 * (D.tauH (S.M ν))⁻¹ + 3)) ∂S.weightMeasure := by
        refine integral_congr_ae (hpos.mono fun ν hν => ?_)
        simp only
        field_simp
        ring
      rw [h2, integral_sub (integrable_const 1) hi3]
      simp
    have h3 : 4 / (3 * (J⁻¹).toReal + 4) = 1 - 3 / (4 * J.toReal + 3) := by
      rw [ENNReal.toReal_inv]
      field_simp
      ring
    rw [h1, h3]
    linarith
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- Cauchy-Schwarz for a depth and its inverse, for a probability measure, in `[0, ∞]`. -/
private theorem inv_lintegral_inv_le {τ : ℝ → ℝ} (hτ : Measurable τ) :
    (∫⁻ ν, (ENNReal.ofReal (τ ν))⁻¹ ∂S.weightMeasure)⁻¹ ≤
      ∫⁻ ν, ENNReal.ofReal (τ ν) ∂S.weightMeasure := by
  set J := ∫⁻ ν, (ENNReal.ofReal (τ ν))⁻¹ ∂S.weightMeasure with hJ
  set K := ∫⁻ ν, ENNReal.ofReal (τ ν) ∂S.weightMeasure with hK
  by_cases hJt : J = ⊤
  · rw [hJt, ENNReal.inv_top]
    exact zero_le
  by_cases hKt : K = ⊤
  · rw [hKt]
    exact le_top
  -- the inequality between the arithmetic and the geometric mean, integrated
  have key : ∀ c : ℝ, 0 < c → 2 * c ≤ c ^ 2 * K.toReal + J.toReal := by
    intro c hc
    have h1 : ∀ ν, ENNReal.ofReal (2 * c) ≤
        ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (τ ν) + (ENNReal.ofReal (τ ν))⁻¹ := by
      intro ν
      rcases le_or_gt (τ ν) 0 with h | h
      · rw [ENNReal.ofReal_of_nonpos h, ENNReal.inv_zero, add_top]
        exact le_top
      · rw [← ENNReal.ofReal_inv_of_pos h, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : c ^ 2 * τ ν + (τ ν)⁻¹ - 2 * c = (c * τ ν - 1) ^ 2 * (τ ν)⁻¹ := by
          field_simp
          ring
        have h3 : 0 ≤ (c * τ ν - 1) ^ 2 * (τ ν)⁻¹ := by positivity
        linarith
    have h2 := lintegral_mono (μ := S.weightMeasure) h1
    rw [lintegral_const, measure_univ, mul_one,
      lintegral_add_left (hτ.ennreal_ofReal.const_mul _), lintegral_const_mul _ hτ.ennreal_ofReal,
      ← hJ, ← hK] at h2
    have h3 := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt, hJt⟩)).1 h2
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt) hJt, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at h3
  have hj0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  have hk : 0 < K.toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
    have h1 := key (J.toReal + 1) (by positivity)
    rw [← h] at h1
    linarith
  have h1 := key (K.toReal)⁻¹ (by positivity)
  have h2 : (K.toReal)⁻¹ ^ 2 * K.toReal = (K.toReal)⁻¹ := by field_simp
  rw [h2] at h1
  have h3 : (K.toReal)⁻¹ ≤ J.toReal := by linarith
  rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_inv_of_pos hk]
  exact ENNReal.ofReal_le_of_le_toReal h3

/-- **Theorem 4 (2), order of the means.** For every frequency-dependent slab as in `SpectralSlab`,
`τ_{R,H} < ∞` and `τ_{R,H} ≤ τ_{P,tr}`. -/
theorem theorem4_part2_order : S.tauRH < ⊤ ∧ S.tauRH ≤ S.tauPtr := by
  rw [S.tauRH_eq, S.tauPtr_eq]
  refine ⟨ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (lintegral_inv_tauH_ne_zero S)), ?_⟩
  refine (inv_lintegral_inv_le S S.measurable_tauH).trans (lintegral_mono fun ν => ?_)
  have h := tauH_le_tauEff_le_tauTr D (S.M ν)
  exact ENNReal.ofReal_le_ofReal (h.2.1.trans h.2.2)

end RadiativeBounds
