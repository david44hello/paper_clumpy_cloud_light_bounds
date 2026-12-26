-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.ZonalDual

/-!
# The slope of the transmittance of thin slabs

For a conservative slab whose scattering operator acts on odd functions of `μ` with rank one,
`S h = κ P(μ) ∫₀¹ P h`, the transmittance is `1 - (1 - κ (∫₀¹ P)²) τ + o(τ)`. The lower bound comes
from the dual trial function `½ sgn μ`. The upper bound comes from the primal trial function
`½ + (T(z) - τ/2) σ(μ)`, where `T(z)` is the depth of the layer below `z` and `μ σ(μ)` is
`K/χ` applied to a continuous approximation of `-½ sgn μ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- Scattering acts on odd functions of `μ` with rank one: `S h = κ P(μ) ∫₀¹ P h` with
`P(t) = t Z(t)`. -/
def ZonalScatter (D : Slab) (M : Medium SlabPos) (κ : ℝ) (Z : ℝ → ℝ) : Prop :=
  ∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ t, |h t| ≤ C) → (∀ t, h (-t) = -h t) →
    ∀ᵐ q ∂(D.posMeasure.prod sphereProb), M.scatter (fun q => h (mu q.2)) q =
      κ * (∫ t in (0 : ℝ)..1, t * Z t * h t) * (mu q.2 * Z (mu q.2))

variable {D : Slab} {M : Medium SlabPos} {κ : ℝ} {Z : ℝ → ℝ}

/-- The collision energy of an odd function of `μ`. -/
theorem ZonalScatter.energy (hS : ZonalScatter D M κ Z) (hc : M.Conservative) (hZ : Continuous Z)
    (hZe : ∀ t, Z (-t) = Z t) {f : ℝ → ℝ} (hm : Measurable f) (hb : ∃ C, ∀ t, |f t| ≤ C)
    (hodd : ∀ t, f (-t) = -f t) :
    slabEnergy D M (fun q => f (mu q.2)) = D.tau M *
      ((∫ t in (0 : ℝ)..1, f t ^ 2) - κ * (∫ t in (0 : ℝ)..1, t * Z t * f t) ^ 2) := by
  set j := ∫ t in (0 : ℝ)..1, t * Z t * f t with hj
  have hi := intervalIntegrable_of_bounded hm hb
  have hi2 : ∀ a b, IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    intervalIntegrable_of_bounded (hm.pow_const 2) (bounded_sq hb)
  have hi3 : ∀ a b, IntervalIntegrable (fun t => κ * j * (t * Z t * f t)) volume a b := fun a b =>
    ((hi a b).continuousOn_mul (by fun_prop)).const_mul _
  have h1 : slabEnergy D M (fun q => f (mu q.2)) =
      ∫ q : SlabPos × S2, M.χ q.1 * (f (mu q.2) ^ 2 - κ * j * (mu q.2 * Z (mu q.2) * f (mu q.2)))
        ∂(D.posMeasure.prod sphereProb) := by
    refine integral_congr_ae ?_
    filter_upwards [hS f hm hb hodd] with q hq
    simp only [Medium.collision, hq, hc q.1, ← hj]
    ring
  rw [h1, integral_prod_mul M.χ
    (fun Ω => f (mu Ω) ^ 2 - κ * j * (mu Ω * Z (mu Ω) * f (mu Ω))), ← D.tau_eq]
  congr 1
  have h2 := integral_comp_mu_even (h := fun t => f t ^ 2 - κ * j * (t * Z t * f t))
    ((hi2 _ _).sub (hi3 _ _)) fun t => by simp only [hodd, hZe]; ring
  rw [h2, intervalIntegral.integral_sub (hi2 _ _) (hi3 _ _), intervalIntegral.integral_const_mul,
    ← hj]
  ring

/-- The lower bound from the trial function `½ sgn μ`. -/
theorem ZonalScatter.lower (hS : ZonalScatter D M κ Z) (hc : M.Conservative) (hZ : Continuous Z)
    (hZe : ∀ t, Z (-t) = Z t) {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}
    (hI : D.IsSolution M 1 0 I DI I0 IL) :
    1 - (1 - κ * (∫ t in (0 : ℝ)..1, t * Z t) ^ 2) * D.tau M ≤ 1 - fluxDown D.Lx D.Ly I0 := by
  set f : ℝ → ℝ := fun t => t / (2 * |t|) with hf
  have hm : Measurable f := measurable_id.div (by fun_prop)
  have hfa : ∀ t, |f t| ≤ 1 / 2 := fun t => by
    rw [hf]
    simp only
    rw [abs_div, abs_mul, abs_abs, abs_two]
    by_cases h0 : |t| = 0
    · simp [h0]
    · refine le_of_eq ?_
      field_simp
  have hb : ∃ C, ∀ t, |f t| ≤ C := ⟨_, hfa⟩
  have hodd : ∀ t, f (-t) = -f t := fun t => by
    simp only [hf, abs_neg]
    ring
  have hft : ∀ t, 0 ≤ t → t * f t = 1 / 2 * t := fun t ht => by
    simp only [hf, abs_of_nonneg ht]
    by_cases h0 : t = 0
    · simp [h0]
    · field_simp
  have h1 := zonal_dual_bound D hI hm hb hodd
  rw [hS.energy hc hZ hZe hm hb hodd] at h1
  have e1 : ∫ t in (0 : ℝ)..1, t * f t = 1 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun t => 1 / 2 * t) fun t ht => ?_,
      intervalIntegral.integral_const_mul, integral_id]
    · norm_num
    · rw [uIcc_of_le zero_le_one] at ht
      exact hft t ht.1
  have e2 : ∫ t in (0 : ℝ)..1, t * f t ^ 2 = 1 / 8 := by
    rw [intervalIntegral.integral_congr (g := fun t => 1 / 4 * t) fun t ht => ?_,
      intervalIntegral.integral_const_mul, integral_id]
    · norm_num
    · rw [uIcc_of_le zero_le_one] at ht
      have h2 := hft t ht.1
      simp only [hf, abs_of_nonneg ht.1]
      by_cases h0 : t = 0
      · simp [h0]
      · field_simp
        norm_num
  have e3 : ∫ t in (0 : ℝ)..1, t * Z t * f t = 1 / 2 * ∫ t in (0 : ℝ)..1, t * Z t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h2 := hft t ht.1
    linear_combination Z t * h2
  have e4 : ∫ t in (0 : ℝ)..1, f t ^ 2 ≤ 1 / 4 := by
    have h2 : ∫ t in (0 : ℝ)..1, f t ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_of_bounded (hm.pow_const 2) (bounded_sq hb) _ _)
        intervalIntegrable_const fun t _ => ?_
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (hfa t) 2
      linarith
    simpa using h2
  rw [e1, e2, e3] at h1
  have h3 := mul_le_mul_of_nonneg_left e4 (D.tau_nonneg M)
  nlinarith

/-- The collision energy of a function that is bounded by `w` over the slab. -/
theorem slabEnergy_le_of_bounded (D : Slab) (M : Medium SlabPos) {f : SlabPos × S2 → ℝ}
    (hf : MemLp f 2 D.phase) {w : ℝ} (hw : ∀ᵐ x ∂D.posMeasure, ∀ Ω, |f (x, Ω)| ≤ w) :
    slabEnergy D M f ≤ 2 * w ^ 2 * D.tau M := by
  have h1 : 2 * w ^ 2 * D.tau M =
      ∫ q : SlabPos × S2, 2 * w ^ 2 * M.χ q.1 ∂(D.posMeasure.prod sphereProb) := by
    rw [integral_const_mul, integral_fun_fst, D.tau_eq]
    simp
  have hf' : MemLp f 2 (D.posMeasure.prod sphereProb) := hf
  rw [h1]
  refine integral_mono_ae (hf'.integrable_mul_two (M.memLp_collision hf'))
    (((D.integrable_χ M).comp_fst sphereProb).const_mul _) ?_
  filter_upwards [Medium.ae_fst hw] with q hq
  have h2 : |M.scatter f q| ≤ w := by
    have h3 : ‖M.scatter f q‖ ≤ ∫ Ω' : S2, M.p q.1 ⟪(q.2 : E3), (Ω' : E3)⟫ * w ∂sphereProb := by
      refine norm_integral_le_of_norm_le (((M.isPhase q.1).integrable_inner q.2).mul_const w)
        (ae_of_all _ fun Ω' => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ((M.isPhase q.1).nonneg_inner q.2 Ω')]
      exact mul_le_mul_of_nonneg_left (hq Ω') ((M.isPhase q.1).nonneg_inner q.2 Ω')
    rwa [integral_mul_const, M.integral_p, one_mul] at h3
  have h4 := hq q.2
  have h5 : 0 ≤ w := (abs_nonneg _).trans h4
  obtain ⟨o0, o1⟩ := M.ω₀_mem q.1
  have h6 : |f q - M.ω₀ q.1 * M.scatter f q| ≤ 2 * w := by
    have h7 : |M.ω₀ q.1 * M.scatter f q| ≤ 1 * w := by
      rw [abs_mul, abs_of_nonneg o0]
      exact mul_le_mul o1 h2 (abs_nonneg _) zero_le_one
    have h8 := abs_sub (f q) (M.ω₀ q.1 * M.scatter f q)
    have h9 : |f q| ≤ w := h4
    linarith
  have h10 : f q * (f q - M.ω₀ q.1 * M.scatter f q) ≤ w * (2 * w) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h4 h6 (abs_nonneg _) h5
  have h11 := mul_le_mul_of_nonneg_left h10 (M.χ_nonneg q.1)
  simp only [Medium.collision]
  nlinarith

/-- If `K r = g` with `r` square integrable, then `⟨⟨r, K r⟩⟩` bounds the dual energy of `g`. -/
theorem dualEnergyOdd_of_collision (D : Slab) (M : Medium SlabPos) {r g : SlabPos × S2 → ℝ}
    (hr : MemLp r 2 D.phase) (hK : M.collision r =ᵐ[D.phase] g) :
    D.data.DualEnergyOdd M g (slabEnergy D M r) := by
  intro f hf _
  have h1 := D.valid.energy_nonneg M (hf.add (hr.const_smul (1 : ℝ)))
  rw [D.valid.energy_add_smul M hf hr] at h1
  have hf' : MemLp f 2 (D.posMeasure.prod sphereProb) := hf
  have hr' : MemLp r 2 (D.posMeasure.prod sphereProb) := hr
  have h2 : ∫ q, r q * M.collision f q ∂D.data.P = ∫ q, f q * g q ∂D.data.P := by
    have h3 := M.integral_collision_mul_comm hr' hf'
    have h4 : ∫ q, M.collision r q * f q ∂(D.posMeasure.prod sphereProb) =
        ∫ q, f q * g q ∂(D.posMeasure.prod sphereProb) := by
      refine integral_congr_ae ?_
      have hK' : M.collision r =ᵐ[D.posMeasure.prod sphereProb] g := hK
      filter_upwards [hK'] with q hq
      rw [hq, mul_comm]
    exact h3.trans h4
  rw [h2] at h1
  have h5 : D.data.energy M r = slabEnergy D M r := rfl
  rw [h5] at h1
  linarith

/-! ### A continuous approximation of the sign -/

/-- The continuous approximation `½ t/max(|t|, η)` of `½ sgn t`. -/
def halfSign (η t : ℝ) : ℝ := 1 / 2 * (t / max |t| η)

section HalfSign

variable {η : ℝ} (hη : 0 < η)
include hη

theorem max_abs_pos (t : ℝ) : 0 < max |t| η := lt_max_of_lt_right hη

theorem continuous_halfSign : Continuous (halfSign η) :=
  continuous_const.mul (continuous_id.div (continuous_abs.max continuous_const)
    fun t => (max_abs_pos hη t).ne')

theorem abs_halfSign_le (t : ℝ) : |halfSign η t| ≤ 1 / 2 := by
  have h := max_abs_pos hη t
  rw [halfSign, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_of_pos h]
  have := div_le_one_of_le₀ (le_max_left |t| η) h.le
  linarith

omit hη in
theorem halfSign_neg (t : ℝ) : halfSign η (-t) = -halfSign η t := by
  simp only [halfSign, abs_neg]
  ring

/-- The approximation error `½ - ½ t/max(t, η)` has a small integral. -/
theorem integral_half_sub_halfSign_le (hη1 : η ≤ 1) :
    ∫ t in (0 : ℝ)..1, (1 / 2 - halfSign η t) ≤ η / 2 := by
  have hc : Continuous fun t => 1 / 2 - halfSign η t :=
    continuous_const.sub (continuous_halfSign hη)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 η)
    (hc.intervalIntegrable η 1)]
  have h1 : ∫ t in η..1, (1 / 2 - halfSign η t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hη1] at ht
    have h2 : 0 < t := hη.trans_le ht.1
    simp only [halfSign, abs_of_pos h2, max_eq_left ht.1, div_self h2.ne']
    norm_num
  have h3 : ∫ t in (0 : ℝ)..η, (1 / 2 - halfSign η t) ≤ ∫ _ in (0 : ℝ)..η, (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on hη.le (hc.intervalIntegrable 0 η)
      intervalIntegrable_const fun t ht => ?_
    have h4 : 0 ≤ halfSign η t := by
      have h5 := ht.1
      have h6 := max_abs_pos hη t
      rw [halfSign]
      positivity
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h3
  rw [h1]
  linarith

end HalfSign

/-! ### The upper bound -/

/-- The upper bound from the primal trial function `½ + (T(z) - τ/2) σ(μ)`. -/
theorem ZonalScatter.upper (hS : ZonalScatter D M κ Z) (hc : M.Conservative) (hZ : Continuous Z)
    (hZe : ∀ t, Z (-t) = Z t) {B : ℝ} (hZb : ∀ t ∈ Icc (-1 : ℝ) 1, |Z t| ≤ B)
    (hu : ∀ y y' z, M.χ (y, z) = M.χ (y', z)) {I DI : SlabPos × S2 → ℝ}
    {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.IsSolution M 1 0 I DI I0 IL) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    1 - fluxDown D.Lx D.Ly I0 ≤ 1 - (1 - κ * (∫ t in (0 : ℝ)..1, t * Z t) ^ 2) * D.tau M
      + D.tau M * (2 * η + |κ| * B ^ 2 * η ^ 2)
      + (2 * D.tau M ^ 2 + 2 * D.tau M ^ 3) * (|κ| * B ^ 2 + 1 / η) ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hZb 0 (by norm_num))
  have hτ0 := D.tau_nonneg M
  set τ := D.tau M with hτ
  set p := ∫ t in (0 : ℝ)..1, t * Z t with hp
  set S := |κ| * B ^ 2 + 1 / η with hSdef
  -- the approximate sign and its scattered profile
  set ρ := halfSign η with hρ
  have hρc : Continuous ρ := continuous_halfSign hη
  have hρb : ∀ t, |ρ t| ≤ 1 / 2 := abs_halfSign_le hη
  have hρo : ∀ t, ρ (-t) = -ρ t := halfSign_neg
  set j := ∫ t in (0 : ℝ)..1, t * Z t * ρ t with hj
  set σ : ℝ → ℝ := fun t => κ * j * Z t - 1 / 2 / max |t| η with hσ
  have hσc : Continuous σ := (continuous_const.mul hZ).sub
    (continuous_const.div (continuous_abs.max continuous_const) fun t => (max_abs_pos hη t).ne')
  have hσe : ∀ t, σ (-t) = σ t := fun t => by simp only [hσ, hZe, abs_neg]
  have htσ : ∀ t, t * σ t = κ * j * (t * Z t) - ρ t := fun t => by
    simp only [hσ, hρ, halfSign]
    ring
  -- bounds for the integrals of the profile
  have hPb : ∀ t ∈ Icc (0 : ℝ) 1, |t * Z t| ≤ B := fun t ht => by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
      (hZb t ⟨by linarith [ht.1], ht.2⟩)
  have hjb : |j| ≤ B := by
    have h1 : ‖∫ t in (0 : ℝ)..1, t * Z t * ρ t‖ ≤ B * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have h2 := hPb t ⟨ht.1.le, ht.2⟩
      have h3 := hρb t
      calc |t * Z t| * |ρ t| ≤ B * 1 := mul_le_mul h2 (by linarith) (abs_nonneg _) hB0
        _ = B := mul_one B
    simpa using h1
  have hσb : ∀ t ∈ Icc (-1 : ℝ) 1, |σ t| ≤ S := fun t ht => by
    have h1 : |κ * j * Z t| ≤ |κ| * B ^ 2 := by
      rw [abs_mul, abs_mul, mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hjb (hZb t ht) (abs_nonneg _) hB0) (abs_nonneg _)
    have h2 : |1 / 2 / max |t| η| ≤ 1 / η := by
      rw [abs_div, abs_of_pos (max_abs_pos hη t), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact div_le_div₀ zero_le_one (by norm_num) hη (le_max_right _ _)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hd := integral_half_sub_halfSign_le hη hη1
  rw [← hρ] at hd
  have hiρ : IntervalIntegrable ρ volume 0 1 := hρc.intervalIntegrable 0 1
  have hρi : 1 / 2 - η / 2 ≤ ∫ t in (0 : ℝ)..1, ρ t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hiρ,
      intervalIntegral.integral_const] at hd
    simp only [sub_zero, smul_eq_mul, one_mul] at hd
    linarith
  have hρ2 : ∫ t in (0 : ℝ)..1, ρ t ^ 2 ≤ 1 / 4 := by
    have h2 : ∫ t in (0 : ℝ)..1, ρ t ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hρc.pow 2).intervalIntegrable 0 1) intervalIntegrable_const fun t _ => ?_
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (hρb t) 2
      linarith
    simpa using h2
  have hjp : |p / 2 - j| ≤ B * (η / 2) := by
    have h1 : p / 2 - j = ∫ t in (0 : ℝ)..1, t * Z t * (1 / 2 - ρ t) := by
      rw [hp, hj, ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    have h2 : |∫ t in (0 : ℝ)..1, t * Z t * (1 / 2 - ρ t)| ≤
        ∫ t in (0 : ℝ)..1, B * (1 / 2 - ρ t) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (f := fun t => t * Z t * (1 / 2 - ρ t))
        zero_le_one (ae_of_all _ fun t ht => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h3 : 0 ≤ 1 / 2 - ρ t := by linarith [(abs_le.1 (hρb t)).2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
      exact mul_le_mul_of_nonneg_right (hPb t ⟨ht.1.le, ht.2⟩) h3
    rw [h1]
    refine h2.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd hB0
  -- the vertical profile of the extinction
  set X : ℝ → ℝ := fun z => M.χ ((0, 0), z) with hX
  have hχX : ∀ x : SlabPos, M.χ x = X x.2 := fun x => hu x.1 (0, 0) x.2
  have hXm : Measurable X := M.measurable_χ.comp (measurable_const.prodMk measurable_id)
  have hX0 : ∀ z, 0 ≤ X z := fun z => M.χ_nonneg _
  have hXb : ∃ C, ∀ z, |X z| ≤ C := by
    obtain ⟨C, hC⟩ := M.χ_bounded
    exact ⟨C, fun z => by rw [abs_of_nonneg (hX0 z)]; exact hC _⟩
  have hXi := intervalIntegrable_of_bounded hXm hXb
  have hUL : ∫ z in (0 : ℝ)..D.L, X z = τ := by
    rw [hτ, Slab.tau, Slab.depth]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [hχX, integral_const, probReal_univ, one_smul]
  set U : ℝ → ℝ := fun z => ∫ s in (0 : ℝ)..z, X s with hU
  have hUb : ∀ z ∈ Icc 0 D.L, |U z - τ / 2| ≤ τ / 2 := fun z hz => by
    have h1 : 0 ≤ U z := intervalIntegral.integral_nonneg hz.1 fun s _ => hX0 s
    have h2 : U z ≤ τ := by
      rw [← hUL, ← intervalIntegral.integral_add_adjacent_intervals (hXi 0 z) (hXi z D.L)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hz.2 fun s _ => hX0 s)
    rw [abs_le]
    constructor <;> linarith
  -- the trial function
  have hmσ : Measurable fun Ω => σ (mu Ω) := hσc.measurable.comp measurable_cosine
  have hσS : ∃ C, ∀ Ω, |σ (mu Ω)| ≤ C := ⟨S, fun Ω => hσb _ (mu_mem_Icc Ω)⟩
  have w1 := D.H1_one.mul_dir (s := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  have w2 := (D.H1_primitive hXm hXb).mul_dir hmσ hσS
  have w3 := D.H1_one.mul_dir hmσ hσS
  rw [hUL] at w2
  have w4 := w2.add D.valid (w3.smul D.valid (-(τ / 2)))
  set v : SlabPos × S2 → ℝ := fun q => (U q.1.2 - τ / 2) * σ (mu q.2) with hv
  have hvL : MemLp v 2 D.phase := by
    have h1 : MemLp _ 2 D.phase := w4.memLp
    convert h1 using 1
    funext q
    simp only [hv, hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have w : D.data.W (fun q => 1 / 2 + (U q.1.2 - τ / 2) * σ (mu q.2))
      (fun q => X q.1.2 * (mu q.2 * σ (mu q.2))) (fun q => 1 / 2 - τ / 2 * σ (mu q.2))
      (fun q => 1 / 2 + τ / 2 * σ (mu q.2)) := by
    have w5 := (w1.smul D.valid (1 / 2)).add D.valid w4
    convert w5 using 1 <;> funext q <;>
      simp only [hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_zero_left,
        real_inner_smul_left, inner_vertDir] <;> ring
  -- its collision energy
  have hone : MemLp (fun _ : SlabPos × S2 => (1 : ℝ)) 2 (D.posMeasure.prod sphereProb) :=
    memLp_const 1
  have hK1 : ∀ q : SlabPos × S2, M.collision (fun _ => 1) q = 0 := fun q => by
    have h1 := M.scatter_const (fun _ => (1 : ℝ)) q
    rw [Medium.collision, h1, hc]
    ring
  have hE : D.data.energy M (fun q => 1 / 2 + (U q.1.2 - τ / 2) * σ (mu q.2)) =
      slabEnergy D M v := by
    have h1 := D.valid.energy_add_smul M hvL hone (1 / 2)
    have h2 : D.data.energy M (fun _ => 1) = 0 := by
      simp only [TransportData.energy, hK1, mul_zero, integral_zero]
    have h3 : ∫ q : SlabPos × S2, 1 * M.collision v q ∂D.data.P = 0 := by
      have h4 := M.integral_collision_mul_comm (m := D.posMeasure) hone hvL
      simp only [hK1, zero_mul, integral_zero] at h4
      exact h4
    rw [h2, h3] at h1
    have h5 : (v + (1 / 2 : ℝ) • fun _ => (1 : ℝ)) =
        fun q => 1 / 2 + (U q.1.2 - τ / 2) * σ (mu q.2) := by
      funext q
      simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h5] at h1
    rw [h1]
    simp only [mul_zero, add_zero]
    rfl
  have hEb : slabEnergy D M v ≤ 2 * (τ / 2 * S) ^ 2 * τ := by
    refine slabEnergy_le_of_bounded D M hvL ?_
    have h1 : ∀ᵐ x ∂D.posMeasure, x.2 ∈ Ioo 0 D.L :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with x hx Ω
    rw [hv]
    simp only
    rw [abs_mul]
    exact mul_le_mul (hUb _ (Ioo_subset_Icc_self hx)) (hσb _ (mu_mem_Icc Ω)) (abs_nonneg _)
      (by linarith)
  -- the dual energy of its derivative
  have hnm : Measurable fun t => -ρ t := hρc.measurable.neg
  have hnb : ∃ C, ∀ t, |-ρ t| ≤ C := ⟨1 / 2, fun t => by rw [abs_neg]; exact hρb t⟩
  have hno : ∀ t, -ρ (-t) = - -ρ t := fun t => by rw [hρo]
  have hnj : ∫ t in (0 : ℝ)..1, t * Z t * -ρ t = -j := by
    rw [hj, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hrL := memLp_phase_comp_mu D hnm hnb
  have hKr : M.collision (fun q => -ρ (mu q.2)) =ᵐ[D.phase]
      fun q => X q.1.2 * (mu q.2 * σ (mu q.2)) := by
    have h1 := hS _ hnm hnb hno
    rw [hnj] at h1
    have h2 : ∀ᵐ q ∂(D.posMeasure.prod sphereProb), M.collision (fun q => -ρ (mu q.2)) q =
        X q.1.2 * (mu q.2 * σ (mu q.2)) := by
      filter_upwards [h1] with q hq
      rw [Medium.collision, hq, hc, hχX, htσ]
      ring
    exact h2
  have hQ := dualEnergyOdd_of_collision D M hrL hKr
  have hQe : slabEnergy D M (fun q => -ρ (mu q.2)) =
      τ * ((∫ t in (0 : ℝ)..1, ρ t ^ 2) - κ * j ^ 2) := by
    have h1 := hS.energy hc hZ hZe hnm hnb hno
    simp only [hnj, neg_sq] at h1
    exact h1
  -- the boundary terms
  set G : ℝ → ℝ := fun t => (1 / 2 + τ / 2 * σ t) ^ 2 with hG
  have hGc : Continuous G := by fun_prop
  have hGi : ∫ t in (0 : ℝ)..1, t * G t ≤
      1 / 8 + τ / 2 * (κ * j * p - ∫ t in (0 : ℝ)..1, ρ t) + τ ^ 2 / 4 * S ^ 2 := by
    have h1 : ∫ t in (0 : ℝ)..1, (1 / 4 * t + τ / 2 * (κ * j * (t * Z t) - ρ t)
        + τ ^ 2 / 4 * S ^ 2) =
        1 / 8 + τ / 2 * (κ * j * p - ∫ t in (0 : ℝ)..1, ρ t) + τ ^ 2 / 4 * S ^ 2 := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          intervalIntegrable_const,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) hiρ,
        intervalIntegral.integral_const_mul, ← hp, integral_id, intervalIntegral.integral_const]
      norm_num
    rw [← h1]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have h2 : t * σ t ^ 2 ≤ S ^ 2 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (hσb t ⟨by linarith [ht.1], ht.2⟩) 2
      rw [sq_abs] at h3
      exact (mul_le_of_le_one_left (sq_nonneg _) ht.2).trans h3
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ τ ^ 2 / 4)
    rw [hG, ← htσ]
    simp only
    nlinarith
  have hb1 : D.data.half (fun q => (1 - (1 / 2 - τ / 2 * σ (mu q.2))) ^ 2) =
      ∫ t in (0 : ℝ)..1, t * G t := by
    rw [← half_comp_mu D (hGc.intervalIntegrable _ _)]
    congr 1
    funext q
    simp only [hG]
    ring
  have hb2 : D.data.half (fun q => (0 - (1 / 2 + τ / 2 * σ (mu q.2))) ^ 2) =
      ∫ t in (0 : ℝ)..1, t * G t := by
    rw [← half_comp_mu D (hGc.intervalIntegrable _ _)]
    congr 1
    funext q
    simp only [hG]
    ring
  have hpar : ∀ (q : (ℝ × ℝ) × S2), σ (mu (-q.2)) = σ (mu q.2) := fun q => by rw [mu_neg, hσe]
  have hmain := (D.data_solution_iff.2 hI).primal_bound D.valid w
    (ae_of_all _ fun q => by simp only [parity, mu_neg, hσe])
    (ae_of_all _ fun q => by simp only [parity, mu_neg, hσe])
    (ae_of_all _ fun q => by simp only [parity, mu_neg, hσe]) hQ
  rw [hE, hb1, hb2, hQe] at hmain
  have hmain' : 1 * (1 * (1 - fluxDown D.Lx D.Ly I0) / 4) + 1 * (0 * (0 - fluxUp D.Lx D.Ly IL) / 4) ≤
      slabEnergy D M v + τ * ((∫ t in (0 : ℝ)..1, ρ t ^ 2) - κ * j ^ 2)
        + 1 * (∫ t in (0 : ℝ)..1, t * G t) + 1 * (∫ t in (0 : ℝ)..1, t * G t) := hmain
  -- the algebra
  have hk : 4 * κ * (j * p - j ^ 2) ≤ κ * p ^ 2 + |κ| * B ^ 2 * η ^ 2 := by
    have h1 : (p / 2 - j) ^ 2 ≤ (B * (η / 2)) ^ 2 := by
      rw [← sq_abs (p / 2 - j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hjp 2
    have h2 : -(|κ| * (B * (η / 2)) ^ 2) ≤ κ * (p / 2 - j) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)
      have h4 := mul_le_mul_of_nonneg_right (neg_abs_le κ) (sq_nonneg (p / 2 - j))
      linarith
    nlinarith
  have k1 := mul_le_mul_of_nonneg_left hk hτ0
  have k2 := mul_le_mul_of_nonneg_left hρ2 hτ0
  have k3 := mul_le_mul_of_nonneg_left hρi hτ0
  nlinarith

/-- **The slope of the transmittance of thin slabs.** -/
theorem thin_slab_slope (κ : ℝ) {Z : ℝ → ℝ} (hZ : Continuous Z) (hZe : ∀ t, Z (-t) = Z t) {B : ℝ}
    (hZb : ∀ t ∈ Icc (-1 : ℝ) 1, |Z t| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Slab) (M : Medium SlabPos), M.Conservative →
      ZonalScatter D M κ Z → (∀ y y' z, M.χ (y, z) = M.χ (y', z)) → D.tau M < δ →
      ∀ I DI I0 IL, D.IsSolution M 1 0 I DI I0 IL →
        |fluxUp D.Lx D.Ly IL - (1 - (1 - κ * (∫ t in (0 : ℝ)..1, t * Z t) ^ 2) * D.tau M)| ≤
          ε * D.tau M := by
  set b := 2 + |κ| * B ^ 2 with hb
  have hb0 : 0 < b := by positivity
  set η := min 1 (ε / (2 * b)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : b * η ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * b) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hb0.le
    have h3 : b * (ε / (2 * b)) = ε / 2 := by field_simp
    linarith
  set S := |κ| * B ^ 2 + 1 / η with hS
  have hS0 : 0 < S := by positivity
  refine ⟨min 1 (ε / (8 * S ^ 2)), lt_min one_pos (by positivity), ?_⟩
  intro D M hc hZS hu hτ I DI I0 IL hI
  have hT : fluxUp D.Lx D.Ly IL = 1 - fluxDown D.Lx D.Ly I0 := by
    have := slab_flux_conservation D M hc hI
    linarith
  have h1 := hZS.lower hc hZ hZe hI
  have h2 := hZS.upper hc hZ hZe hZb hu hI hη0 hη1
  have hτ0 := D.tau_nonneg M
  set τ := D.tau M
  have hτ1 : τ ≤ 1 := hτ.le.trans (min_le_left _ _)
  have hτ2 : τ * (4 * S ^ 2) ≤ ε / 2 := by
    have h3 : τ ≤ ε / (8 * S ^ 2) := hτ.le.trans (min_le_right _ _)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 4 * S ^ 2)
    have h5 : ε / (8 * S ^ 2) * (4 * S ^ 2) = ε / 2 := by
      field_simp
      norm_num
    linarith
  have e1 : τ * (2 * η + |κ| * B ^ 2 * η ^ 2) ≤ τ * (ε / 2) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hη2) hτ0
    have h3 : η ^ 2 ≤ η := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ |κ| * B ^ 2)
    rw [hb]
    linarith
  have e2 : (2 * τ ^ 2 + 2 * τ ^ 3) * S ^ 2 ≤ τ * (ε / 2) := by
    have h3 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg S)
    have h5 := mul_le_mul_of_nonneg_left hτ2 hτ0
    nlinarith
  rw [hT, abs_le]
  constructor <;> nlinarith

/-! ### Phase functions with one odd moment -/

/-- The phase function `1 + b P_ℓ` with `ℓ` odd scatters odd functions of `μ` with rank one. -/
theorem zonalScatter_of_legendre (D : Slab) {M : Medium SlabPos} {l : ℕ} (hl : _root_.Odd l)
    {b : ℝ} {Z : ℝ → ℝ} (hp : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = 1 + b * (legendreP l).eval t)
    (hZ : ∀ t, (legendreP l).eval t = t * Z t) : ZonalScatter D M b Z := by
  intro h hm hb hodd
  refine ae_of_all _ fun q => ?_
  have hi := intervalIntegrable_of_bounded hm hb (-1) 1
  have hi2 : IntervalIntegrable (fun t => h t * (legendreP l).eval t) volume (-1) 1 :=
    hi.mul_continuousOn (legendreP l).continuous.continuousOn
  have h1 := funkHecke_legendreP l vertDir q.2 hi
  simp only [inner_vertDir] at h1
  have h2 : (1 / 2) * ∫ t in (-1 : ℝ)..1, h t * (legendreP l).eval t =
      ∫ t in (0 : ℝ)..1, t * Z t * h t := by
    rw [← integral_comp_mu hi2, integral_comp_mu_even hi2 fun t => ?_]
    · simp only [hZ, mul_comm]
    · rw [hodd, legendreP_eval_neg, hl.neg_one_pow]
      ring
  have i1 : Integrable (fun Ω => h (mu Ω)) sphereProb := integrable_comp_mu hi
  have i2 : Integrable (fun Ω : S2 => h (mu Ω) * (legendreP l).eval ⟪(Ω : E3), (q.2 : E3)⟫)
      sphereProb := by
    refine i1.mul_bdd (c := 1) ((legendreP l).continuous.comp
      (by fun_prop : Continuous fun Ω : S2 => ⟪(Ω : E3), (q.2 : E3)⟫)).aestronglyMeasurable
      (ae_of_all _ fun Ω => ?_)
    exact abs_legendreP_le_one l (inner_sphere_mem_Icc Ω q.2)
  have h3 : M.scatter (fun q => h (mu q.2)) q =
      ∫ Ω : S2, (h (mu Ω) + b * (h (mu Ω) * (legendreP l).eval ⟪(Ω : E3), (q.2 : E3)⟫))
        ∂sphereProb := by
    refine integral_congr_ae (ae_of_all _ fun Ω => ?_)
    simp only
    rw [hp _ _ (inner_sphere_mem_Icc q.2 Ω), real_inner_comm]
    ring
  rw [h3, integral_add i1 (i2.const_mul b), integral_const_mul, h1, h2,
    integral_comp_mu_odd hi hodd, hZ]
  ring

/-- Isotropic scattering annihilates odd functions of `μ`. -/
theorem zonalScatter_of_isotropic (D : Slab) {M : Medium SlabPos} (hiso : M.IsotropicScattering) :
    ZonalScatter D M 0 (fun _ => 1) := by
  intro h hm hb hodd
  have hL := memLp_phase_comp_mu D hm hb
  have h0 : ∀ x, ∀ᵐ Ω ∂sphereProb, M.scatter (fun q => h (mu q.2)) (x, Ω) = 0 := by
    intro x
    have hk := M.isPhase x
    set φ : S2 → ℝ := fun Ω => h ⟪(vertDir : E3), (Ω : E3)⟫ with hφ
    have hφL : MemLp φ 2 sphereProb := memLp_profile vertDir hm hb
    have h1 : ∀ e : ℝ, 0 < e → eLpNorm (sphereConv (M.p x) φ) 2 sphereProb ≤ ENNReal.ofReal e := by
      intro e he
      obtain ⟨N, -, b, hb0, hnear⟩ := exists_zonalSum_near vertDir hm hb hodd he
      have hzL : MemLp (zonalSum vertDir N b) 2 sphereProb :=
        memLp_of_continuous_sphere (continuous_zonalSum vertDir N b)
      have h2 : sphereConv (M.p x) (zonalSum vertDir N b) = 0 := by
        funext Ω
        rw [hk.conv_zonalSum, zonalSum]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h3 : kernelMoment (M.p x) l * b l = 0 := by
          rcases Nat.eq_zero_or_pos l with rfl | hpos
          · rw [hb0 0 (by decide), mul_zero]
          · have h4 : kernelMoment (M.p x) l = 0 := hiso l hpos x
            rw [h4, zero_mul]
        rw [h3, zero_mul]
      have h5 := hk.conv_sub_ae hzL hφL
      rw [h2, zero_sub] at h5
      calc eLpNorm (sphereConv (M.p x) φ) 2 sphereProb
          = eLpNorm (-sphereConv (M.p x) φ) 2 sphereProb := (eLpNorm_neg _ _ _).symm
        _ = eLpNorm (sphereConv (M.p x) (zonalSum vertDir N b - φ)) 2 sphereProb :=
            (eLpNorm_congr_ae h5).symm
        _ ≤ eLpNorm (zonalSum vertDir N b - φ) 2 sphereProb :=
            hk.eLpNorm_conv_le (hzL.sub hφL).aestronglyMeasurable
        _ ≤ _ := hnear
    have h6 : eLpNorm (sphereConv (M.p x) φ) 2 sphereProb = 0 := by
      by_contra hne
      have hpos := ENNReal.toReal_pos hne ((h1 1 one_pos).trans_lt ENNReal.ofReal_lt_top).ne
      have h9 := ENNReal.toReal_le_of_le_ofReal (half_pos hpos).le (h1 _ (half_pos hpos))
      linarith
    have h7 := (eLpNorm_eq_zero_iff two_ne_zero).1 h6
    filter_upwards [h7] with Ω hΩ
    have h8 : M.scatter (fun q => h (mu q.2)) (x, Ω) = sphereConv (M.p x) φ Ω := by
      simp only [Medium.scatter, sphereConv, hφ, inner_vertDir]
    rw [h8, hΩ]
    rfl
  have h1 := Medium.ae_eq_of_ae_ae (m := D.posMeasure) (M.memLp_scatter hL).aestronglyMeasurable
    (aestronglyMeasurable_const (b := (0 : ℝ))) (ae_of_all _ h0)
  filter_upwards [h1] with q hq
  rw [hq]
  ring

end RadiativeBounds
