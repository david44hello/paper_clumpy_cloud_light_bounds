-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Theorem5

/-!
# The derivative along null geodesics in angles

The library defines the derivative along null geodesics by a formula in the position `x` and the
direction `Ω`. The paper prints it in the radius `r`, the polar angles `θ`, `φ` of the position, the
cosine `μ` and the azimuth `α` of the direction. This file shows that both are the same.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

namespace Angles

/-! ### The unit vectors and their derivatives -/

theorem hasDerivAt_e3 {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (f' i) t) :
    HasDerivAt (fun s => (WithLp.toLp 2 (f s) : E3)) (WithLp.toLp 2 f') t :=
  (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (f t)).comp_hasDerivAt t (hasDerivAt_pi.2 h)

theorem radial_theta (θ φ : ℝ) :
    HasDerivAt (fun t => radialDir t φ) (polarDir θ φ) θ := by
  refine hasDerivAt_e3 fun i => ?_
  fin_cases i
  · simpa using (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
  · simpa using (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
  · simpa using Real.hasDerivAt_cos θ

theorem radial_phi (θ φ : ℝ) :
    HasDerivAt (fun t => radialDir θ t) (Real.sin θ • azimuthDir φ) φ := by
  have h : Real.sin θ • azimuthDir φ =
      !₂[Real.sin θ * -Real.sin φ, Real.sin θ * Real.cos φ, 0] := by
    ext i
    fin_cases i <;> simp [azimuthDir]
  rw [h]
  refine hasDerivAt_e3 fun i => ?_
  fin_cases i
  · simpa using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  · simpa using (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  · simpa using hasDerivAt_const φ (Real.cos θ)

theorem polar_theta (θ φ : ℝ) :
    HasDerivAt (fun t => polarDir t φ) (-radialDir θ φ) θ := by
  have h : -radialDir θ φ =
      !₂[-Real.sin θ * Real.cos φ, -Real.sin θ * Real.sin φ, -Real.cos θ] := by
    ext i
    fin_cases i <;> simp [radialDir]
  rw [h]
  refine hasDerivAt_e3 fun i => ?_
  fin_cases i
  · simpa using (Real.hasDerivAt_cos θ).mul_const (Real.cos φ)
  · simpa using (Real.hasDerivAt_cos θ).mul_const (Real.sin φ)
  · change HasDerivAt (fun s => -Real.sin s) (-Real.cos θ) θ
    exact (Real.hasDerivAt_sin θ).neg

theorem polar_phi (θ φ : ℝ) :
    HasDerivAt (fun t => polarDir θ t) (Real.cos θ • azimuthDir φ) φ := by
  have h : Real.cos θ • azimuthDir φ =
      !₂[Real.cos θ * -Real.sin φ, Real.cos θ * Real.cos φ, 0] := by
    ext i
    fin_cases i <;> simp [azimuthDir]
  rw [h]
  refine hasDerivAt_e3 fun i => ?_
  fin_cases i
  · simpa using (Real.hasDerivAt_cos φ).const_mul (Real.cos θ)
  · simpa using (Real.hasDerivAt_sin φ).const_mul (Real.cos θ)
  · simpa using hasDerivAt_const φ (-Real.sin θ)

theorem azimuth_phi (θ φ : ℝ) :
    HasDerivAt azimuthDir (-(Real.sin θ • radialDir θ φ + Real.cos θ • polarDir θ φ)) φ := by
  have h : -(Real.sin θ • radialDir θ φ + Real.cos θ • polarDir θ φ) =
      !₂[-Real.cos φ, -Real.sin φ, 0] := by
    have h1 := Real.sin_sq_add_cos_sq θ
    ext i
    fin_cases i
    · simp [radialDir, polarDir]
      linear_combination -Real.cos φ * h1
    · simp [radialDir, polarDir]
      linear_combination -Real.sin φ * h1
    · simp [radialDir, polarDir]
      ring
  rw [h]
  refine hasDerivAt_e3 fun i => ?_
  fin_cases i
  · change HasDerivAt (fun s => -Real.sin s) (-Real.cos φ) φ
    exact (Real.hasDerivAt_sin φ).neg
  · simpa using Real.hasDerivAt_cos φ
  · simpa using hasDerivAt_const φ (0 : ℝ)

theorem norm_radialDir (θ φ : ℝ) : ‖radialDir θ φ‖ = 1 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [radialDir, Fin.sum_univ_three]
  linear_combination Real.sin θ ^ 2 * h2 + h1

theorem inner_radialDir (θ φ μ α : ℝ) : ⟪radialDir θ φ, localDir θ φ μ α⟫ = μ := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  simp [localDir, radialDir, polarDir, azimuthDir, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (μ * Real.sin θ ^ 2 +
    √(1 - μ ^ 2) * Real.cos α * Real.sin θ * Real.cos θ) * h2 + μ * h1

end Angles

/-- **Theorem 5 (1), the derivative along null geodesics in angles.** At the position with the radius
`r` and the polar angles `θ`, `φ`, and at the direction with the cosine `μ` and the azimuth `α`, the
derivative `G.geodesicStream v` is the formula of the paper: `(μ/B) ∂_r + ((1 - μ²)/B) (1/r - N'/N) ∂_μ
+ (√(1 - μ²)/r) (cos α ∂_θ + (sin α/sin θ) ∂_φ - sin α cot θ ∂_α)`. The angles are regular for
`sin θ ≠ 0` and `|μ| < 1`. -/
theorem theorem5_operator_in_angles (G : StaticMetric) {v : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v)
    {r θ φ μ α : ℝ} (hr : r ∈ Ioo G.Rin G.Rout) (hθ : Real.sin θ ≠ 0) (hμ : |μ| < 1) {Ω : S2}
    (hΩ : (Ω : E3) = localDir θ φ μ α) :
    G.geodesicStream v (r • radialDir θ φ, Ω) =
      μ / G.B r * deriv (fun t => inAngles v t θ φ μ α) r
        + (1 - μ ^ 2) / G.B r * (1 / r - deriv G.N r / G.N r) *
            deriv (fun t => inAngles v r θ φ t α) μ
        + √(1 - μ ^ 2) / r * (Real.cos α * deriv (fun t => inAngles v r t φ μ α) θ
            + Real.sin α / Real.sin θ * deriv (fun t => inAngles v r θ t μ α) φ
            - Real.sin α * (Real.cos θ / Real.sin θ) *
                deriv (fun t => inAngles v r θ φ μ t) α) := by
  have hr0 : 0 < r := G.Rin_pos.trans hr.1
  have hμ2 : 0 < 1 - μ ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one μ).2 hμ
    linarith
  set s := √(1 - μ ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hμ2
  have hs2 : s ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hμ2.le
  have hα := Real.sin_sq_add_cos_sq α
  set n := radialDir θ φ with hn
  set p := polarDir θ φ with hp
  set a := azimuthDir φ with ha
  set L := fderiv ℝ v (r • n, localDir θ φ μ α) with hL
  -- the chain rule along one coordinate
  have chain : ∀ (X W : ℝ → E3) {X' W' : E3} {t : ℝ}, HasDerivAt X X' t → HasDerivAt W W' t →
      X t = r • n → W t = localDir θ φ μ α → deriv (fun t => v (X t, W t)) t = L (X', W') := by
    intro X W X' W' t hX hW eX eW
    have h1 := (hv.differentiable one_ne_zero (X t, W t)).hasFDerivAt.comp_hasDerivAt t
      (hX.prodMk hW)
    rw [eX, eW] at h1
    exact h1.deriv
  have w1 : HasDerivAt (fun t : ℝ => t • n) n r := by
    have h := (hasDerivAt_id r).smul_const n
    rwa [one_smul] at h
  have d1 : deriv (fun t => inAngles v t θ φ μ α) r = L (n, 0) :=
    chain (fun t => t • n) (fun _ => localDir θ φ μ α) w1 (hasDerivAt_const r _) rfl rfl
  have hsd : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-μ / s) μ := by
    have h1 := (((hasDerivAt_id μ).pow 2).const_sub 1).sqrt hμ2.ne'
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
    rw [← hs]
    field_simp
  have w2 : HasDerivAt (fun t => localDir θ φ t α)
      (n + (-μ / s) • (Real.cos α • p + Real.sin α • a)) μ := by
    have h := ((hasDerivAt_id μ).smul_const n).add
      (hsd.smul_const (Real.cos α • p + Real.sin α • a))
    rw [one_smul] at h
    exact h
  have d2 : deriv (fun t => inAngles v r θ φ t α) μ =
      L (0, n + (-μ / s) • (Real.cos α • p + Real.sin α • a)) :=
    chain (fun _ => r • n) (fun t => localDir θ φ t α) (hasDerivAt_const μ _) w2 rfl rfl
  have w3 : HasDerivAt (fun t => localDir t φ μ α) (μ • p + s • (Real.cos α • -n)) θ :=
    ((Angles.radial_theta θ φ).const_smul μ).add
      ((((Angles.polar_theta θ φ).const_smul (Real.cos α)).add_const (Real.sin α • a)).const_smul s)
  have d3 : deriv (fun t => inAngles v r t φ μ α) θ =
      L (r • p, μ • p + s • (Real.cos α • -n)) :=
    chain (fun t => r • radialDir t φ) (fun t => localDir t φ μ α)
      ((Angles.radial_theta θ φ).const_smul r) w3 rfl rfl
  have w4 : HasDerivAt (fun t => localDir θ t μ α)
      (μ • Real.sin θ • a + s • (Real.cos α • Real.cos θ • a +
        Real.sin α • -(Real.sin θ • n + Real.cos θ • p))) φ :=
    ((Angles.radial_phi θ φ).const_smul μ).add
      ((((Angles.polar_phi θ φ).const_smul (Real.cos α)).add
        ((Angles.azimuth_phi θ φ).const_smul (Real.sin α))).const_smul s)
  have d4 : deriv (fun t => inAngles v r θ t μ α) φ =
      L (r • Real.sin θ • a, μ • Real.sin θ • a + s • (Real.cos α • Real.cos θ • a +
        Real.sin α • -(Real.sin θ • n + Real.cos θ • p))) :=
    chain (fun t => r • radialDir θ t) (fun t => localDir θ t μ α)
      ((Angles.radial_phi θ φ).const_smul r) w4 rfl rfl
  have w5 : HasDerivAt (fun t => localDir θ φ μ t)
      (s • (-Real.sin α • p + Real.cos α • a)) α :=
    (((Real.hasDerivAt_cos α).smul_const p).add
      ((Real.hasDerivAt_sin α).smul_const a)).const_smul s |>.const_add (μ • n)
  have d5 : deriv (fun t => inAngles v r θ φ μ t) α =
      L (0, s • (-Real.sin α • p + Real.cos α • a)) :=
    chain (fun _ => r • n) (fun t => localDir θ φ μ t) (hasDerivAt_const α _) w5 rfl rfl
  -- the geometric quantities of the definition
  have hnorm : ‖r • n‖ = r := by
    rw [norm_smul, Angles.norm_radialDir, mul_one, Real.norm_of_nonneg hr0.le]
  have hunit : unitVec (r • n) = n := by
    rw [unitVec, hnorm, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  have hmu : radialMu (r • n) Ω = μ := by
    rw [radialMu, hunit, hΩ, Angles.inner_radialDir]
  have hB : G.B r ≠ 0 := (G.B_pos r ⟨hr.1.le, hr.2.le⟩).ne'
  have hN : G.N r ≠ 0 := (G.N_pos r ⟨hr.1.le, hr.2.le⟩).ne'
  rw [d1, d2, d3, d4, d5, StaticMetric.geodesicStream, StaticMetric.kappa]
  simp only [hnorm, hunit, hmu, hΩ, ← hL]
  simp only [← smul_eq_mul, ← map_smul, ← map_add, ← map_sub]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [localDir, ← hs, ← hn, ← hp, ← ha, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk]
    match_scalars <;> (field_simp; try ring)
  · simp only [localDir, ← hs, ← hn, ← hp, ← ha, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk]
    have hinv : Real.sin θ * (Real.sin θ)⁻¹ = 1 := mul_inv_cancel₀ hθ
    match_scalars
    · field_simp
      linear_combination s ^ 2 * hα + hs2
    · rw [← hs2]
      field_simp
      linear_combination -(s ^ 3 * Real.sin α ^ 2 * Real.cos θ) * hinv
    · rw [← hs2]
      field_simp
      linear_combination s ^ 3 * Real.sin α * Real.cos α * Real.cos θ * hinv

/-- **Theorem 5, the redshifted measure in the radius and the angles.** The position part of the
redshifted Liouville measure is `(B r²/N²) dr dΩ_x`, with the surface measure `dΩ_x`, which is `4π`
times the normalized measure `sphereProb`. The directions carry `dΩ/(4π)` by definition. -/
theorem theorem5_measure_in_shells (G : StaticMetric) {f : E3 → ℝ}
    (hf : Integrable f G.posMeasure) :
    ∫ x, f x ∂G.posMeasure =
      ∫ r in Ioo G.Rin G.Rout,
        G.B r * r ^ 2 / G.N r ^ 2 * (4 * Real.pi * ∫ n : S2, f (r • (n : E3)) ∂sphereProb) := by
  rw [G.integral_posMeasure hf]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [StaticMetric.polarDensity]
  ring

end RadiativeBounds
