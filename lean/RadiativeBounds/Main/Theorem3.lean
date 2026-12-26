-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Theorem1
public import RadiativeBounds.Main.Theorem5
public import RadiativeBounds.Analysis.LFunction
public import RadiativeBounds.Analysis.SlantDepth

/-!
# Theorem 3: the clumpy spherical shell and the porous effective opacity
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

variable (D : Shell) (M : Medium E3) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}

/-- In the flat shell the escape impact parameter is the inner radius. -/
theorem Shell.flat_besc (D : Shell) : D.flat.besc = D.Rin := by
  have h1 : D.flat.b '' Icc D.flat.Rin D.flat.Rout = Icc D.Rin D.Rout := by
    have h2 : D.flat.b = id := by
      funext r
      simp [StaticMetric.b, Shell.flat]
    rw [h2, image_id]
    rfl
  rw [StaticMetric.besc, h1, csInf_Icc D.Rin_lt_Rout.le]

theorem Slab.tauStar_nonneg (S : Slab) (M : Medium SlabPos) : 0 ≤ S.tauStar M := by
  refine intervalIntegral.integral_nonneg S.L_pos.le fun z _ => integral_nonneg fun y => ?_
  have h1 : M.gMinOdd3 (y, z) ≤ 0 := min_le_left _ _
  have h2 := (M.ω₀_mem (y, z)).1
  exact mul_nonneg (M.χ_nonneg _) (by nlinarith)

/-- A conservative slab always transmits some light. -/
theorem slab_transmittance_pos (S : Slab) (M : Medium SlabPos) (hc : M.Conservative)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : S.IsSolution M 1 0 I DI I0 IL) :
    0 < fluxUp S.Lx S.Ly IL := by
  obtain ⟨h0, h0', h0''⟩ := tauH_le_tauEff_le_tauTr S M
  have h1 := theorem1_part1 S M hI
  have h2 := slab_flux_conservation S M hc hI
  have h3 : 0 < 4 / (3 * S.tauTr M + 9 / 2) := by
    have : 0 ≤ S.tauTr M := h0.trans (h0'.trans h0'')
    positivity
  linarith

/-- The formula of `τ_ray` is the one of the curved slant depth for `N = B = 1`. -/
theorem tauGR_flat (χs : ℝ → ℝ) (b : ℝ) : D.flat.tauGR χs b = D.tauRay χs b := by
  simp [StaticMetric.tauGR, Shell.tauRay, Shell.flat]

/-- `χ_*` is the plain spherical mean of `χ` when all odd moments are non-negative. -/
theorem shellChiStar_eq_mean (h : ∀ k x, 0 ≤ M.g (2 * k + 1) x) (r : ℝ) :
    shellChiStar M r = shellMean M.χ r := by
  have h1 : ∀ x, M.gMinOdd1 x = 0 := fun x => min_eq_left (le_ciInf fun k => h k x)
  simp [shellChiStar, h1]

/-- **Theorem 3 (1), void-safe escape lower bound,** in both printed forms. For every flat shell,
every bounded measurable medium, vacuum voids included, and every admissible solution with unit
isotropic emission at `r = Rin`, the returned fraction `A` satisfies
`1 - A ≥ (4/Rin²) ∫₀^Rin b db/(2 + τ_ray(b)) = ∫₀¹ 2 du/(2 + τ_ray(Rin √u))`. -/
theorem theorem3_part1 (hI : D.IsSolution M I DI Iin Iout) :
    4 / D.Rin ^ 2 * (∫ b in (0 : ℝ)..D.Rin, b / (2 + D.tauRay (shellChiStar M) b)) ≤
        1 - D.returned Iin ∧
      4 / D.Rin ^ 2 * (∫ b in (0 : ℝ)..D.Rin, b / (2 + D.tauRay (shellChiStar M) b)) =
        ∫ u in (0 : ℝ)..1, 2 / (2 + D.tauRay (shellChiStar M) (D.Rin * √u)) := by
  have hRin := D.Rin_pos
  have heq := integral_impact_substitution hRin fun b => D.tauRay (shellChiStar M) b
  refine ⟨?_, heq⟩
  rw [heq]
  have h := theorem5_part2 D.flat M (D.isSolution_iff_flat.1 hI)
  rw [D.flat_besc, D.flat_bin, div_self hRin.ne', one_pow, one_mul] at h
  simp only [tauGR_flat] at h
  exact h

/-- **Theorem 3 (1), thin-shell limit.** Let the profiles be non-negative and integrable with the
same radial depth `τ`. If `Rin/Rout → 1`, the bound converges to `L(τ)`. -/
theorem theorem3_part1_thin {τ : ℝ} (D : ℕ → Shell) (χs : ℕ → ℝ → ℝ)
    (hχ : ∀ n r, 0 ≤ χs n r)
    (hint : ∀ n, IntervalIntegrable (χs n) volume (D n).Rin (D n).Rout)
    (hτ : ∀ n, ∫ r in (D n).Rin..(D n).Rout, χs n r = τ)
    (hthin : Tendsto (fun n => (D n).Rin / (D n).Rout) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, 2 / (2 + (D n).tauRay (χs n) ((D n).Rin * √u)))
      atTop (𝓝 (Lfun τ)) := by
  exact tendsto_integral_slant (fun n => (D n).Rin_pos) (fun n => (D n).Rin_lt_Rout) hχ hint hτ
    hthin

/-- **Theorem 3 (1), thin-shell limit for media.** Flat shells with bounded measurable media whose
profiles `χ_*(r)` have the same radial depth `τ`. If `Rin/Rout → 1`, the lower bound of part (1)
converges to `L(τ)`. -/
theorem theorem3_part1_thin_medium {τ : ℝ} (D : ℕ → Shell) (M : ℕ → Medium E3)
    (hτ : ∀ n, ∫ r in (D n).Rin..(D n).Rout, shellChiStar (M n) r = τ)
    (hthin : Tendsto (fun n => (D n).Rin / (D n).Rout) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1,
      2 / (2 + (D n).tauRay (shellChiStar (M n)) ((D n).Rin * √u))) atTop (𝓝 (Lfun τ)) := by
  refine theorem3_part1_thin D (fun n => shellChiStar (M n))
    (fun n r => shellChiStar_nonneg (M n) r) (fun n => ?_) hτ hthin
  obtain ⟨C, -, hC⟩ := exists_chiStar_le (M n)
  refine (intervalIntegrable_const (c := C)).mono_fun'
    (measurable_shellChiStar (M n)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  change ‖shellChiStar (M n) r‖ ≤ C
  rw [Real.norm_eq_abs, abs_of_nonneg (shellChiStar_nonneg (M n) r)]
  exact shellChiStar_le (M n) hC r

/-- **Theorem 3 (1), `r⁻²` winds.** The slant depth in closed form for `0 < b < Rin`, and its limit
as `b → 0⁺`. -/
theorem theorem3_part1_wind (τr : ℝ) :
    (∀ b ∈ Ioo 0 D.Rin,
      D.tauRay (fun r => τr * (D.Rin * D.Rout / (D.Rout - D.Rin)) / r ^ 2) b =
        τr * (D.Rin * D.Rout / (D.Rout - D.Rin)) *
          ((Real.arcsin (b / D.Rin) - Real.arcsin (b / D.Rout)) / b)) ∧
      Tendsto (D.tauRay fun r => τr * (D.Rin * D.Rout / (D.Rout - D.Rin)) / r ^ 2)
        (𝓝[>] 0) (𝓝 τr) := by
  exact ⟨fun b hb => integral_wind D.Rin_pos D.Rin_lt_Rout hb _,
    tendsto_integral_wind D.Rin_pos D.Rin_lt_Rout τr⟩

/-- **Theorem 3 (2), upper bound for conservative media.** For `ω₀ ≡ 1` and every admissible solution
in a flat shell with unit isotropic emission at `r = Rin`, the escaped fraction is `T = 1 - A`, and it
is at most `1` and at most `4/(2 + 2 (Rin/Rout)² + 3 Rin² ∫ χ_{tr,H}/r² dr)`. -/
theorem theorem3_part2 (hc : M.Conservative) (hI : D.IsSolution M I DI Iin Iout) :
    D.escaped Iout = 1 - D.returned Iin ∧
      D.escaped Iout ≤ min 1 (4 / (2 + 2 * (D.Rin / D.Rout) ^ 2 + 3 * D.Rin ^ 2 *
        ∫ r in D.Rin..D.Rout, shellHarmonic M.χtr r / r ^ 2)) := by
  obtain ⟨h1, h2⟩ := theorem5_part3 D.flat M hc (D.isSolution_iff_flat.1 hI)
  have h3 : D.flat.escaped Iout = D.escaped Iout := by
    simp only [StaticMetric.escaped, Shell.escaped, D.flat_bin, D.flat_bout]
  have h4 : D.flat.diffusiveBound M = 4 / (2 + 2 * (D.Rin / D.Rout) ^ 2 + 3 * D.Rin ^ 2 *
      ∫ r in D.Rin..D.Rout, shellHarmonic M.χtr r / r ^ 2) := by
    simp only [StaticMetric.diffusiveBound, D.flat_bin, D.flat_bout]
    simp [Shell.flat]
  rw [h3] at h1 h2
  rw [h4] at h2
  exact ⟨h1, h2⟩

/-- **Theorem 3 (3), the effective opacity is well defined.** For a conservative slab and a mean
column `Σ > 0` the equation `T = 4/(3 κ Σ + 4)` has exactly one solution `κ`. -/
theorem theorem3_part3_opacity_exists (S : Slab) (M : Medium SlabPos)
    (hc : M.Conservative) {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}
    (hI : S.IsSolution M 1 0 I DI I0 IL) {column : ℝ} (hcol : 0 < column) :
    ∃! κ : ℝ, fluxUp S.Lx S.Ly IL = 4 / (3 * κ * column + 4) := by
  have hT := slab_transmittance_pos S M hc hI
  set T := fluxUp S.Lx S.Ly IL
  refine ⟨4 * (1 - T) / (3 * column * T), ?_, fun κ hκ => ?_⟩
  · have h1 : 3 * (4 * (1 - T) / (3 * column * T)) * column + 4 = 4 / T := by
      field_simp
      ring
    simp only [h1]
    field_simp
  · have h1 : 3 * κ * column + 4 ≠ 0 := fun h0 => by
      simp only [h0, div_zero] at hκ
      exact hT.ne' hκ
    have h2 : T * (3 * κ * column + 4) = 4 := by
      rw [show T = 4 / (3 * κ * column + 4) from hκ, div_mul_cancel₀ _ h1]
    rw [eq_div_iff (by positivity)]
    linear_combination h2

/-- **Theorem 3 (3), porous effective opacity of a planar slab.** The slab is conservative with
`τ_tr > 0`, and `ρ ≥ 0` is the integrable mass density with mean column `Σ > 0`. If `κ` is the
effective opacity defined by `T = 4/(3 κ Σ + 4)`, then `τ_tr^eff/Σ ≤ κ ≤ 4 (1 - L_*)/(3 Σ L_*) ≤
τ_tr/Σ + 1/(6 Σ)`. -/
theorem theorem3_part3 (S : Slab) (M : Medium SlabPos) (hc : M.Conservative)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : S.IsSolution M 1 0 I DI I0 IL)
    {ρ : SlabPos → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ S.posMeasure)
    (hcol : 0 < S.depth ρ) (hτ : 0 < S.tauTr M)
    {κ : ℝ} (hκ : fluxUp S.Lx S.Ly IL = 4 / (3 * κ * S.depth ρ + 4)) :
    S.tauEff M / S.depth ρ ≤ κ ∧
      κ ≤ 4 * (1 - Lstar (S.tauStar M) (S.tauTr M)) /
        (3 * S.depth ρ * Lstar (S.tauStar M) (S.tauTr M)) ∧
      4 * (1 - Lstar (S.tauStar M) (S.tauTr M)) /
          (3 * S.depth ρ * Lstar (S.tauStar M) (S.tauTr M)) ≤
        S.tauTr M / S.depth ρ + 1 / (6 * S.depth ρ) := by
  have hT := slab_transmittance_pos S M hc hI
  obtain ⟨h0, h0', h0''⟩ := tauH_le_tauEff_le_tauTr S M
  have hE : 0 ≤ S.tauEff M := h0.trans h0'
  have hs : 0 ≤ S.tauStar M := S.tauStar_nonneg M
  obtain ⟨hd, hL⟩ := theorem1_part2 S M hI
  obtain ⟨hU, -, -⟩ := theorem1_part3 S M hc hI
  have hcons := slab_flux_conservation S M hc hI
  have hP := le_Lstar hs hτ.le
  set T := fluxUp S.Lx S.Ly IL with hTdef
  set ℓ := Lstar (S.tauStar M) (S.tauTr M)
  set c := S.depth ρ
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) hP
  have hℓT : ℓ ≤ T := by linarith
  have hX : 0 < 3 * κ * c + 4 := by
    by_contra hneg
    push Not at hneg
    have h1 := div_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 4 by norm_num) hneg
    linarith
  have hκT : 3 * κ * c + 4 = 4 / T := by
    rw [hκ]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hcol]
    rw [hκ, div_le_div_iff_of_pos_left (by norm_num) hX (by positivity)] at hU
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have h2 : 4 / T ≤ 4 / ℓ := div_le_div_of_nonneg_left (by norm_num) hℓ hℓT
    rw [← hκT] at h2
    rw [le_div_iff₀ hℓ] at h2
    nlinarith
  · have h2 : 1 / ℓ ≤ (3 * S.tauTr M + 9 / 2) / 4 := by
      rw [div_le_iff₀ hℓ]
      rw [div_le_iff₀ (by positivity)] at hP
      linarith
    have h3 : 4 * (1 - ℓ) / (3 * c * ℓ) = 4 / (3 * c) * (1 / ℓ - 1) := by
      field_simp
    have h4 : S.tauTr M / c + 1 / (6 * c) =
        4 / (3 * c) * ((3 * S.tauTr M + 9 / 2) / 4 - 1) := by
      field_simp
      ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Theorem 3 (3), relative form.** Under the hypotheses of `theorem3_part3`, `κ/κ_tr` lies
between `τ_tr^eff/τ_tr` and `1 + 1/(6 τ_tr)`, with `κ_tr = τ_tr/Σ`. -/
theorem theorem3_part3_relative (S : Slab) (M : Medium SlabPos) (hc : M.Conservative)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : S.IsSolution M 1 0 I DI I0 IL)
    {ρ : SlabPos → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ S.posMeasure)
    (hcol : 0 < S.depth ρ) (hτ : 0 < S.tauTr M)
    {κ : ℝ} (hκ : fluxUp S.Lx S.Ly IL = 4 / (3 * κ * S.depth ρ + 4)) :
    S.tauEff M / S.tauTr M ≤ κ / (S.tauTr M / S.depth ρ) ∧
      κ / (S.tauTr M / S.depth ρ) ≤ 1 + 1 / (6 * S.tauTr M) := by
  obtain ⟨h1, h2, h3⟩ := theorem3_part3 S M hc hI hρ hρi hcol hτ hκ
  have h4 : 0 < S.tauTr M / S.depth ρ := div_pos hτ hcol
  constructor
  · rw [le_div_iff₀ h4]
    refine le_trans (le_of_eq ?_) h1
    field_simp
  · rw [div_le_iff₀ h4]
    refine (h2.trans h3).trans (le_of_eq ?_)
    field_simp

end RadiativeBounds
