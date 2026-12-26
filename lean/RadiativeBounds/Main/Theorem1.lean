-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1
public import RadiativeBounds.Main.PotentialPrimal
public import RadiativeBounds.Main.ThinSlab

/-!
# Theorem 1: the clumpy, void-containing and anisotropic slab
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- `L(x) = 4 ∫₀¹ μ²/(2μ + x) dμ` for `x > 0`. -/
theorem Lfun_eq_integral {x : ℝ} (hx : 0 < x) :
    Lfun x = 4 * ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) :=
  Lfun_eq_four_mul_integral hx

variable (D : Slab) (M : Medium SlabPos) {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}

/-- **Theorem 1 (1), the `P₁` lower bound.** For every slab, every bounded measurable medium (any
phase function, any absorption, arbitrary vacuum voids) and every admissible solution with unit
isotropic illumination of `z = 0`, the reflectance `A` satisfies `1 - A ≥ 4/(3 τ_tr + 9/2)`. -/
theorem theorem1_part1 (hI : D.IsSolution M 1 0 I DI I0 IL) :
    4 / (3 * D.tauTr M + 9 / 2) ≤ 1 - fluxDown D.Lx D.Ly I0 :=
  (le_Lstar (D.zero_le_tauStar M) (D.tauTr_nonneg M)).trans (Lstar_le_of_solution D hI)

/-- **Theorem 1 (2), the anisotropic lower bound.** For every slab, every bounded measurable medium
(any phase function, any absorption, arbitrary vacuum voids) and every admissible solution with unit
isotropic illumination of `z = 0`, the reflectance `A` satisfies `1 - A ≥ L_*(τ_*, τ_tr)`, and the
denominator of `L_*` is positive. -/
theorem theorem1_part2 (hI : D.IsSolution M 1 0 I DI I0 IL) :
    0 < 1 - 3 / 4 * (D.tauStar M - D.tauTr M) * Lfun (D.tauStar M) ∧
      Lstar (D.tauStar M) (D.tauTr M) ≤ 1 - fluxDown D.Lx D.Ly I0 :=
  ⟨Lstar_denominator_pos (D.zero_le_tauStar M) (D.tauTr_nonneg M), Lstar_le_of_solution D hI⟩

/-- `τ_* ≥ τ`, with equality when all odd moments `g_ℓ`, `ℓ ≥ 3`, are non-negative. -/
theorem tau_le_tauStar :
    D.tau M ≤ D.tauStar M ∧
      ((∀ k x, 0 ≤ M.g (2 * k + 3) x) → D.tauStar M = D.tau M) := by
  refine ⟨D.tau_le_tauStar' M, fun h => ?_⟩
  have h1 : ∀ x, M.gMinOdd3 x = 0 := fun x => min_eq_left (le_ciInf fun k => h k x)
  simp only [Slab.tauStar, Slab.tau, h1, mul_zero, sub_zero, mul_one]

/-- **Theorem 1 (2), conservative isotropic scattering.** For `ω₀ ≡ 1` and `g_ℓ ≡ 0` for all
`ℓ ≥ 1`, with arbitrary vacuum voids and for every admissible solution with unit isotropic
illumination of `z = 0`, the transmittance is at least `L(τ)` and the reflectance at most
`1 - L(τ)`, where `τ` is the mean optical depth. -/
theorem theorem1_isotropic (hc : M.Conservative) (hiso : M.IsotropicScattering)
    (hI : D.IsSolution M 1 0 I DI I0 IL) :
    Lfun (D.tau M) ≤ fluxUp D.Lx D.Ly IL ∧ fluxDown D.Lx D.Ly I0 ≤ 1 - Lfun (D.tau M) := by
  have h1 := (theorem1_part2 D M hI).2
  have h2 : D.tauStar M = D.tau M :=
    (tau_le_tauStar D M).2 fun k x => (hiso (2 * k + 3) (by omega) x).ge
  have h3 : D.tauTr M = D.tau M := by
    simp only [Slab.tauTr, Slab.tau, Slab.depth, Medium.χtr, hiso 1 le_rfl, mul_zero, sub_zero,
      mul_one]
  have h4 := slab_flux_conservation D M hc hI
  rw [h2, h3, Lstar, sub_self, mul_zero, zero_mul, sub_zero, div_one] at h1
  constructor <;> linarith

/-- The homogenized resistance lies between the harmonic and the mean transport depth. -/
theorem tauH_le_tauEff_le_tauTr :
    0 ≤ D.tauH M ∧ D.tauH M ≤ D.tauEff M ∧ D.tauEff M ≤ D.tauTr M :=
  ⟨D.tauH_nonneg M, D.tauH_le_tauEff M, D.tauEff_le_tauTr M⟩

/-- `τ_tr^eff > 0` if and only if the admissible class `𝒰(χ_tr)` is not empty. -/
theorem tauEff_pos_iff : 0 < D.tauEff M ↔ ∃ u du, D.Potential M u du := by
  rw [D.tauEff_pos_iff_nonempty M]
  constructor
  · rintro ⟨e, u, du, h, -⟩
    exact ⟨u, du, h⟩
  · rintro ⟨u, du, h⟩
    exact ⟨_, u, du, h, rfl⟩

/-- **Theorem 1 (3), the diffusion upper bound.** For conservative media (`ω₀ ≡ 1`) and every
admissible solution with unit isotropic illumination of `z = 0`:
`T ≤ 4/(3 τ_tr^eff + 4) ≤ 4/(3 τ_{tr,H} + 4)` and `A ≥ 3 τ_tr^eff/(3 τ_tr^eff + 4)`. -/
theorem theorem1_part3 (hc : M.Conservative) (hI : D.IsSolution M 1 0 I DI I0 IL) :
    fluxUp D.Lx D.Ly IL ≤ 4 / (3 * D.tauEff M + 4) ∧
      4 / (3 * D.tauEff M + 4) ≤ 4 / (3 * D.tauH M + 4) ∧
      3 * D.tauEff M / (3 * D.tauEff M + 4) ≤ fluxDown D.Lx D.Ly I0 := by
  have h1 := transmittance_le_of_tauEff hc hI
  have h2 := slab_flux_conservation D M hc hI
  obtain ⟨h3, h4, -⟩ := tauH_le_tauEff_le_tauTr D M
  have h5 : 0 < 3 * D.tauEff M + 4 := by linarith
  have h6 : 3 * D.tauEff M / (3 * D.tauEff M + 4) = 1 - 4 / (3 * D.tauEff M + 4) := by
    field_simp
    ring
  refine ⟨by linarith, ?_, by rw [h6]; linarith⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- **Theorem 1 (4), horizontally uniform slabs.** All three transport depths agree. -/
theorem theorem1_uniform_depths (hu : ∀ y y' z, M.χtr (y, z) = M.χtr (y', z)) :
    D.tauEff M = D.tauTr M ∧ D.tauH M = D.tauTr M := by
  have h1 : D.tauH M = D.tauTr M := by
    rw [Slab.tauH, Slab.tauTr, Slab.depth]
    refine intervalIntegral.integral_congr fun z _ => ?_
    have h2 : ∀ y, M.χtr (y, z) = M.χtr ((0, 0), z) := fun y => hu y (0, 0) z
    simp only [layerHarmonic, h2, lintegral_const, measure_univ, mul_one, inv_inv,
      integral_const, probReal_univ, one_smul]
    exact ENNReal.toReal_ofReal (M.χtr_nonneg _)
  obtain ⟨-, h3, h4⟩ := tauH_le_tauEff_le_tauTr D M
  exact ⟨le_antisymm h4 (h1 ▸ h3), h1⟩

/-- **Theorem 1 (4a), expansion of the bound.** For `τ_* = τ` and `τ_tr = (1 - g) τ`, `L_* = 1 - (1
- ¾ g) τ + O(τ² ln τ)` as `τ → 0⁺`, uniformly for `g ∈ [-1, 1]`. -/
theorem theorem1_thin_bound :
    ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ τ ∈ Ioo 0 δ, ∀ g ∈ Icc (-1 : ℝ) 1,
      |Lstar τ ((1 - g) * τ) - (1 - (1 - 3 / 4 * g) * τ)| ≤ C * τ ^ 2 * |Real.log τ| :=
  Lstar_thin

/-- **Theorem 1 (4a), exact slope.** For horizontally uniform conservative slabs with the
linear-anisotropic phase function `p(t) = 1 + 3 g₁ t`, `|g₁| ≤ 1/3`, the transmittance is
`T = 1 - (1 - ¾ g₁) τ + o(τ)` as `τ → 0⁺`. For fixed `g₁` and `ε > 0` one `δ` serves all slabs,
media and admissible solutions of this kind. -/
theorem theorem1_thin_exact {g₁ : ℝ} (hg : |g₁| ≤ 1 / 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Slab) (M : Medium SlabPos), M.Conservative →
      (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = 1 + 3 * g₁ * t) →
      (∀ y y' z, M.χ (y, z) = M.χ (y', z)) → D.tau M < δ →
      ∀ I DI I0 IL, D.IsSolution M 1 0 I DI I0 IL →
        |fluxUp D.Lx D.Ly IL - (1 - (1 - 3 / 4 * g₁) * D.tau M)| ≤ ε * D.tau M := by
  obtain ⟨δ, hδ, h⟩ := thin_slab_slope (3 * g₁) (Z := fun _ => 1) continuous_const
    (fun _ => rfl) (B := 1) (fun _ _ => by simp) hε
  refine ⟨δ, hδ, fun D M hc hp hu hτ I DI I0 IL hI => ?_⟩
  have hS : ZonalScatter D M (3 * g₁) (fun _ => 1) :=
    zonalScatter_of_legendre D (l := 1) (by decide)
      (fun x t ht => by rw [hp x t ht, legendreP_one, Polynomial.eval_X])
      (fun t => by rw [legendreP_one, Polynomial.eval_X, mul_one])
  have h1 := h D M hc hS hu hτ I DI I0 IL hI
  have h2 : 3 * g₁ * (∫ t in (0 : ℝ)..1, t * 1) ^ 2 = 3 / 4 * g₁ := by
    simp only [mul_one, integral_id]
    ring
  rwa [h2] at h1

/-- **Theorem 1 (4a), isotropic scattering.** For horizontally uniform conservative slabs whose
moments `g_ℓ`, `ℓ ≥ 1`, all vanish, `T = 1 - τ + o(τ)` as `τ → 0⁺`. -/
theorem theorem1_thin_isotropic {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Slab) (M : Medium SlabPos), M.Conservative →
      M.IsotropicScattering →
      (∀ y y' z, M.χ (y, z) = M.χ (y', z)) → D.tau M < δ →
      ∀ I DI I0 IL, D.IsSolution M 1 0 I DI I0 IL →
        |fluxUp D.Lx D.Ly IL - (1 - D.tau M)| ≤ ε * D.tau M := by
  obtain ⟨δ, hδ, h⟩ := thin_slab_slope 0 (Z := fun _ => 1) continuous_const
    (fun _ => rfl) (B := 1) (fun _ _ => by simp) hε
  refine ⟨δ, hδ, fun D M hc hiso hu hτ I DI I0 IL hI => ?_⟩
  have h1 := h D M hc (zonalScatter_of_isotropic D hiso) hu hτ I DI I0 IL hI
  simpa only [zero_mul, sub_zero, one_mul] using h1

/-- **Theorem 1 (4a), a vanishing `g₁` alone is not sufficient.** For horizontally uniform
conservative slabs with `p(t) = 1 + a P₃(t)`, `0 < a ≤ 1`, and small `τ`, one has `g₁ = 0`, `g₃ = a/7` and
`τ_* = τ_tr = τ`, but `T = 1 - (1 - a/64) τ + o(τ)` as `τ → 0⁺`. For `p ≡ 1`, which has `g₁ = 0` as
well, `theorem1_thin_exact` gives `T = 1 - τ + o(τ)`. -/
theorem theorem1_thin_P3 {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Slab) (M : Medium SlabPos), M.Conservative →
      (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = 1 + a * (legendreP 3).eval t) →
      (∀ y y' z, M.χ (y, z) = M.χ (y', z)) → D.tau M < δ →
      (∀ x, M.g 1 x = 0) ∧ (∀ x, M.g 3 x = a / 7) ∧
        D.tauStar M = D.tau M ∧ D.tauTr M = D.tau M ∧
        ∀ I DI I0 IL, D.IsSolution M 1 0 I DI I0 IL →
          |fluxUp D.Lx D.Ly IL - (1 - (1 - a / 64) * D.tau M)| ≤ ε * D.tau M := by
  have hP : ∀ t : ℝ, (legendreP 3).eval t = t * ((5 * t ^ 2 - 3) / 2) := fun t => by
    simp [legendreP]
    ring
  obtain ⟨δ, hδ, h⟩ := thin_slab_slope a (Z := fun t => (5 * t ^ 2 - 3) / 2) (by fun_prop)
    (fun t => by simp only [neg_sq]) (B := 4) (fun t ht => by
      have h1 : t ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]
        exact abs_le.2 ht
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg t]) hε
  refine ⟨δ, hδ, fun D M hc hp hu hτ => ?_⟩
  have hg : ∀ l x, M.g l x = (if 0 = l then 1 / (2 * (l : ℝ) + 1) else 0) +
      a * (if 3 = l then 1 / (2 * (l : ℝ) + 1) else 0) := by
    intro l x
    have i : ∀ k, IntervalIntegrable (fun t => (legendreP k).eval t * (legendreP l).eval t)
        volume (-1) 1 := fun k =>
      ((legendreP k).continuous.mul (legendreP l).continuous).intervalIntegrable _ _
    rw [← integral_legendreP_mul 0 l, ← integral_legendreP_mul 3 l, Medium.g]
    have h2 : ∫ t in (-1 : ℝ)..1, M.p x t * (legendreP l).eval t =
        ∫ t in (-1 : ℝ)..1, ((legendreP 0).eval t * (legendreP l).eval t +
          a * ((legendreP 3).eval t * (legendreP l).eval t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      rw [hp x t ht, legendreP_zero, Polynomial.eval_one]
      ring
    rw [h2, intervalIntegral.integral_add (i 0) ((i 3).const_mul a),
      intervalIntegral.integral_const_mul]
    ring
  have hg1 : ∀ x, M.g 1 x = 0 := fun x => by rw [hg]; norm_num
  have hg3 : ∀ x, M.g 3 x = a / 7 := fun x => by
    rw [hg]
    norm_num
    ring
  refine ⟨hg1, hg3, (tau_le_tauStar D M).2 fun k x => ?_, ?_, fun I DI I0 IL hI => ?_⟩
  · rw [hg, ite_eq_right (by omega), zero_add]
    refine mul_nonneg ha.1.le ?_
    split_ifs
    · positivity
    · exact le_rfl
  · simp only [Slab.tauTr, Slab.tau, Slab.depth, Medium.χtr, hg1, mul_zero, sub_zero, mul_one]
  · have hS : ZonalScatter D M a (fun t => (5 * t ^ 2 - 3) / 2) :=
      zonalScatter_of_legendre D (l := 3) (by decide) hp hP
    have h1 := h D M hc hS hu hτ I DI I0 IL hI
    have h2 : ∫ t in (0 : ℝ)..1, t * ((5 * t ^ 2 - 3) / 2) = -(1 / 8) := by
      have h3 : ∀ t : ℝ, t * ((5 * t ^ 2 - 3) / 2) = 5 / 2 * t ^ 3 - 3 / 2 * t := fun t => by ring
      simp only [h3]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_id]
      norm_num
    have h4 : a * (-(1 / 8)) ^ 2 = a / 64 := by ring
    rwa [h2, h4] at h1

/-- **Theorem 1 (4a), the vacuum slab.** At `τ = 0` the transmittance is `1`. -/
theorem theorem1_vacuum (h0 : D.tau M = 0) (hI : D.IsSolution M 1 0 I DI I0 IL) :
    fluxUp D.Lx D.Ly IL = 1 := by
  have h1 : M.χ =ᵐ[D.posMeasure] 0 := by
    rw [D.tau_eq] at h0
    exact (integral_eq_zero_iff_of_nonneg M.χ_nonneg (D.integrable_χ M)).1 h0
  have h2 : D.tauStar M = 0 := by
    rw [D.tauStar_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1] with x hx
    rw [hx]
    simp
  have h3 : D.tauTr M = 0 := by
    rw [D.tauTr_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1] with x hx
    rw [Medium.χtr, hx]
    simp
  have h4 := (theorem1_part2 D M hI).2
  rw [h2, h3, Lstar, Lfun_zero] at h4
  have h5 := slab_flux_balance D M hI
  have h6 : ∫ q, M.χa q.1 * I q ∂D.phase = 0 := by
    refine integral_eq_zero_of_ae ?_
    have h7 : ∀ᵐ q ∂(D.posMeasure.prod sphereProb), M.χ q.1 = 0 := Medium.ae_fst h1
    have h8 : ∀ᵐ q ∂D.phase, M.χ q.1 = 0 := h7
    filter_upwards [h8] with q hq
    rw [Medium.χa, hq]
    simp
  obtain ⟨h9, -, -⟩ := slab_flux_bounds D M hI
  rw [h6] at h5
  norm_num at h4
  linarith

/-- **Theorem 1 (4b), expansion of the bound.** `L_* = 4/(3 τ_tr + 9/2) + O(τ_tr⁻³)` as `τ_tr → ∞`,
uniformly for `τ_* ≥ τ_tr/2`. Every medium satisfies this condition (`tauTr_le_two_mul`). -/
theorem theorem1_thick_bound :
    ∃ C K : ℝ, 0 < K ∧ ∀ τs τtr : ℝ, K ≤ τtr → τtr ≤ 2 * τs →
      |Lstar τs τtr - 4 / (3 * τtr + 9 / 2)| ≤ C / τtr ^ 3 :=
  Lstar_thick

/-- **Theorem 1 (4), the depths of a medium.** For every slab and every bounded measurable medium,
`τ_tr ≤ 2 τ` and `τ_tr ≤ 2 τ_*`. -/
theorem tauTr_le_two_mul (D : Slab) (M : Medium SlabPos) :
    D.tauTr M ≤ 2 * D.tau M ∧ D.tauTr M ≤ 2 * D.tauStar M := by
  have h1 : D.tauTr M ≤ 2 * D.tau M := by
    rw [D.tauTr_eq M, D.tau_eq M, ← integral_const_mul]
    exact integral_mono (D.integrable_χtr M) ((D.integrable_χ M).const_mul 2) fun x => M.χtr_le x
  exact ⟨h1, h1.trans (by linarith [D.tau_le_tauStar' M])⟩

/-- **Theorem 1 (4a), expansion of the bound for media.** Let `τ_* = τ` and `ḡ = 1 - τ_tr/τ`. Then
`L_*(τ_*, τ_tr) = 1 - (1 - ¾ ḡ) τ + O(τ² ln τ)` as `τ → 0⁺`, uniformly for all slabs and all bounded
measurable media of this kind. -/
theorem theorem1_thin_medium :
    ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (D : Slab) (M : Medium SlabPos), D.tauStar M = D.tau M →
      0 < D.tau M → D.tau M < δ →
        |Lstar (D.tauStar M) (D.tauTr M) -
            (1 - (1 - 3 / 4 * (1 - D.tauTr M / D.tau M)) * D.tau M)| ≤
          C * D.tau M ^ 2 * |Real.log (D.tau M)| := by
  obtain ⟨C, δ, h0, h1, h⟩ := theorem1_thin_bound
  refine ⟨C, δ, h0, h1, fun D M hs hp hd => ?_⟩
  have h2 : 0 ≤ D.tauTr M / D.tau M := div_nonneg (D.tauTr_nonneg M) hp.le
  have h3 : D.tauTr M / D.tau M ≤ 2 := (div_le_iff₀ hp).2 (tauTr_le_two_mul D M).1
  have h4 := h (D.tau M) ⟨hp, hd⟩ (1 - D.tauTr M / D.tau M) ⟨by linarith, by linarith⟩
  have h5 : (1 - (1 - D.tauTr M / D.tau M)) * D.tau M = D.tauTr M := by
    rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']
  rw [h5] at h4
  rwa [hs]

/-- **Theorem 1 (4b), expansion of the bound for media.** `L_*(τ_*, τ_tr) = 4/(3 τ_tr + 9/2) +
O(τ_tr⁻³)` as `τ_tr → ∞`, uniformly for all slabs and all bounded measurable media. -/
theorem theorem1_thick_medium :
    ∃ C K : ℝ, 0 < K ∧ ∀ (D : Slab) (M : Medium SlabPos), K ≤ D.tauTr M →
      |Lstar (D.tauStar M) (D.tauTr M) - 4 / (3 * D.tauTr M + 9 / 2)| ≤ C / D.tauTr M ^ 3 := by
  obtain ⟨C, K, hK, h⟩ := theorem1_thick_bound
  exact ⟨C, K, hK, fun D M hM => h _ _ hM (tauTr_le_two_mul D M).2⟩

/-- **Theorem 1 (4b), the diffusion law.** For conservative slabs with horizontally uniform
transport extinction and `τ_tr > 0`, every admissible solution with unit isotropic illumination of
`z = 0` satisfies `|T/(4/(3 τ_tr)) - 1| ≤ (3/2)/τ_tr`. So `T = (4/(3 τ_tr)) (1 + O(τ_tr⁻¹))` as
`τ_tr → ∞`. -/
theorem theorem1_thick_exact (hc : M.Conservative)
    (hu : ∀ y y' z, M.χtr (y, z) = M.χtr (y', z)) (hτ : 0 < D.tauTr M)
    (hI : D.IsSolution M 1 0 I DI I0 IL) :
    |fluxUp D.Lx D.Ly IL / (4 / (3 * D.tauTr M)) - 1| ≤ (3 / 2) / D.tauTr M := by
  have h1 := theorem1_part1 D M hI
  have h2 := (theorem1_part3 D M hc hI).1
  have h3 := slab_flux_conservation D M hc hI
  rw [(theorem1_uniform_depths D M hu).1] at h2
  have h4 : 1 - fluxDown D.Lx D.Ly I0 = fluxUp D.Lx D.Ly IL := by linarith
  rw [h4, div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)] at h2
  set T := fluxUp D.Lx D.Ly IL
  set y := D.tauTr M
  have hT : T ≤ 1 := by
    have h5 : 0 ≤ fluxDown D.Lx D.Ly I0 := (slab_flux_bounds D M hI).1
    linarith
  have hT0 : 0 ≤ T := (slab_flux_bounds D M hI).2.1
  have e : T / (4 / (3 * y)) - 1 = (3 * y * T - 4) / 4 := by
    field_simp
  have hTy : T * y ≤ 4 / 3 := by nlinarith
  rw [e, abs_le, neg_le, le_div_iff₀ hτ, le_div_iff₀ hτ]
  constructor <;> nlinarith

end RadiativeBounds
