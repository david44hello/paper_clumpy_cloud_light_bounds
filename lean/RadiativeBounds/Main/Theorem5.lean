-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1
public import RadiativeBounds.Transport.ShellTrial
public import RadiativeBounds.Transport.ShellPolar
public import RadiativeBounds.Transport.ShellImpact
public import RadiativeBounds.Main.ShellDual
public import RadiativeBounds.Main.ShellPrimal
public import RadiativeBounds.Main.ShellCeiling

/-!
# Theorem 5: transfer in static spherically symmetric spacetimes
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- The metric functions of the Schwarzschild shell with `Rin > 2M` are smooth on `[Rin, Rout]`. -/
theorem schwarzschild_smooth (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) :
    ContDiffOn ℝ (⊤ : ℕ∞) (D.schwarzschild m hin).N (Icc D.Rin D.Rout) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (D.schwarzschild m hin).B (Icc D.Rin D.Rout) := by
  have h : ∀ r ∈ Icc D.Rin D.Rout, r ≠ 0 ∧ 0 < 1 - 2 * m / r := fun r hr =>
    ⟨(D.Rin_pos.trans_le hr.1).ne', by
      rw [sub_pos, div_lt_one (D.Rin_pos.trans_le hr.1)]; linarith [hr.1]⟩
  constructor
  · intro r hr
    obtain ⟨hr0, hpos⟩ := h r hr
    exact ((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0)).sqrt
      hpos.ne').contDiffWithinAt
  · intro r hr
    obtain ⟨hr0, hpos⟩ := h r hr
    exact (((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0)).sqrt
      hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').contDiffWithinAt

/-- **Theorem 5 (1), Green's identity.** For every static spherically symmetric metric with
positive `C²` functions `N`, `B`, and all `f`, `g` in the curved transport space with their
derivatives and traces. With vanishing traces it says that the geodesic derivative is
skew-symmetric. -/
theorem theorem5_part1 (G : StaticMetric) {f Df g Dg : E3 × S2 → ℝ}
    {fin fout gin gout : S2 × S2 → ℝ} (hf : G.W2 f Df fin fout) (hg : G.W2 g Dg gin gout) :
    ∫ q, (f q * Dg q + g q * Df q) ∂G.phase =
      4 * Real.pi * G.bout ^ 2 * (∫ q, faceMu q * fout q * gout q ∂sphereFaceProb)
        - 4 * Real.pi * G.bin ^ 2 * ∫ q, faceMu q * fin q * gin q ∂sphereFaceProb := by
  have h : ∫ q, (f q * Dg q + Df q * g q) ∂G.phase =
      4 * Real.pi * G.bout ^ 2 * (∫ q, faceMu q * fout q * gout q ∂sphereFaceProb)
        - 4 * Real.pi * G.bin ^ 2 * ∫ q, faceMu q * fin q * gin q ∂sphereFaceProb :=
    G.valid.green (G.data_W_iff.2 hf) (G.data_W_iff.2 hg)
  rw [← h]
  simp only [mul_comm (g _)]

/-- If a transport function is even or odd, so are its traces. -/
theorem StaticMetric.trace_parity (G : StaticMetric) {f Df : E3 × S2 → ℝ}
    {f0 fL : S2 × S2 → ℝ} (hf : G.data.W f Df f0 fL) (a : ℝ)
    (h : parity f =ᵐ[G.data.P] fun q => a * f q) :
    (parity f0 =ᵐ[sphereFaceProb] fun q => a * f0 q) ∧
      parity fL =ᵐ[sphereFaceProb] fun q => a * fL q := by
  have h1 := (hf.parity G.valid).add G.valid (hf.smul G.valid (-a))
  have h2 := h1.congr G.valid (u' := fun _ => 0) (by
    filter_upwards [h] with q hq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq]
    ring) ae_eq_rfl h1.memLp_trace0 h1.memLp_traceL ae_eq_rfl ae_eq_rfl
  have h3 := h2.congr G.valid ae_eq_rfl (G.deriv_ae_eq_zero h2) h1.memLp_trace0 h1.memLp_traceL
    ae_eq_rfl ae_eq_rfl
  obtain ⟨k0, kL⟩ := G.trace_unique _ _ h3
  have key : ∀ {w : ℝ} {k k' : S2 × S2 → ℝ}, 0 < w →
      (k' + -a • k) =ᵐ[ENNReal.ofReal w • G.data.face] 0 →
      k' =ᵐ[sphereFaceProb] fun q => a * k q := by
    intro w k k' hw hk
    have e1 := (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hw).ne').1 hk
    have e2 := (ae_withDensity_iff measurable_ofReal_abs_faceMu).1 e1
    filter_upwards [e2, ae_faceMu_ne_zero] with q hq hc
    have e3 := hq (ENNReal.ofReal_pos.2 (abs_pos.2 hc)).ne'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e3
    linarith
  exact ⟨key G.data_w0_pos k0, key G.data_wL_pos kL⟩

/-- **Theorem 5 (1), even and odd functions.** The printed form with integrals over `μ > 0`, for an
even `f` and an odd `g` in the curved transport space. The measure `dΩ_x dΩ_loc/(4π)` is `4π` times
the product of the normalized measures. -/
theorem theorem5_part1_parity (G : StaticMetric) {f Df g Dg : E3 × S2 → ℝ}
    {fin fout gin gout : S2 × S2 → ℝ} (hf : G.W2 f Df fin fout) (hg : G.W2 g Dg gin gout)
    (hfe : parity f =ᵐ[G.phase] f) (hgo : parity g =ᵐ[G.phase] -g) :
    ∫ q, (f q * Dg q + g q * Df q) ∂G.phase =
      2 * (G.bout ^ 2 * (4 * Real.pi * ∫ q, max (faceMu q) 0 * (fout q * gout q) ∂sphereFaceProb)
        - G.bin ^ 2 * (4 * Real.pi * ∫ q, max (faceMu q) 0 * (fin q * gin q) ∂sphereFaceProb)) := by
  have hf' := G.data_W_iff.2 hf
  have hg' := G.data_W_iff.2 hg
  obtain ⟨f1, f2⟩ := G.trace_parity hf' 1 (hfe.trans (.of_eq (funext fun q => (one_mul _).symm)))
  obtain ⟨g1, g2⟩ := G.trace_parity hg' (-1) (hgo.trans (.of_eq (funext fun q => by simp)))
  have h := G.valid.green_half hf' hg'
    (TransportData.parity_mul_ae (f1.trans (.of_eq (funext fun q => one_mul _)))
      (g1.trans (.of_eq (funext fun q => by simp))))
    (TransportData.parity_mul_ae (f2.trans (.of_eq (funext fun q => one_mul _)))
      (g2.trans (.of_eq (funext fun q => by simp))))
  have i1 : Integrable (fun q => f q * Dg q) G.phase := hf'.memLp.integrable_mul hg'.memLp_deriv
  have i2 : Integrable (fun q => g q * Df q) G.phase := hg'.memLp.integrable_mul hf'.memLp_deriv
  rw [integral_add i1 i2]
  refine h.trans ?_
  change 4 * Real.pi * G.bout ^ 2 * (2 * ∫ q, max (faceMu q) 0 * (fout q * gout q) ∂sphereFaceProb)
    - 4 * Real.pi * G.bin ^ 2 * (2 * ∫ q, max (faceMu q) 0 * (fin q * gin q) ∂sphereFaceProb) = _
  ring

variable (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}

/-- `0 < b_esc ≤ b_in, b_out`, and the infimum is attained. -/
theorem besc_facts :
    0 < G.besc ∧ G.besc ≤ G.bin ∧ G.besc ≤ G.bout ∧ ∃ r ∈ Icc G.Rin G.Rout, G.b r = G.besc := by
  obtain ⟨r, hr, h, -⟩ := G.exists_isLeast_b
  exact ⟨G.besc_pos, G.besc_le (left_mem_Icc.2 G.Rin_lt_Rout.le),
    G.besc_le (right_mem_Icc.2 G.Rin_lt_Rout.le), r, hr, h⟩

/-- **Theorem 5 (2), the lower bound on the light that does not return.** For every static
spherically symmetric metric with positive `C²` functions `N`, `B` on `[Rin, Rout]`, every bounded
measurable medium, vacuum voids included, and every admissible solution, the returned fraction `A`
satisfies `1 - A ≥ (b_esc/b_in)² ∫₀¹ 2 du/(2 + τ_GR(b_esc √u))`. -/
theorem theorem5_part2 (hI : G.IsSolution M I DI Iin Iout) :
    (G.besc / G.bin) ^ 2 *
        (∫ u in (0 : ℝ)..1, 2 / (2 + G.tauGR (shellChiStar M) (G.besc * √u))) ≤
      1 - G.returned Iin :=
  StaticMetric.escape_lower_bound M hI

/-- **Theorem 5 (2), vacuum.** Without matter the bound is `(b_esc/b_in)²`. -/
theorem theorem5_part2_vacuum (hvac : ∀ x, M.χ x = 0) (hI : G.IsSolution M I DI Iin Iout) :
    (G.besc / G.bin) ^ 2 ≤ 1 - G.returned Iin := by
  have h := theorem5_part2 G M hI
  have h1 : ∀ r, shellChiStar M r = 0 := fun r => by simp [shellChiStar, shellMean, hvac]
  have h2 : ∀ b, G.tauGR (shellChiStar M) b = 0 := fun b => by simp [StaticMetric.tauGR, h1]
  simpa [h2] using h

/-- The vacuum bound is the flux-weighted fraction `sin² θ` of the escape cone with half-angle
`θ = arcsin (b_esc/b_in)`. -/
theorem escape_cone_fraction :
    (∫ t in Real.cos (Real.arcsin (G.besc / G.bin))..1, 2 * t) = (G.besc / G.bin) ^ 2 := by
  obtain ⟨h0, h1, -, -⟩ := besc_facts G
  have h2 : 0 ≤ G.besc / G.bin := div_nonneg h0.le G.bin_pos.le
  have h3 : G.besc / G.bin ≤ 1 := (div_le_one G.bin_pos).2 h1
  have h4 : (G.besc / G.bin) ^ 2 ≤ 1 := pow_le_one₀ h2 h3
  rw [intervalIntegral.integral_const_mul, integral_id, Real.cos_arcsin,
    Real.sq_sqrt (sub_nonneg.2 h4)]
  ring

/-- The unweighted solid-angle fraction of a cone with half-angle `θ ∈ [0, π]` is `(1 - cos θ)/2`. -/
theorem cone_solid_angle (n : S2) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    sphereProb.real {Ω : S2 | Real.cos θ < ⟪(n : E3), (Ω : E3)⟫} = (1 - Real.cos θ) / 2 := by
  have hm : Measurable fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫ := (continuous_inner_sphere n).measurable
  have h1 := map_measureReal_apply (μ := sphereProb) hm (measurableSet_Ioi (a := Real.cos θ))
  have h2 : {Ω : S2 | Real.cos θ < ⟪(n : E3), (Ω : E3)⟫} =
      (fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫) ⁻¹' Ioi (Real.cos θ) := rfl
  have h3 : Ioi (Real.cos θ) ∩ Ioc (-1 : ℝ) 1 = Ioc (Real.cos θ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h, -, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, (Real.neg_one_le_cos θ).trans_lt h, h'⟩
  rw [h2, ← h1, map_inner_sphereProb, measureReal_def, smul_apply,
    Measure.restrict_apply measurableSet_Ioi, h3, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal]
  · ring
  · linarith [Real.cos_le_one θ]

/-- `b(r)² = r³/(r - 2M)` in the Schwarzschild metric. -/
theorem schwarzschild_b_sq (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) {r : ℝ}
    (hr : r ∈ Icc D.Rin D.Rout) : (D.schwarzschild m hin).b r ^ 2 = r ^ 3 / (r - 2 * m) := by
  have hr0 : 0 < r := D.Rin_pos.trans_le hr.1
  have h1 : 0 < r - 2 * m := by linarith [hr.1]
  have h2 : 0 ≤ 1 - 2 * m / r := by
    rw [sub_nonneg, div_le_one hr0]
    linarith
  change (r / √(1 - 2 * m / r)) ^ 2 = _
  rw [div_pow, Real.sq_sqrt h2]
  have h3 : 1 - 2 * m / r = (r - 2 * m) / r := by field_simp
  rw [h3]
  field_simp

/-- The comparison of two radii by the cross-multiplied squares. -/
theorem schwarzschild_b_le (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) {r s : ℝ}
    (hr : r ∈ Icc D.Rin D.Rout) (hs : s ∈ Icc D.Rin D.Rout)
    (h : r ^ 3 * (s - 2 * m) ≤ s ^ 3 * (r - 2 * m)) :
    (D.schwarzschild m hin).b r ≤ (D.schwarzschild m hin).b s := by
  have h1 := (D.schwarzschild m hin).b_pos hr
  have h2 := (D.schwarzschild m hin).b_pos hs
  refine (pow_le_pow_iff_left₀ h1.le h2.le two_ne_zero).1 ?_
  rw [schwarzschild_b_sq D hin hr, schwarzschild_b_sq D hin hs,
    div_le_div_iff₀ (by linarith [hr.1]) (by linarith [hs.1])]
  exact h

/-- **Theorem 5 (2), Schwarzschild.** The three cases of the escape impact parameter, for
`Rin > 2M`. -/
theorem schwarzschild_besc (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) :
    (D.Rout < 3 * m →
        (D.schwarzschild m hin).besc = (D.schwarzschild m hin).bout) ∧
      (D.Rin < 3 * m → 3 * m ≤ D.Rout → (D.schwarzschild m hin).besc = 3 * √3 * m) ∧
      (3 * m ≤ D.Rin → (D.schwarzschild m hin).besc = (D.schwarzschild m hin).bin) := by
  have hle := D.Rin_lt_Rout.le
  have key : ∀ a c : ℝ, a ^ 3 * (c - 2 * m) - c ^ 3 * (a - 2 * m) =
      (c - a) * (2 * m * (a ^ 2 + a * c + c ^ 2) - a * c * (a + c)) := fun a c => by ring
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · have hm : 0 < m := by linarith [D.Rin_pos, D.Rin_lt_Rout]
    refine (D.schwarzschild m hin).besc_eq_of_le (right_mem_Icc.2 hle) fun s hs => ?_
    refine schwarzschild_b_le D hin (right_mem_Icc.2 hle) hs ?_
    change D.Rout ^ 3 * (s - 2 * m) ≤ s ^ 3 * (D.Rout - 2 * m)
    replace hs : s ∈ Icc D.Rin D.Rout := hs
    have hs0 : 0 < s := D.Rin_pos.trans_le hs.1
    have hR0 : 0 < D.Rout := hs0.trans_le hs.2
    have h3 : 0 ≤ 2 * m * (s ^ 2 + s * D.Rout + D.Rout ^ 2) - s * D.Rout * (s + D.Rout) := by
      have e1 : 0 ≤ s * D.Rout * (6 * m - s - D.Rout) :=
        mul_nonneg (mul_pos hs0 hR0).le (by linarith [hs.2])
      nlinarith [mul_nonneg hm.le (sq_nonneg (s - D.Rout))]
    have h4 := mul_nonneg (sub_nonneg.2 hs.2) h3
    linarith [key s D.Rout]
  · have hm : 0 < m := by linarith [D.Rin_pos]
    have hmem : 3 * m ∈ Icc D.Rin D.Rout := ⟨h1.le, h2⟩
    have h3 : (D.schwarzschild m hin).besc = (D.schwarzschild m hin).b (3 * m) := by
      refine (D.schwarzschild m hin).besc_eq_of_le hmem fun s hs => ?_
      refine schwarzschild_b_le D hin hmem hs ?_
      have hs0 : 0 < s := D.Rin_pos.trans_le hs.1
      have h4 : 0 ≤ m * ((s - 3 * m) ^ 2 * (s + 6 * m)) := by positivity
      nlinarith
    have h5 := (D.schwarzschild m hin).b_pos hmem
    have h6 : (D.schwarzschild m hin).b (3 * m) ^ 2 = (3 * √3 * m) ^ 2 := by
      have e1 : (3 * √3 * m) ^ 2 = 27 * m ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have e2 : 3 * m - 2 * m = m := by ring
      rw [schwarzschild_b_sq D hin hmem, e1, e2]
      field_simp
      norm_num
    rw [h3]
    exact (pow_left_inj₀ h5.le (by positivity) two_ne_zero).1 h6
  · refine (D.schwarzschild m hin).besc_eq_of_le (left_mem_Icc.2 hle) fun s hs => ?_
    refine schwarzschild_b_le D hin (left_mem_Icc.2 hle) hs ?_
    change D.Rin ^ 3 * (s - 2 * m) ≤ s ^ 3 * (D.Rin - 2 * m)
    replace hs : s ∈ Icc D.Rin D.Rout := hs
    have hR0 := D.Rin_pos
    have hs0 : 0 < s := hR0.trans_le hs.1
    have h3 : 0 ≤ D.Rin * s * (D.Rin + s) - 2 * m * (D.Rin ^ 2 + D.Rin * s + s ^ 2) := by
      have e1 : 0 ≤ (D.Rin - 3 * m) * (D.Rin ^ 2 + D.Rin * s + s ^ 2) :=
        mul_nonneg (sub_nonneg.2 h) (by positivity)
      have e2 : 0 ≤ D.Rin * ((s - D.Rin) * (s + 2 * D.Rin)) :=
        mul_nonneg hR0.le (mul_nonneg (sub_nonneg.2 hs.1) (by positivity))
      nlinarith
    have h4 := mul_nonneg (sub_nonneg.2 hs.1) h3
    linarith [key D.Rin s]

/-- **Theorem 5 (2), Synge's escape cone,** for `Rin > 2M`. For `2M < Rin < 3M ≤ Rout` the vacuum
fraction is `(27 M²/Rin²) (1 - 2M/Rin)`, for `Rin ≥ 3M` it is `1`, and for a shell inside the
photon sphere it is `(b_out/b_in)²`. -/
theorem schwarzschild_vacuum_fraction (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) :
    (D.Rin < 3 * m → 3 * m ≤ D.Rout →
        ((D.schwarzschild m hin).besc / (D.schwarzschild m hin).bin) ^ 2 =
          27 * m ^ 2 / D.Rin ^ 2 * (1 - 2 * m / D.Rin)) ∧
      (3 * m ≤ D.Rin →
        ((D.schwarzschild m hin).besc / (D.schwarzschild m hin).bin) ^ 2 = 1) ∧
      (D.Rout < 3 * m →
        ((D.schwarzschild m hin).besc / (D.schwarzschild m hin).bin) ^ 2 =
          ((D.schwarzschild m hin).bout / (D.schwarzschild m hin).bin) ^ 2) := by
  obtain ⟨c1, c2, c3⟩ := schwarzschild_besc D hin
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h => ?_⟩
  · have hb : (D.schwarzschild m hin).bin ^ 2 = D.Rin ^ 3 / (D.Rin - 2 * m) :=
      schwarzschild_b_sq D hin (left_mem_Icc.2 D.Rin_lt_Rout.le)
    have h3 := D.Rin_pos
    have h4 : D.Rin - 2 * m ≠ 0 := by linarith
    rw [c2 h1 h2, div_pow, hb, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    ring
  · rw [c3 h, div_self (D.schwarzschild m hin).bin_pos.ne', one_pow]
  · rw [c1 h]

/-- Without absorption the emitted flux is returned or escapes. -/
theorem escaped_eq_of_no_absorption (h0 : ∀ x, M.χa x = 0) (hI : G.IsSolution M I DI Iin Iout) :
    G.escaped Iout = 1 - G.returned Iin := by
  have h := (G.data_solution_iff.2 hI).flux_balance G.valid G.isFiniteMeasure_posMeasure
  simp only [h0, zero_mul, integral_zero] at h
  change 4 * Real.pi * G.bin ^ 2 * (1 - G.returned Iin) / 4
    + 4 * Real.pi * G.bout ^ 2 *
      (0 - 4 * ∫ q, max (faceMu q) 0 * Iout q ∂sphereFaceProb) / 4 = 0 at h
  have h1 := G.bin_pos
  have h2 : Real.pi * (G.bout ^ 2 * (4 * ∫ q, max (faceMu q) 0 * Iout q ∂sphereFaceProb)) =
      Real.pi * (G.bin ^ 2 * (1 - G.returned Iin)) := by linarith
  have h3 := mul_left_cancel₀ Real.pi_pos.ne' h2
  rw [StaticMetric.escaped, div_pow, div_mul_eq_mul_div, h3]
  field_simp

/-- **Theorem 5 (3), the diffusive upper bound.** For conservative scattering (`ω₀ ≡ 1`) and every
admissible solution, the escaped fraction is `T = 1 - A`, and it is at most `1` and at most
`4/(2 + 2 (b_in/b_out)² + 3 b_in² ∫ N² B χ_{tr,H}/r² dr)`. -/
theorem theorem5_part3 (hc : M.Conservative) (hI : G.IsSolution M I DI Iin Iout) :
    G.escaped Iout = 1 - G.returned Iin ∧ G.escaped Iout ≤ min 1 (G.diffusiveBound M) := by
  have h := escaped_eq_of_no_absorption G M (fun x => by simp [Medium.χa, hc x]) hI
  refine ⟨h, le_min ?_ ?_⟩
  · have h1 : 0 ≤ G.returned Iin := by
      refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
      filter_upwards [(shell_outgoing_nonneg G M hI).1] with q hq
      exact mul_nonneg (le_max_right _ _) hq
    linarith
  · rw [h]
    exact G.one_sub_returned_le M hc hI

/-- In the Schwarzschild metric with `Rin > 2M`, `N² B = √(1 - 2M/r)` on the shell. -/
theorem schwarzschild_N_sq_B (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) {r : ℝ}
    (hr : r ∈ Icc D.Rin D.Rout) :
    (D.schwarzschild m hin).N r ^ 2 * (D.schwarzschild m hin).B r = √(1 - 2 * m / r) := by
  have h : √(1 - 2 * m / r) ≠ 0 := ((D.schwarzschild m hin).N_pos r hr).ne'
  change √(1 - 2 * m / r) ^ 2 * (√(1 - 2 * m / r))⁻¹ = _
  field_simp

/-- `κ(r) = (r - 3M)/(B r (r - 2M))` in the Schwarzschild metric. -/
theorem schwarzschild_kappa (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) {r : ℝ}
    (hr : r ∈ Icc D.Rin D.Rout) :
    (D.schwarzschild m hin).kappa r =
      1 / (D.schwarzschild m hin).B r * ((r - 3 * m) / (r * (r - 2 * m))) := by
  have hr0 : 0 < r := D.Rin_pos.trans_le hr.1
  have h1 : 0 < r - 2 * m := by linarith [hr.1]
  have h2 : 1 - 2 * m / r = (r - 2 * m) / r := by field_simp
  have h3 : 0 < 1 - 2 * m / r := by rw [h2]; positivity
  have h4 : HasDerivAt (fun r => √(1 - 2 * m / r)) (2 * m / r ^ 2 / (2 * √(1 - 2 * m / r))) r := by
    refine HasDerivAt.sqrt ?_ h3.ne'
    have h5 := ((hasDerivAt_inv hr0.ne').const_mul (2 * m)).const_sub 1
    refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [div_eq_mul_inv]
    · field_simp
  have h6 : deriv (D.schwarzschild m hin).N r = 2 * m / r ^ 2 / (2 * √(1 - 2 * m / r)) := h4.deriv
  rw [StaticMetric.kappa, h6]
  congr 1
  change _ - _ / √(1 - 2 * m / r) = _
  rw [div_div, mul_assoc, Real.mul_self_sqrt h3.le, h2]
  field_simp
  ring

/-- **Theorem 5 (4), phase-space ceiling,** as printed, for solutions with `0 ≤ I ≤ 1`. No passive
medium exceeds the vacuum escape fraction. -/
theorem theorem5_part4 (hI : G.IsSolution M I DI Iin Iout)
    (h01 : ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1) :
    G.escaped Iout ≤ (G.besc / G.bin) ^ 2 :=
  G.escaped_le_ceiling M hI h01

/-- **Theorem 5 (4), vacuum equality,** as printed, for solutions with `0 ≤ I ≤ 1`. -/
theorem theorem5_part4_vacuum (hvac : ∀ x, M.χ x = 0) (hI : G.IsSolution M I DI Iin Iout)
    (h01 : ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1) :
    G.escaped Iout = (G.besc / G.bin) ^ 2 := by
  refine le_antisymm (theorem5_part4 G M hI h01) ?_
  rw [escaped_eq_of_no_absorption G M (fun x => by simp [Medium.χa, hvac x]) hI]
  exact theorem5_part2_vacuum G M hvac hI

/-- **Theorem 5 (4), combined ceiling for conservative media,** as printed, for solutions with `0 ≤
I ≤ 1`. -/
theorem theorem5_combined (hc : M.Conservative) (hI : G.IsSolution M I DI Iin Iout)
    (h01 : ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1) :
    G.escaped Iout ≤ min ((G.besc / G.bin) ^ 2) (G.diffusiveBound M) :=
  le_min (theorem5_part4 G M hI h01) ((theorem5_part3 G M hc hI).2.trans (min_le_right _ _))

/-- **Interior positivity in the Schwarzschild metric** with `Rin > 2M`. For every
bounded measurable medium, every admissible solution with unit isotropic emission at `r = Rin` and
nothing incoming at `r = Rout` is non-negative almost everywhere. -/
theorem schwarzschild_positivity (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin)
    (hI : (D.schwarzschild m hin).IsSolution M I DI Iin Iout) :
    ∀ᵐ q ∂(D.schwarzschild m hin).phase, 0 ≤ I q := by
  set G := D.schwarzschild m hin with hG
  have hF : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 - 3 * m) * p.2 := by fun_prop
  refine (G.data_solution_iff.2 hI).nonneg G.valid G.isFiniteMeasure_posMeasure G.data_w0_pos
    G.data_wL_pos zero_le_one le_rfl ⟨_, _, _, _, G.core_profile hF, ?_⟩
  filter_upwards [G.geodesicStream_profile_ae hF, G.ae_region, G.ae_radialMu_ne_zero]
    with q h1 hq hμ
  have hr : ‖q.1‖ ∈ Icc D.Rin D.Rout := ⟨hq.1.le, hq.2.le⟩
  have hr0 : 0 < ‖q.1‖ := D.Rin_pos.trans_le hr.1
  have hr2 : 0 < ‖q.1‖ - 2 * m := by linarith [hr.1]
  have hB : 0 < G.B ‖q.1‖ := G.B_pos _ hr
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 - 3 * m) * p.2)
      ((‖q.1‖ - 3 * m) • ContinuousLinearMap.snd ℝ ℝ ℝ
        + radialMu q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) (‖q.1‖, radialMu q.1 q.2) := by
    have e1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - 3 * m) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (‖q.1‖, radialMu q.1 q.2) := hasFDerivAt_fst.sub_const (3 * m)
    have e2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (‖q.1‖, radialMu q.1 q.2) := hasFDerivAt_snd
    exact e1.fun_mul e2
  have hμ1 : radialMu q.1 q.2 ^ 2 ≤ 1 := radialMu_sq_le_one q.1 q.2
  rw [h1, StaticMetric.profileDeriv, h2.fderiv, schwarzschild_kappa D hin hr]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have h3 : 0 < radialMu q.1 q.2 * (radialMu q.1 q.2 / G.B ‖q.1‖) := by
    rw [← mul_div_assoc]
    exact div_pos (mul_self_pos.2 hμ) hB
  have h4 : 0 ≤ (‖q.1‖ - 3 * m) * (1 / G.B ‖q.1‖ * ((‖q.1‖ - 3 * m) / (‖q.1‖ * (‖q.1‖ - 2 * m)))
      * (1 - radialMu q.1 q.2 ^ 2)) := by
    have h5 : (‖q.1‖ - 3 * m) * (1 / G.B ‖q.1‖ *
        ((‖q.1‖ - 3 * m) / (‖q.1‖ * (‖q.1‖ - 2 * m))) * (1 - radialMu q.1 q.2 ^ 2)) =
        (‖q.1‖ - 3 * m) ^ 2 / (G.B ‖q.1‖ * (‖q.1‖ * (‖q.1‖ - 2 * m)))
          * (1 - radialMu q.1 q.2 ^ 2) := by
      field_simp
    rw [h5]
    exact mul_nonneg (by positivity) (sub_nonneg.2 hμ1)
  linarith

end RadiativeBounds
