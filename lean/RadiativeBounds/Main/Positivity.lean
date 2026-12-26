-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Theorem5
public import RadiativeBounds.Transport.Existence

/-!
# Positivity in shells for arbitrary non-negative incoming data

The statements of the setup section. The outgoing traces are non-negative in every static
spherically symmetric metric. The interior intensity is non-negative when no null geodesics are
trapped, as in flat space and in the Schwarzschild metric outside `2M`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- For a non-trapping shell the coefficient `κ` has the sign of `r - r₀`. -/
theorem StaticMetric.NonTrapping.exists_kappa_sign {G : StaticMetric} (hG : G.NonTrapping) :
    ∃ r₀ : ℝ, ∀ r ∈ Ioo G.Rin G.Rout, 0 ≤ (r - r₀) * G.kappa r := by
  obtain ⟨r₀, hr₀, hanti, hmono⟩ := hG
  refine ⟨r₀, fun r hr => ?_⟩
  have hrI := Ioo_subset_Icc_self hr
  have hr0 : 0 < r := G.Rin_pos.trans hr.1
  have hN := G.N_pos r hrI
  have hB := G.B_pos r hrI
  have hb : ∀ s ∈ Icc G.Rin G.Rout, 0 ≤ G.b s := fun s hs =>
    (div_pos (G.Rin_pos.trans_le hs.1) (G.N_pos s hs)).le
  have hd := G.hasDerivAt_b_sq hr
  have hpos : 0 < r ^ 2 * (G.B r / G.N r ^ 2) * 2 := by positivity
  rcases lt_trichotomy r r₀ with h | h | h
  · have h1 : AntitoneOn (fun s => G.b s ^ 2) (Icc G.Rin r₀) := fun s hs t ht hst =>
      pow_le_pow_left₀ (hb t ⟨ht.1, ht.2.trans hr₀.2⟩) (hanti hs ht hst) 2
    have h2 : Icc G.Rin r₀ ∈ 𝓝 r := Icc_mem_nhds hr.1 h
    have h3 := h1.derivWithin_nonpos (x := r)
    rw [derivWithin_of_mem_nhds h2, hd.deriv] at h3
    have h4 : G.kappa r ≤ 0 := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_pos hpos hneg]
    nlinarith
  · simp [h]
  · have h1 : MonotoneOn (fun s => G.b s ^ 2) (Icc r₀ G.Rout) := fun s hs t ht hst =>
      pow_le_pow_left₀ (hb s ⟨hr₀.1.trans hs.1, hs.2⟩) (hmono hs ht hst) 2
    have h2 : Icc r₀ G.Rout ∈ 𝓝 r := Icc_mem_nhds h hr.2
    have h3 := h1.derivWithin_nonneg (x := r)
    rw [derivWithin_of_mem_nhds h2, hd.deriv] at h3
    have h4 : 0 ≤ G.kappa r := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_pos_of_neg hpos hneg]
    nlinarith

/-- The function `(r - r₀) μ` increases along almost every ray of a non-trapping shell. -/
theorem StaticMetric.NonTrapping.escape {G : StaticMetric} (hG : G.NonTrapping) :
    ∃ v Dv v0 vL, G.data.Core v Dv v0 vL ∧ ∀ᵐ q ∂G.data.P, 0 < Dv q := by
  obtain ⟨r₀, hsign⟩ := hG.exists_kappa_sign
  have hF : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 - r₀) * p.2 := by fun_prop
  refine ⟨_, _, _, _, G.core_profile hF, ?_⟩
  filter_upwards [G.geodesicStream_profile_ae hF, G.ae_region, G.ae_radialMu_ne_zero]
    with q h1 hq hμ
  have hB : 0 < G.B ‖q.1‖ := G.B_pos _ ⟨hq.1.le, hq.2.le⟩
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 - r₀) * p.2)
      ((‖q.1‖ - r₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
        + radialMu q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) (‖q.1‖, radialMu q.1 q.2) := by
    have e1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - r₀) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (‖q.1‖, radialMu q.1 q.2) := hasFDerivAt_fst.sub_const r₀
    have e2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (‖q.1‖, radialMu q.1 q.2) := hasFDerivAt_snd
    exact e1.fun_mul e2
  have hμ1 : radialMu q.1 q.2 ^ 2 ≤ 1 := radialMu_sq_le_one q.1 q.2
  rw [h1, StaticMetric.profileDeriv, h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have h3 : 0 < radialMu q.1 q.2 * (radialMu q.1 q.2 / G.B ‖q.1‖) := by
    rw [← mul_div_assoc]
    exact div_pos (mul_self_pos.2 hμ) hB
  have h4 := mul_nonneg (hsign _ hq) (sub_nonneg.2 hμ1)
  linarith

/-- Flat space is non-trapping. -/
theorem Shell.flat_nonTrapping (D : Shell) : D.flat.NonTrapping := by
  have h1 : D.flat.b = id := by
    funext r
    simp [StaticMetric.b, Shell.flat]
  refine ⟨D.Rin, ⟨le_rfl, D.Rin_lt_Rout.le⟩, ?_, ?_⟩
  · have h2 : (Icc D.flat.Rin D.Rin).Subsingleton := by
      change (Icc D.Rin D.Rin).Subsingleton
      simp
    exact h2.antitoneOn _
  · rw [h1]
    exact monotoneOn_id

/-- The Schwarzschild metric with `Rin > 2M` is non-trapping. -/
theorem Shell.schwarzschild_nonTrapping (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) :
    (D.schwarzschild m hin).NonTrapping := by
  set G := D.schwarzschild m hin with hG
  have hsq : ∀ r ∈ Icc D.Rin D.Rout, G.b r ^ 2 = r ^ 3 / (r - 2 * m) := fun r hr => by
    have hr0 : 0 < r := D.Rin_pos.trans_le hr.1
    have h1 : 0 < r - 2 * m := by linarith [hr.1]
    have h2 : 1 - 2 * m / r = (r - 2 * m) / r := by field_simp
    have h3 : G.b r = r / √(1 - 2 * m / r) := rfl
    rw [h3, div_pow, Real.sq_sqrt (by rw [h2]; positivity), h2]
    field_simp
  have hb : ∀ r ∈ Icc D.Rin D.Rout, 0 ≤ G.b r := fun r hr =>
    (div_pos (D.Rin_pos.trans_le hr.1) (G.N_pos r hr)).le
  -- the difference of the values of `r³/(r - 2m)` at two radii
  have hdiff : ∀ s ∈ Icc D.Rin D.Rout, ∀ t ∈ Icc D.Rin D.Rout,
      G.b t ^ 2 - G.b s ^ 2 = (t - s) *
        (s * t * (s + t) - 2 * m * (s ^ 2 + s * t + t ^ 2)) / ((s - 2 * m) * (t - 2 * m)) :=
    fun s hs t ht => by
      have h1 : s - 2 * m ≠ 0 := by linarith [hs.1]
      have h2 : t - 2 * m ≠ 0 := by linarith [ht.1]
      rw [hsq s hs, hsq t ht]
      field_simp
      ring
  set r₀ := max D.Rin (min (3 * m) D.Rout) with hr₀
  have hr₀I : r₀ ∈ Icc D.Rin D.Rout :=
    ⟨le_max_left _ _, max_le D.Rin_lt_Rout.le (min_le_right _ _)⟩
  refine ⟨r₀, hr₀I, fun s hs t ht hst => ?_, fun s hs t ht hst => ?_⟩
  · have hs' : s ∈ Icc D.Rin D.Rout := ⟨hs.1, hs.2.trans hr₀I.2⟩
    have ht' : t ∈ Icc D.Rin D.Rout := ⟨ht.1, ht.2.trans hr₀I.2⟩
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    have ht3 : t ≤ 3 * m := by
      have hs1 : D.Rin ≤ s := hs.1
      rcases le_max_iff.1 ht.2 with h | h
      · linarith
      · exact h.trans (min_le_left _ _)
    refine (pow_le_pow_iff_left₀ (hb t ht') (hb s hs') two_ne_zero).1 ?_
    have h1 : 0 < s - 2 * m := by linarith [hs'.1]
    have h2 : 0 < t - 2 * m := by linarith [ht'.1]
    have hs0 : 0 < s := D.Rin_pos.trans_le hs'.1
    have hm : 0 ≤ m := by linarith
    have h3 : s * t * (s + t) - 2 * m * (s ^ 2 + s * t + t ^ 2) ≤ 0 := by
      nlinarith [mul_pos hs0 h1, mul_pos hs0 h2, mul_nonneg hm (sq_nonneg (t - s)),
        mul_nonneg hs0.le (sub_nonneg.2 ht3), mul_pos h1 h2]
    have h4 := hdiff s hs' t ht'
    have h5 : (t - s) * (s * t * (s + t) - 2 * m * (s ^ 2 + s * t + t ^ 2)) /
        ((s - 2 * m) * (t - 2 * m)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) h3)
        (by positivity)
    linarith
  · have hs' : s ∈ Icc D.Rin D.Rout := ⟨hr₀I.1.trans hs.1, hs.2⟩
    have ht' : t ∈ Icc D.Rin D.Rout := ⟨hr₀I.1.trans ht.1, ht.2⟩
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hs3 : 3 * m ≤ s := by
      have h1 : min (3 * m) D.Rout ≤ s := (le_max_right _ _).trans hs.1
      rcases min_le_iff.1 h1 with h | h
      · exact h
      · linarith [ht'.2]
    refine (pow_le_pow_iff_left₀ (hb s hs') (hb t ht') two_ne_zero).1 ?_
    have h1 : 0 < s - 2 * m := by linarith [hs'.1]
    have h2 : 0 < t - 2 * m := by linarith [ht'.1]
    have hs0 : 0 < s := D.Rin_pos.trans_le hs'.1
    have h3 : 0 ≤ s * t * (s + t) - 2 * m * (s ^ 2 + s * t + t ^ 2) := by
      rcases le_total 0 m with hm | hm
      · nlinarith [mul_pos hs0 h1, mul_pos hs0 h2, mul_nonneg hm (sq_nonneg (t - s)),
          mul_nonneg hs0.le (sub_nonneg.2 hs3), mul_pos h1 h2, mul_nonneg hm hs0.le]
      · have ht0 : 0 < t := hs0.trans hlt
        have h6 : 0 ≤ -m * (s ^ 2 + s * t + t ^ 2) :=
          mul_nonneg (neg_nonneg.2 hm) (by positivity)
        have h7 : 0 ≤ s * t * (s + t) := by positivity
        linarith
    have h4 := hdiff s hs' t ht'
    have h5 : 0 ≤ (t - s) * (s * t * (s + t) - 2 * m * (s ^ 2 + s * t + t ^ 2)) /
        ((s - 2 * m) * (t - 2 * m)) :=
      div_nonneg (mul_nonneg (by linarith) h3) (by positivity)
    linarith

/-- **Outgoing traces for arbitrary non-negative incoming data** are non-negative in every static
spherically symmetric metric, trapped null geodesics or not. -/
theorem shell_outgoing_nonneg_of_nonneg_data (G : StaticMetric) (M : Medium E3)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hW : G.W2 I DI Iin Iout)
    (heq : ∀ᵐ q ∂G.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q)
    (h0 : ∀ᵐ q ∂sphereFaceProb, 0 < faceMu q → 0 ≤ Iin q)
    (hL : ∀ᵐ q ∂sphereFaceProb, faceMu q < 0 → 0 ≤ Iout q) :
    (∀ᵐ q ∂sphereFaceProb, 0 ≤ Iin q) ∧ ∀ᵐ q ∂sphereFaceProb, 0 ≤ Iout q := by
  have hs : ∀ᵐ q ∂G.data.P, 0 ≤ DI q + M.collision I q := by
    change ∀ᵐ q ∂G.phase, _
    filter_upwards [heq] with q hq
    refine le_of_eq ?_
    simp only [Medium.collision, Medium.χs] at hq ⊢
    linarith
  obtain ⟨n0, nL⟩ := (G.data_W_iff.2 hW).outgoing_nonneg G.valid G.isFiniteMeasure_posMeasure M
    hs h0 hL
  constructor
  · filter_upwards [n0 G.data_w0_pos, ae_faceMu_ne_zero] with q q1 q2 using q1 q2
  · filter_upwards [nL G.data_wL_pos, ae_faceMu_ne_zero] with q q1 q2 using q1 q2

/-- **Interior positivity for arbitrary non-negative incoming data** in a non-trapping metric. -/
theorem nonTrapping_positivity (G : StaticMetric) (hG : G.NonTrapping) (M : Medium E3)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hW : G.W2 I DI Iin Iout)
    (heq : ∀ᵐ q ∂G.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q)
    (h0 : ∀ᵐ q ∂sphereFaceProb, 0 < faceMu q → 0 ≤ Iin q)
    (hL : ∀ᵐ q ∂sphereFaceProb, faceMu q < 0 → 0 ≤ Iout q) :
    ∀ᵐ q ∂G.phase, 0 ≤ I q := by
  have hs : ∀ᵐ q ∂G.data.P, 0 ≤ DI q + M.collision I q := by
    change ∀ᵐ q ∂G.phase, _
    filter_upwards [heq] with q hq
    refine le_of_eq ?_
    simp only [Medium.collision, Medium.χs] at hq ⊢
    linarith
  exact (G.data_W_iff.2 hW).nonneg_of_escape G.valid G.isFiniteMeasure_posMeasure M
    G.data_w0_pos G.data_wL_pos hs h0 hL hG.escape

/-- **Maximum principle** in a non-trapping metric, for example the Schwarzschild metric with
`Rin > 2M`: every admissible solution with unit emission has values in `[0, 1]`. -/
theorem nonTrapping_maximum_principle (G : StaticMetric) (hG : G.NonTrapping) (M : Medium E3)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout) :
    ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1 :=
  (G.data_solution_iff.2 hI).mem_Icc G.valid G.isFiniteMeasure_posMeasure
    (fun _ _ _ _ hW h1 h2 h3 => hW.nonneg_of_escape G.valid G.isFiniteMeasure_posMeasure M
      G.data_w0_pos G.data_wL_pos h1 h2 h3 hG.escape) le_rfl zero_le_one
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

/-- **Uniqueness** in a non-trapping metric: two admissible solutions agree almost everywhere. -/
theorem nonTrapping_solution_unique (G : StaticMetric) (hG : G.NonTrapping) (M : Medium E3)
    {I DI J DJ : E3 × S2 → ℝ} {Iin Iout Jin Jout : S2 × S2 → ℝ}
    (hI : G.IsSolution M I DI Iin Iout) (hJ : G.IsSolution M J DJ Jin Jout) : I =ᵐ[G.phase] J :=
  (G.data_solution_iff.2 hI).ae_unique G.valid G.isFiniteMeasure_posMeasure
    (fun _ _ _ _ hW h1 h2 h3 => hW.nonneg_of_escape G.valid G.isFiniteMeasure_posMeasure M
      G.data_w0_pos G.data_wL_pos h1 h2 h3 hG.escape) (G.data_solution_iff.2 hJ)

end RadiativeBounds
