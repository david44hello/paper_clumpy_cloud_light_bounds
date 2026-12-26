-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1
public import RadiativeBounds.Transport.ImpactTrial
public import RadiativeBounds.Transport.ShellRadial

/-!
# The escape lower bound in a curved shell

The dual inequality is evaluated at the odd functions `sgn(μ) h(b(r)² (1 - μ²))` of the impact
parameter, which are constant along null geodesics. Their collision energy is at most
`2π ∫ τ_GR(√s) h(s)² ds`. The profile `h = 1/(2 + τ_GR)` gives the bound. It is reached as a
limit of smooth profiles.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

variable (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}

/-! ### The coefficient `χ_*` -/

/-- The coefficient `χ (1 - ω₀ min(0, inf g_ℓ))`. -/
def chiStar (M : Medium E3) (x : E3) : ℝ := M.χ x * (1 - M.ω₀ x * M.gMinOdd1 x)

theorem gMinOdd1_mem (x : E3) : M.gMinOdd1 x ∈ Icc (-1 : ℝ) 0 :=
  ⟨le_min (by norm_num) (le_ciInf fun k => (M.g_mem (2 * k + 1) x).1), min_le_left _ _⟩

theorem measurable_chiStar : Measurable (chiStar M) :=
  M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul M.measurable_gMinOdd1))

theorem chiStar_nonneg (x : E3) : 0 ≤ chiStar M x := by
  obtain ⟨h1, h2⟩ := gMinOdd1_mem M x
  exact mul_nonneg (M.χ_nonneg x) (by nlinarith [(M.ω₀_mem x).1])

theorem exists_chiStar_le : ∃ C, 0 ≤ C ∧ ∀ x, chiStar M x ≤ C := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  have hC0 : 0 ≤ C := (M.χ_nonneg 0).trans (hC 0)
  refine ⟨C * 2, by positivity, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := gMinOdd1_mem M x
  obtain ⟨h3, h4⟩ := M.ω₀_mem x
  exact mul_le_mul (hC x) (by nlinarith) (by nlinarith) hC0

theorem measurable_shellChiStar : Measurable (shellChiStar M) := by
  have h : StronglyMeasurable fun p : ℝ × S2 => chiStar M (p.1 • (p.2 : E3)) :=
    ((measurable_chiStar M).comp (measurable_smul_sphere.comp measurable_swap)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := sphereProb)).measurable

theorem shellChiStar_nonneg (r : ℝ) : 0 ≤ shellChiStar M r :=
  integral_nonneg fun _ => chiStar_nonneg M _

theorem shellChiStar_le {C : ℝ} (hC : ∀ x, chiStar M x ≤ C) (r : ℝ) : shellChiStar M r ≤ C := by
  have h : ‖∫ n : S2, chiStar M (r • (n : E3)) ∂sphereProb‖ ≤ C * sphereProb.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (chiStar_nonneg M _)]
      exact hC _)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

/-! ### The slant depth as a function of `s = b²` -/

namespace StaticMetric

theorem tauGR_nonneg (b : ℝ) : 0 ≤ G.tauGR (shellChiStar M) b :=
  intervalIntegral.integral_nonneg G.Rin_lt_Rout.le fun r hr =>
    div_nonneg (mul_nonneg (shellChiStar_nonneg M r) (G.B_pos r hr).le) (Real.sqrt_nonneg _)

/-- The integrand of the slant depth, for `s = b²`, with measurable coefficients. -/
def slantKernel (χs β Bc : ℝ → ℝ) (r s : ℝ) : ℝ := χs r * Bc r / √(1 - s / β r)

theorem tauGR_eq {χs β Bc : ℝ → ℝ} (hβ : ∀ r ∈ Icc G.Rin G.Rout, β r = G.b r ^ 2)
    (hB : ∀ r ∈ Icc G.Rin G.Rout, Bc r = G.B r) {s : ℝ} (hs : 0 ≤ s) :
    G.tauGR χs √s = ∫ r in Ioo G.Rin G.Rout, slantKernel χs β Bc r s := by
  rw [tauGR, intervalIntegral.integral_of_le G.Rin_lt_Rout.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr' := Ioo_subset_Icc_self hr
  have hr0 := (G.pos_of_mem hr').ne'
  have hN := (G.N_pos r hr').ne'
  have e : G.N r ^ 2 * √s ^ 2 / r ^ 2 = s / β r := by
    rw [Real.sq_sqrt hs, hβ r hr', b]
    field_simp
  simp only [slantKernel, hB r hr', e]

theorem measurable_slantKernel {χs β Bc : ℝ → ℝ} (h1 : Measurable χs) (h2 : Measurable β)
    (h3 : Measurable Bc) : Measurable fun p : ℝ × ℝ => slantKernel χs β Bc p.1 p.2 := by
  unfold slantKernel
  exact ((h1.comp measurable_fst).mul (h3.comp measurable_fst)).div
    ((measurable_const.sub (measurable_snd.div (h2.comp measurable_fst))).sqrt)

/-- Below the escape parameter the integrand is bounded. -/
theorem slantKernel_le {χs β Bc : ℝ → ℝ} (hβ : ∀ r ∈ Icc G.Rin G.Rout, β r = G.b r ^ 2)
    (hχ0 : ∀ r, 0 ≤ χs r) {Cχ CB : ℝ} (hχ : ∀ r, χs r ≤ Cχ)
    (hB : ∀ r, |Bc r| ≤ CB) {e s r : ℝ} (he : e ^ 2 < G.besc ^ 2) (hs : s ≤ e ^ 2)
    (hr : r ∈ Icc G.Rin G.Rout) :
    |slantKernel χs β Bc r s| ≤ Cχ * CB / √(1 - e ^ 2 / G.besc ^ 2) := by
  have h0 := G.besc_pos
  have h1 : G.besc ^ 2 ≤ G.b r ^ 2 := pow_le_pow_left₀ h0.le (G.besc_le hr) 2
  have h2 : 0 < 1 - e ^ 2 / G.besc ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact he
  have h3 : s / β r ≤ e ^ 2 / G.besc ^ 2 := by
    rw [hβ r hr]
    rcases le_or_gt s 0 with h | h
    · exact (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans (by positivity)
    · exact div_le_div₀ (sq_nonneg _) hs (by positivity) h1
  have hC0 : 0 ≤ Cχ := (hχ0 r).trans (hχ r)
  have hCB : 0 ≤ CB := (abs_nonneg _).trans (hB r)
  rw [slantKernel, abs_div, abs_mul, abs_of_nonneg (hχ0 r), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div₀ (by positivity) (mul_le_mul (hχ r) (hB r) (abs_nonneg _) hC0)
    (Real.sqrt_pos.2 h2) (Real.sqrt_le_sqrt (by linarith))

/-! ### The collision energy of the trial function -/

variable {G} {β h : ℝ → ℝ} {a e : ℝ}

/-- The mean square of the trial function at fixed radius. -/
def impactSquare (β h : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, h (β r * (1 - t ^ 2)) ^ 2

theorem measurable_impactSquare (hβ : Continuous β) (hh : Continuous h) :
    Measurable (impactSquare β h) := by
  have h1 : StronglyMeasurable fun p : ℝ × ℝ => h (β p.1 * (1 - p.2 ^ 2)) ^ 2 :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => h (β p.1 * (1 - p.2 ^ 2)) ^ 2).stronglyMeasurable
  exact (h1.integral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable

theorem impactSquare_bound {C : ℝ} (hC : ∀ s, |h s| ≤ C) (r : ℝ) : |impactSquare β h r| ≤ C ^ 2 := by
  have h1 : ‖impactSquare β h r‖ ≤ C ^ 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2)
  simpa using h1

/-- The collision energy at fixed position. -/
theorem IsImpactTrial.energy_slice (hd : G.IsImpactTrial β h a e) {x : E3} (hx : x ∈ G.region) :
    ∫ Ω : S2, impactProfile β h a (‖x‖, radialMu x Ω) *
        M.collision (fun q => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) (x, Ω) ∂sphereProb ≤
      chiStar M x * impactSquare β h ‖x‖ := by
  have hr := G.region_subset_closedRegion hx
  have hr0 : ‖x‖ ≠ 0 := (G.pos_of_mem hr).ne'
  have hn : ‖unitVec x‖ = 1 := by
    rw [unitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0]
  obtain ⟨n, hne⟩ : ∃ n : S2, (n : E3) = unitVec x := ⟨⟨unitVec x, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
  obtain ⟨C, hC⟩ := hd.bounded_h
  set H : ℝ → ℝ := fun t => impactProfile β h a (‖x‖, t) with hH
  have hHc : Continuous H :=
    (contDiff_impactProfile hd.contDiff_β hd.contDiff_h a).continuous.comp (by fun_prop)
  have hHb : ∃ C, ∀ t, |H t| ≤ C := ⟨1 * C, fun t => by
    rw [hH]
    simp only [impactProfile, abs_mul]
    exact mul_le_mul (abs_smoothSign_le _ _) (hC _) (abs_nonneg _) zero_le_one⟩
  have hHodd : ∀ t, H (-t) = -H t := fun t => impactProfile_neg β h a ‖x‖ t
  have hprof : MemLp (fun Ω : S2 => H ⟪(n : E3), (Ω : E3)⟫) 2 sphereProb :=
    memLp_profile n hHc.measurable hHb
  have hmu : ∀ Ω : S2, radialMu x Ω = ⟪(n : E3), (Ω : E3)⟫ := fun Ω => by rw [radialMu, hne]
  have h1 := M.integral_mul_collision_slice x (φ := fun Ω : S2 => H ⟪(n : E3), (Ω : E3)⟫)
    (f := fun q => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) hprof (by
      simp only [hmu]
      exact hprof)
  have h2 := M.zonal_scatter_ge_one x n hHc.measurable hHb hHodd
  have h3 : ∫ Ω : S2, H ⟪(n : E3), (Ω : E3)⟫ ^ 2 ∂sphereProb = impactSquare β h ‖x‖ := by
    have hc : Continuous fun t => h (β ‖x‖ * (1 - t ^ 2)) ^ 2 := by
      have := hd.contDiff_h.continuous
      fun_prop
    have e1 : ∀ Ω : S2, H ⟪(n : E3), (Ω : E3)⟫ ^ 2 =
        (fun t => h (β ‖x‖ * (1 - t ^ 2)) ^ 2) ⟪(n : E3), (Ω : E3)⟫ := fun Ω => hd.profile_sq hr _
    simp only [e1]
    rw [integral_continuous_inner_sphereProb n hc, half_integral_even hc fun t => by rw [neg_sq]]
    rfl
  simp only [hmu] at h1 ⊢
  refine h1.le.trans ?_
  have h4 : ∫ Ω : S2, H ⟪(n : E3), (Ω : E3)⟫ * H ⟪(n : E3), (Ω : E3)⟫ ∂sphereProb =
      impactSquare β h ‖x‖ := by
    rw [← h3]
    simp only [pow_two]
  have h5 : M.gMinOdd1 x * impactSquare β h ‖x‖ ≤
      ∫ Ω : S2, H ⟪(n : E3), (Ω : E3)⟫ * sphereConv (M.p x)
        (fun Ω : S2 => H ⟪(n : E3), (Ω : E3)⟫) Ω ∂sphereProb := by
    rw [← h3]
    exact h2
  change M.χ x * ((∫ Ω : S2, H ⟪(n : E3), (Ω : E3)⟫ * H ⟪(n : E3), (Ω : E3)⟫ ∂sphereProb)
      - M.ω₀ x * ∫ Ω : S2, H ⟪(n : E3), (Ω : E3)⟫ * sphereConv (M.p x)
        (fun Ω : S2 => H ⟪(n : E3), (Ω : E3)⟫) Ω ∂sphereProb) ≤ _
  rw [h4, chiStar, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (M.χ_nonneg x)
  have h6 := mul_le_mul_of_nonneg_left h5 (M.ω₀_mem x).1
  linarith

/-- The collision energy of the trial function in polar coordinates. -/
theorem IsImpactTrial.energy_le_radial (hd : G.IsImpactTrial β h a e) :
    G.data.energy M (fun q => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) ≤
      ∫ r in Ioo G.Rin G.Rout, G.polarDensity r * (shellChiStar M r * impactSquare β h r) := by
  have hfin := G.isFiniteMeasure_posMeasure
  obtain ⟨C, hC⟩ := hd.bounded_h
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_chiStar_le M
  have hSm := measurable_impactSquare hd.contDiff_β.continuous hd.contDiff_h.continuous
  have hLp : MemLp (fun q : E3 × S2 => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) 2
      (G.posMeasure.prod sphereProb) :=
    (G.W_profile (contDiff_impactProfile hd.contDiff_β hd.contDiff_h a)).memLp
  have hsf : SFinite G.data.m := G.valid.sFinite_m
  have hi : Integrable (fun q : E3 × S2 => impactProfile β h a (‖q.1‖, radialMu q.1 q.2) *
      M.collision (fun q => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) q)
      (G.posMeasure.prod sphereProb) :=
    MemLp.integrable_mul hLp (M.memLp_collision (m := G.posMeasure) hLp)
  have hj : Integrable (fun x : E3 => chiStar M x * impactSquare β h ‖x‖) G.posMeasure := by
    refine Integrable.of_bound ((measurable_chiStar M).mul
      (hSm.comp measurable_norm)).aestronglyMeasurable (Cχ * C ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chiStar_nonneg M x)]
    exact mul_le_mul (hCχ x) (impactSquare_bound hC _) (abs_nonneg _) hCχ0
  have h1 : G.data.energy M (fun q => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) =
      ∫ x, ∫ Ω, impactProfile β h a (‖x‖, radialMu x Ω) *
        M.collision (fun q => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) (x, Ω)
          ∂sphereProb ∂G.posMeasure := integral_prod _ hi
  rw [h1]
  refine (integral_mono_ae hi.integral_prod_left hj ?_).trans (le_of_eq ?_)
  · filter_upwards [G.ae_mem_region] with x hx
    exact hd.energy_slice M hx
  · rw [G.integral_posMeasure hj]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 := G.pos_of_mem (Ioo_subset_Icc_self hr)
    simp only [norm_smul_sphere hr0, integral_mul_const]
    rfl

/-- The collision energy in terms of the slant depth. -/
theorem IsImpactTrial.energy_le (hd : G.IsImpactTrial β h a e) :
    G.data.energy M (fun q => impactProfile β h a (‖q.1‖, radialMu q.1 q.2)) ≤
      2 * Real.pi * ∫ s in Ioo 0 (e ^ 2), G.tauGR (shellChiStar M) √s * h s ^ 2 := by
  refine (hd.energy_le_radial M).trans (le_of_eq ?_)
  obtain ⟨C, hC⟩ := hd.bounded_h
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_chiStar_le M
  obtain ⟨Bc, hBc, ⟨CB, hCB⟩, hBe⟩ := G.exists_continuous_bounded_eqOn G.contDiffOn_B.continuousOn
  have hχm := measurable_shellChiStar M
  have hβm := hd.contDiff_β.continuous.measurable
  have hhm := hd.contDiff_h.continuous.measurable
  have he : e ^ 2 < G.besc ^ 2 := hd.lt_besc.trans_le
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg a]))
  set K := fun r s => slantKernel (shellChiStar M) β Bc r s with hK
  have hKm : Measurable fun p : ℝ × ℝ => K p.1 p.2 :=
    measurable_slantKernel hχm hβm hBc.measurable
  -- the mean square as an integral over the impact parameter
  have h1 : ∀ r ∈ Ioo G.Rin G.Rout,
      G.polarDensity r * (shellChiStar M r * impactSquare β h r) =
        2 * Real.pi * ∫ s in Ioo 0 (e ^ 2), K r s * h s ^ 2 := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have hb := G.b_pos hr'
    have hle : e ^ 2 ≤ G.b r ^ 2 := he.le.trans (pow_le_pow_left₀ G.besc_pos.le (G.besc_le hr') 2)
    have e1 : impactSquare β h r =
        ∫ s in Ioo 0 (e ^ 2), h s ^ 2 / (2 * G.b r ^ 2 * √(1 - s / G.b r ^ 2)) := by
      rw [impactSquare, hd.β_eq r hr', integral_impact hb fun s => h s ^ 2]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_right hle) fun s hs => ?_)
      have h2 : e ^ 2 ≤ s := by
        by_contra hlt
        exact hs.2 ⟨hs.1.1, not_le.1 hlt⟩
      rw [hd.h_zero s h2]
      simp
    rw [e1, G.polarDensity_eq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    simp only [hK, slantKernel, hBe hr', hd.β_eq r hr']
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_const_mul]
  congr 1
  -- Fubini
  have hint : Integrable (fun p : ℝ × ℝ => K p.1 p.2 * h p.2 ^ 2)
      ((volume.restrict (Ioo G.Rin G.Rout)).prod (volume.restrict (Ioo 0 (e ^ 2)))) := by
    refine Integrable.of_bound (hKm.mul ((hhm.comp measurable_snd).pow_const 2)).aestronglyMeasurable
      (Cχ * CB / √(1 - e ^ 2 / G.besc ^ 2) * C ^ 2) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have k1 := G.slantKernel_le (Bc := Bc) hd.β_eq (shellChiStar_nonneg M) (shellChiStar_le M hCχ) hCB
      he hp.2.2.le (Ioo_subset_Icc_self hp.1)
    exact mul_le_mul k1 (pow_le_pow_left₀ (abs_nonneg _) (hC _) 2) (by positivity)
      ((abs_nonneg _).trans k1)
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [integral_mul_const, G.tauGR_eq hd.β_eq hBe hs.1.le]

/-! ### The dual bound for smooth profiles -/

theorem IsImpactTrial.half_eq (hd : G.IsImpactTrial β h a e) {r : ℝ} (hr : r ∈ Icc G.Rin G.Rout) :
    4 * Real.pi * G.b r ^ 2 * G.data.half (fun q => impactProfile β h a (r, faceMu q)) =
        2 * Real.pi * ∫ s in Ioo 0 (e ^ 2), h s ∧
      4 * Real.pi * G.b r ^ 2 * G.data.half (fun q => impactProfile β h a (r, faceMu q) ^ 2) =
        2 * Real.pi * ∫ s in Ioo 0 (e ^ 2), h s ^ 2 := by
  have hb := G.b_pos hr
  have he : e ^ 2 < G.besc ^ 2 := hd.lt_besc.trans_le
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg a]))
  have hle : e ^ 2 ≤ G.b r ^ 2 := he.le.trans (pow_le_pow_left₀ G.besc_pos.le (G.besc_le hr) 2)
  have hc : Continuous fun t : ℝ => impactProfile β h a (r, t) :=
    (contDiff_impactProfile hd.contDiff_β hd.contDiff_h a).continuous.comp (by fun_prop)
  have hsub : ∀ f : ℝ → ℝ, (∀ s, e ^ 2 ≤ s → f s = 0) →
      ∫ s in Ioo 0 (G.b r ^ 2), f s = ∫ s in Ioo 0 (e ^ 2), f s := fun f hf =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_right hle) fun s hs => hf s (by
        by_contra hlt
        exact hs.2 ⟨hs.1.1, not_le.1 hlt⟩)
  constructor
  · rw [G.half_profile hc, ← hsub h hd.h_zero]
    have e1 : ∫ t in Ioo (0 : ℝ) 1, t * impactProfile β h a (r, t) =
        ∫ t in Ioo (0 : ℝ) 1, t * h (G.b r ^ 2 * (1 - t ^ 2)) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        simp only [hd.profile_pos hr ht.1.le, hd.β_eq r hr]
    rw [e1, integral_mul_impact hb]
    field_simp
    ring
  · rw [G.half_profile (g := fun t => impactProfile β h a (r, t) ^ 2) (hc.pow 2),
      ← hsub (fun s => h s ^ 2) fun s hs => by rw [hd.h_zero s hs]; simp]
    have e1 : ∫ t in Ioo (0 : ℝ) 1, t * impactProfile β h a (r, t) ^ 2 =
        ∫ t in Ioo (0 : ℝ) 1, t * h (G.b r ^ 2 * (1 - t ^ 2)) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ => by
        simp only [hd.profile_sq hr, hd.β_eq r hr]
    rw [e1, integral_mul_impact hb fun s => h s ^ 2]
    field_simp
    ring

/-- The dual inequality at the trial function. -/
theorem IsImpactTrial.dual (hd : G.IsImpactTrial β h a e) (hI : G.IsSolution M I DI Iin Iout) :
    2 * (∫ s in Ioo 0 (e ^ 2), h s) - 2 * (∫ s in Ioo 0 (e ^ 2), h s ^ 2)
        - ∫ s in Ioo 0 (e ^ 2), G.tauGR (shellChiStar M) √s * h s ^ 2 ≤
      G.bin ^ 2 * (1 - G.returned Iin) / 2 := by
  have hF := contDiff_impactProfile hd.contDiff_β hd.contDiff_h a
  have hW := G.W_profile hF
  have hneg : ∀ q : S2 × S2, faceMu (q.1, -q.2) = -faceMu q := fun q => G.valid.c_neg q.1 q.2
  have hQ : G.data.DualEnergyEven M (G.profileDeriv (impactProfile β h a)) 0 := by
    intro f hf _
    have h0 : ∫ q, f q * G.profileDeriv (impactProfile β h a) q ∂G.data.P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [G.ae_region] with q hq
      rw [hd.profileDeriv_eq_zero hq, mul_zero]
      rfl
    rw [h0, mul_zero, add_zero]
    exact G.valid.energy_nonneg M hf
  have key := (G.data_solution_iff.2 hI).dual_bound G.valid hW
    (.of_eq (funext fun q => by
      simp only [parity, radialMu_neg, impactProfile_neg, Pi.neg_apply]))
    (.of_eq (funext fun q => by
      simp only [parity, hneg, impactProfile_neg, Pi.neg_apply]))
    (.of_eq (funext fun q => by
      simp only [parity, hneg, impactProfile_neg, Pi.neg_apply])) hQ
  have hE := hd.energy_le M
  obtain ⟨i1, i2⟩ := hd.half_eq (left_mem_Icc.2 G.Rin_lt_Rout.le)
  obtain ⟨-, o2⟩ := hd.half_eq (right_mem_Icc.2 G.Rin_lt_Rout.le)
  change 2 * (4 * Real.pi * G.b G.Rin ^ 2 * 1 * G.data.half _ - G.data.wL * 0 * _) - _ - 0
    - 4 * Real.pi * G.b G.Rin ^ 2 * G.data.half _ - 4 * Real.pi * G.b G.Rout ^ 2 * G.data.half _ ≤
      4 * Real.pi * G.bin ^ 2 * (1 * (1 - G.returned Iin) / 4)
        + G.data.wL * (0 * (0 - G.data.outL Iout) / 4) at key
  rw [mul_one, i1, i2, o2] at key
  have h1 : 2 * Real.pi * (2 * (∫ s in Ioo 0 (e ^ 2), h s) - 2 * (∫ s in Ioo 0 (e ^ 2), h s ^ 2)
        - ∫ s in Ioo 0 (e ^ 2), G.tauGR (shellChiStar M) √s * h s ^ 2) ≤
      2 * Real.pi * (G.bin ^ 2 * (1 - G.returned Iin) / 2) := by linarith
  exact le_of_mul_le_mul_left h1 (by positivity)

/-! ### The optimal profile -/

variable (G)

/-- `2 + τ_GR(√s)` as a measurable function of `s`, bounded below `b_esc²`. -/
theorem exists_measurable_depth :
    ∃ σ : ℝ → ℝ, Measurable σ ∧ (∀ s, 0 ≤ s → σ s = 2 + G.tauGR (shellChiStar M) √s) ∧
      ∀ e : ℝ, e ^ 2 < G.besc ^ 2 → ∃ C, ∀ s ∈ Ioo 0 (e ^ 2), |σ s| ≤ C := by
  obtain ⟨β, hβ, hβe⟩ := G.exists_contDiff_b_sq
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_chiStar_le M
  obtain ⟨Bc, hBc, ⟨CB, hCB⟩, hBe⟩ := G.exists_continuous_bounded_eqOn G.contDiffOn_B.continuousOn
  have hKm := measurable_slantKernel (measurable_shellChiStar M) hβ.continuous.measurable
    hBc.measurable
  refine ⟨fun s => 2 + ∫ r in Ioo G.Rin G.Rout, slantKernel (shellChiStar M) β Bc r s,
    measurable_const.add (hKm.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioo G.Rin G.Rout))).measurable,
    fun s hs => by simp only [G.tauGR_eq hβe hBe hs], fun e he => ?_⟩
  refine ⟨2 + Cχ * CB / √(1 - e ^ 2 / G.besc ^ 2) * volume.real (Ioo G.Rin G.Rout),
    fun s hs => (abs_add_le _ _).trans (add_le_add (by norm_num) ?_)⟩
  exact norm_setIntegral_le_of_norm_le_const (f := fun r => slantKernel (shellChiStar M) β Bc r s)
    measure_Ioo_lt_top fun r hr =>
      G.slantKernel_le hβe (shellChiStar_nonneg M) (shellChiStar_le M hCχ) hCB he hs.2.le
        (Ioo_subset_Icc_self hr)

variable {G}

/-- The bound with the optimal profile, cut off at `e² < b_esc²`. -/
theorem integral_optimal_le (hI : G.IsSolution M I DI Iin Iout) {σ : ℝ → ℝ} (hσm : Measurable σ)
    (hσe : ∀ s, 0 ≤ s → σ s = 2 + G.tauGR (shellChiStar M) √s)
    (hσb : ∀ e : ℝ, e ^ 2 < G.besc ^ 2 → ∃ C, ∀ s ∈ Ioo 0 (e ^ 2), |σ s| ≤ C)
    {e : ℝ} (he0 : 0 < e) (he : e < G.besc) :
    ∫ s in Ioo 0 (e ^ 2), 1 / σ s ≤ G.bin ^ 2 * (1 - G.returned Iin) / 2 := by
  obtain ⟨β, hβ, hβe⟩ := G.exists_contDiff_b_sq
  have hbesc := G.besc_pos
  obtain ⟨d, hed, hd⟩ := exists_between he
  have hd0 : 0 < d := he0.trans hed
  have hed2 : e ^ 2 < d ^ 2 := pow_lt_pow_left₀ hed he0.le two_ne_zero
  have hd2 : d ^ 2 < G.besc ^ 2 := pow_lt_pow_left₀ hd hd0.le two_ne_zero
  have hσ2 : ∀ s, 0 ≤ s → 2 ≤ σ s := fun s hs => by
    rw [hσe s hs]
    linarith [G.tauGR_nonneg M √s]
  obtain ⟨C, hC⟩ := hσb d hd2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (e ^ 2) ⟨by positivity, hed2⟩)
  -- the parameter of the smooth sign
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ d ^ 2 < G.besc ^ 2 * (1 - a ^ 2) := by
    have h1 : 0 < (1 - d ^ 2 / G.besc ^ 2) / 2 := by
      have : d ^ 2 / G.besc ^ 2 < 1 := (div_lt_one (by positivity)).2 hd2
      linarith
    refine ⟨√((1 - d ^ 2 / G.besc ^ 2) / 2), Real.sqrt_pos.2 h1, ?_⟩
    rw [Real.sq_sqrt h1.le]
    have h2 : G.besc ^ 2 * (1 - (1 - d ^ 2 / G.besc ^ 2) / 2) = (G.besc ^ 2 + d ^ 2) / 2 := by
      field_simp
      ring
    rw [h2]
    linarith
  set μ' := volume.restrict (Ioo 0 (d ^ 2)) with hμ'
  -- the target profile
  set f : ℝ → ℝ := (Ioo 0 (e ^ 2)).indicator fun s => 1 / σ s with hf
  have hfm : Measurable f := (measurable_const.div hσm).indicator measurableSet_Ioo
  have hfin : ∀ s ∈ Ioo 0 (e ^ 2), f s = 1 / σ s := fun s hs => indicator_of_mem hs _
  have hfout : ∀ s ∉ Ioo 0 (e ^ 2), f s = 0 := fun s hs => indicator_of_notMem hs _
  have hfb : ∀ s, |f s| ≤ 1 := fun s => by
    by_cases hs : s ∈ Ioo 0 (e ^ 2)
    · have h1 := hσ2 s hs.1.le
      rw [hfin s hs, abs_of_nonneg (by positivity), div_le_one (by linarith)]
      linarith
    · rw [hfout s hs, abs_zero]
      exact zero_le_one
  have hfL : MemLp f 2 μ' := MemLp.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall hfb)
  -- the cut-off
  set ψ : ℝ → ℝ := fun s => Real.smoothTransition ((d ^ 2 - s) / (d ^ 2 - e ^ 2)) with hψ
  have hde : 0 < d ^ 2 - e ^ 2 := sub_pos.2 hed2
  have hψc : ContDiff ℝ 1 ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hψ1 : ∀ s, s ≤ e ^ 2 → ψ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div hde).2 (by linarith))
  have hψ0 : ∀ s, d ^ 2 ≤ s → ψ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hde.le)
  have hψb : ∀ s, |ψ s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  -- smooth approximations
  choose g hgs hgc hgf using fun n : ℕ =>
    hfL.exist_eLpNorm_sub_le (by norm_num) one_le_two (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have t0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have t1 : Tendsto (fun n => eLpNorm (g n - f) 2 μ') atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t0 (fun _ => zero_le)
      fun n => ?_
    simp only
    rw [← eLpNorm_neg, neg_sub]
    exact hgf n
  choose Cg hCg using fun n => (hgc n).continuous.bounded_above_of_compact_support (hgs n)
  set k : ℕ → ℝ → ℝ := fun n s => ψ s * g n s with hk
  have hkc : ∀ n, ContDiff ℝ 1 (k n) := fun n =>
    hψc.mul ((hgc n).of_le (by exact_mod_cast le_top))
  have hkb : ∀ n s, |k n s| ≤ 1 * Cg n := fun n s => by
    rw [hk, abs_mul]
    exact mul_le_mul (hψb s) (hCg n s) (abs_nonneg _) zero_le_one
  have htrial : ∀ n, G.IsImpactTrial β (k n) a d := fun n =>
    ⟨hβ, hβe, hkc n, ⟨_, hkb n⟩, ha0, ha, fun s hs => by rw [hk]; simp only [hψ0 s hs, zero_mul]⟩
  have hkL : ∀ n, MemLp (k n) 2 μ' := fun n =>
    MemLp.of_bound (hkc n).continuous.aestronglyMeasurable _ (Eventually.of_forall (hkb n))
  have t2 : Tendsto (fun n => eLpNorm (k n - f) 2 μ') atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le_mul 1 (fun n => ((hkL n).sub hfL).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun s => ?_) t1
    have h1 : ψ s * f s = f s := by
      by_cases hs : s ∈ Ioo 0 (e ^ 2)
      · rw [hψ1 s hs.2.le, one_mul]
      · rw [hfout s hs, mul_zero]
    have h2 : (k n - f) s = ψ s * (g n s - f s) := by
      rw [Pi.sub_apply, hk, mul_sub, h1]
    rw [h2, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hψb s) (abs_nonneg _)
  -- the products with `σ`
  have hσae : ∀ᵐ s ∂μ', |σ s| ≤ C :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hC)
  have hmul : ∀ {u : ℝ → ℝ}, MemLp u 2 μ' → MemLp (fun s => u s * σ s) 2 μ' := fun hu =>
    memLp_two_mul_bdd hu hσm.aestronglyMeasurable hσae
  have t3 : Tendsto (fun n => eLpNorm ((fun s => k n s * σ s) - fun s => f s * σ s) 2 μ') atTop
      (𝓝 0) := by
    refine tendsto_eLpNorm_of_le_mul (Real.toNNReal C)
      (fun n => ((hmul (hkL n)).sub (hmul hfL)).aestronglyMeasurable) (fun n => ?_) t2
    filter_upwards [hσae] with s hs
    rw [Real.coe_toNNReal C hC0, Pi.sub_apply, ← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have l1 := tendsto_integral_mul_const (g := fun _ => (2 : ℝ)) hfL (memLp_const 2) hkL t2
  have l2 := tendsto_integral_mul hfL (hmul hfL) hkL (fun n => hmul (hkL n)) t2 t3
  -- the inequality for each profile
  have hle : ∀ n, (∫ s, k n s * 2 ∂μ') - ∫ s, k n s * (k n s * σ s) ∂μ' ≤
      G.bin ^ 2 * (1 - G.returned Iin) / 2 := by
    intro n
    refine le_trans (le_of_eq ?_) ((htrial n).dual M hI)
    have i1 : Integrable (fun s => k n s ^ 2) μ' := (hkL n).integrable_sq
    have i2 : Integrable (fun s => k n s * (k n s * σ s)) μ' :=
      MemLp.integrable_mul (hkL n) (hmul (hkL n))
    have e1 : ∀ s ∈ Ioo 0 (d ^ 2), G.tauGR (shellChiStar M) √s * k n s ^ 2 =
        k n s * (k n s * σ s) - 2 * k n s ^ 2 := fun s hs => by
      rw [hσe s hs.1.le]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo e1, integral_sub i2 (i1.const_mul 2),
      integral_const_mul, integral_mul_const]
    ring
  have hlim := le_of_tendsto' (l1.sub l2) hle
  refine le_trans (le_of_eq ?_) hlim
  have i3 : Integrable (fun s => f s * 2) μ' := (hfL.integrable one_le_two).mul_const 2
  have i4 : Integrable (fun s => f s * (f s * σ s)) μ' := MemLp.integrable_mul hfL (hmul hfL)
  rw [← integral_sub i3 i4]
  have e2 : ∀ s, f s * 2 - f s * (f s * σ s) = f s := fun s => by
    by_cases hs : s ∈ Ioo 0 (e ^ 2)
    · have h1 : σ s ≠ 0 := by linarith [hσ2 s hs.1.le]
      rw [hfin s hs]
      field_simp
      norm_num
    · rw [hfout s hs]
      ring
  simp only [e2]
  rw [hf, hμ', setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hed2.le)]

/-- The void-safe lower bound of the escaped fraction. -/
theorem escape_lower_bound (hI : G.IsSolution M I DI Iin Iout) :
    (G.besc / G.bin) ^ 2 *
        (∫ u in (0 : ℝ)..1, 2 / (2 + G.tauGR (shellChiStar M) (G.besc * √u))) ≤
      1 - G.returned Iin := by
  obtain ⟨σ, hσm, hσe, hσb⟩ := G.exists_measurable_depth M
  have hbesc := G.besc_pos
  have hbin := G.bin_pos
  have hσ2 : ∀ s, 0 ≤ s → 2 ≤ σ s := fun s hs => by
    rw [hσe s hs]
    linarith [G.tauGR_nonneg M √s]
  -- a bounded version of the optimal profile
  set w : ℝ → ℝ := fun s => 1 / max (σ s) 2 with hw
  have hwm : Measurable w := measurable_const.div (hσm.max measurable_const)
  have hwb : ∀ s, |w s| ≤ 1 := fun s => by
    have h1 : 2 ≤ max (σ s) 2 := le_max_right _ _
    rw [hw, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hwe : ∀ s, 0 ≤ s → w s = 1 / σ s := fun s hs => by
    rw [hw]
    simp only [max_eq_left (hσ2 s hs)]
  have hwi : ∀ c d, IntervalIntegrable w volume c d := fun c d =>
    ⟨integrable_of_bounded_measurable hwm.aestronglyMeasurable (Eventually.of_forall hwb),
      integrable_of_bounded_measurable hwm.aestronglyMeasurable (Eventually.of_forall hwb)⟩
  have hcont : Continuous fun x => ∫ s in (0 : ℝ)..x, w s :=
    intervalIntegral.continuous_primitive hwi 0
  have hF : ∫ s in (0 : ℝ)..G.besc ^ 2, w s ≤ G.bin ^ 2 * (1 - G.returned Iin) / 2 := by
    have ht : Tendsto (fun e : ℝ => ∫ s in (0 : ℝ)..e ^ 2, w s) (𝓝[<] G.besc)
        (𝓝 (∫ s in (0 : ℝ)..G.besc ^ 2, w s)) :=
      ((hcont.comp (continuous_pow 2)).tendsto G.besc).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hbesc] with e he
    rw [intervalIntegral.integral_of_le (sq_nonneg e), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun s hs => hwe s hs.1.le]
    exact integral_optimal_le M hI hσm hσe hσb he.1 he.2
  have hsub : ∫ u in (0 : ℝ)..1, 2 / (2 + G.tauGR (shellChiStar M) (G.besc * √u)) =
      (G.besc ^ 2)⁻¹ * (2 * ∫ s in (0 : ℝ)..G.besc ^ 2, w s) := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun s => 2 * w s)
      (pow_ne_zero 2 hbesc.ne')
    rw [mul_zero, mul_one, smul_eq_mul] at h1
    rw [← intervalIntegral.integral_const_mul 2, ← h1]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    have h2 : 0 ≤ G.besc ^ 2 * u := mul_nonneg (sq_nonneg _) hu.1
    have h3 : √(G.besc ^ 2 * u) = G.besc * √u := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbesc.le]
    simp only [hwe _ h2, hσe _ h2, h3]
    ring
  rw [hsub]
  calc (G.besc / G.bin) ^ 2 * ((G.besc ^ 2)⁻¹ * (2 * ∫ s in (0 : ℝ)..G.besc ^ 2, w s))
      = 2 / G.bin ^ 2 * ∫ s in (0 : ℝ)..G.besc ^ 2, w s := by field_simp
    _ ≤ 2 / G.bin ^ 2 * (G.bin ^ 2 * (1 - G.returned Iin) / 2) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ = 1 - G.returned Iin := by field_simp

end StaticMetric

end RadiativeBounds
