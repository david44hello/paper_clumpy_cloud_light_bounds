-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Support.IntervalExtension
public import RadiativeBounds.Support.FlowIntegral

/-!
# Null rays in a neighbourhood of a spherical shell

The metric functions of a static shell are continued to a slightly larger shell, and the generator
of the null geodesics is multiplied by a cut-off that vanishes outside the larger shell. The
result is a `C¹` field with compact support on positions times directions. The square of the
impact parameter `r² (|Ω|² - μ²)/N²` and the length `|Ω|` are constant along its rays. A ray that
leaves the shell with an impact parameter below `r/N(r)` on the added layer never comes back.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace RadiativeBounds

/-- The square of the impact parameter, `(|x|² |Ω|² - (x·Ω)²)/N(|x|)²`. -/
def impactSq (N : ℝ → ℝ) (p : E3 × E3) : ℝ :=
  (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - ⟪p.1, p.2⟫ ^ 2) / N ‖p.1‖ ^ 2

/-- Metric functions on a shell `a ≤ |x| ≤ b`, continued to all radii, with cut-off functions `ρ`
of the radius and `θ` of the direction. -/
structure RayCoeffs where
  /-- lapse -/
  N : ℝ → ℝ
  /-- radial metric function -/
  B : ℝ → ℝ
  /-- cut-off in the radius -/
  ρ : ℝ → ℝ
  /-- cut-off in the direction -/
  θ : E3 → ℝ
  /-- inner radius -/
  a : ℝ
  /-- outer radius -/
  b : ℝ
  a_pos : 0 < a
  contDiff_N : ContDiff ℝ 2 N
  contDiff_B : ContDiff ℝ 1 B
  contDiff_ρ : ContDiff ℝ 1 ρ
  contDiff_θ : ContDiff ℝ 1 θ
  N_pos : ∀ r ∈ Icc a b, 0 < N r
  B_pos : ∀ r ∈ Icc a b, 0 < B r
  ρ_nonneg : ∀ r, 0 ≤ ρ r
  θ_nonneg : ∀ Ω, 0 ≤ θ Ω
  tsupport_ρ : tsupport ρ ⊆ Icc a b
  compact_θ : HasCompactSupport θ

namespace RayCoeffs

variable (C : RayCoeffs)

/-- `κ(r) = (1/B) (1/r - N'/N)`. -/
def kappa (r : ℝ) : ℝ := (1 / C.B r) * (1 / r - deriv C.N r / C.N r)

/-- The generator of the null geodesics, for directions of any length. -/
def ray (p : E3 × E3) : E3 × E3 :=
  ((⟪unitVec p.1, p.2⟫ / C.B ‖p.1‖) • unitVec p.1 + (p.2 - ⟪unitVec p.1, p.2⟫ • unitVec p.1),
    (C.kappa ‖p.1‖ - 1 / ‖p.1‖) • (‖p.2‖ ^ 2 • unitVec p.1 - ⟪unitVec p.1, p.2⟫ • p.2))

/-- The generator of the null geodesics times the cut-off functions. -/
def field (p : E3 × E3) : E3 × E3 := (C.ρ ‖p.1‖ * C.θ p.2) • C.ray p

theorem field_eq_zero {p : E3 × E3} (hp : ‖p.1‖ ∉ Icc C.a C.b) : C.field p = 0 := by
  have h : C.ρ ‖p.1‖ = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (C.tsupport_ρ h)
  simp [field, h]

theorem contDiff_field : ContDiff ℝ 1 C.field := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : ‖p.1‖ ∈ tsupport C.ρ
  · have hr := C.tsupport_ρ hp
    have hr0 : 0 < ‖p.1‖ := C.a_pos.trans_le hr.1
    have hx : p.1 ≠ 0 := norm_pos_iff.1 hr0
    have h1 : ContDiffAt ℝ 1 (fun q : E3 × E3 => ‖q.1‖) p :=
      (contDiffAt_norm ℝ hx).comp p contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun q : E3 × E3 => unitVec q.1) p :=
      (h1.inv hr0.ne').smul contDiffAt_fst
    have hm : ContDiffAt ℝ 1 (fun q : E3 × E3 => ⟪unitVec q.1, q.2⟫) p :=
      h2.inner ℝ contDiffAt_snd
    have hB : ContDiffAt ℝ 1 (fun q : E3 × E3 => C.B ‖q.1‖) p :=
      C.contDiff_B.contDiffAt.comp p h1
    have hN : ContDiffAt ℝ 1 (fun q : E3 × E3 => C.N ‖q.1‖) p :=
      (C.contDiff_N.of_le (by norm_num)).contDiffAt.comp p h1
    have hdN : ContDiff ℝ 1 (deriv C.N) := by
      have h3 : ContDiff ℝ (1 + 1) C.N := by
        have := C.contDiff_N
        norm_num
        exact this
      exact (contDiff_succ_iff_deriv.1 h3).2.2
    have hN' : ContDiffAt ℝ 1 (fun q : E3 × E3 => deriv C.N ‖q.1‖) p :=
      hdN.contDiffAt.comp p h1
    have hB0 := (C.B_pos _ hr).ne'
    have hN0 := (C.N_pos _ hr).ne'
    have hinv : ContDiffAt ℝ 1 (fun q : E3 × E3 => 1 / ‖q.1‖) p :=
      contDiffAt_const.div h1 hr0.ne'
    have hk : ContDiffAt ℝ 1 (fun q : E3 × E3 => C.kappa ‖q.1‖) p :=
      (contDiffAt_const.div hB hB0).mul (hinv.sub (hN'.div hN hN0))
    have hn2 : ContDiffAt ℝ 1 (fun q : E3 × E3 => ‖q.2‖ ^ 2) p :=
      (contDiff_norm_sq ℝ).contDiffAt.comp p contDiffAt_snd
    have hray : ContDiffAt ℝ 1 C.ray p :=
      (((hm.div hB hB0).smul h2).add (contDiffAt_snd.sub (hm.smul h2))).prodMk
        ((hk.sub hinv).smul ((hn2.smul h2).sub (hm.smul contDiffAt_snd)))
    exact ((C.contDiff_ρ.contDiffAt.comp p h1).mul
      (C.contDiff_θ.contDiffAt.comp p contDiffAt_snd)).smul hray
  · have h1 : Tendsto (fun q : E3 × E3 => ‖q.1‖) (𝓝 p) (𝓝 ‖p.1‖) :=
      (continuous_norm.comp continuous_fst).continuousAt
    have h2 := h1.eventually (notMem_tsupport_iff_eventuallyEq.1 hp)
    refine (contDiffAt_const (c := (0 : E3 × E3))).congr_of_eventuallyEq (h2.mono fun q hq => ?_)
    have hq' : C.ρ ‖q.1‖ = 0 := hq
    simp [field, hq']

theorem hasCompactSupport_field : HasCompactSupport C.field := by
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : E3) C.b).prod C.compact_θ)
    fun p hp => ?_
  by_cases h1 : ‖p.1‖ ∈ Icc C.a C.b
  · have h2 : p.2 ∉ tsupport C.θ := fun h => hp ⟨by simpa using h1.2, h⟩
    simp [field, image_eq_zero_of_notMem_tsupport h2]
  · exact C.field_eq_zero h1

/-- A curve that follows the field, and that rests for all times if it does so once. -/
structure IsRay (p : ℝ → E3 × E3) : Prop where
  hasDerivAt : ∀ s, HasDerivAt p (C.field (p s)) s
  stationary : ∀ s, C.field (p s) = 0 → ∀ t, p t = p s

/-- The derivatives of `|x|`, of `x·Ω` and of `|Ω|²` along a ray. -/
theorem hasDerivAt_along {p : ℝ → E3 × E3} {s : ℝ} (hp : HasDerivAt p (C.field (p s)) s)
    (hr : ‖(p s).1‖ ∈ Icc C.a C.b) :
    HasDerivAt (fun t => ‖(p t).1‖)
      (C.ρ ‖(p s).1‖ * C.θ (p s).2 * (⟪(p s).1, (p s).2⟫ / (‖(p s).1‖ * C.B ‖(p s).1‖))) s ∧
    HasDerivAt (fun t => ⟪(p t).1, (p t).2⟫)
      (C.ρ ‖(p s).1‖ * C.θ (p s).2 *
        ((⟪(p s).1, (p s).2⟫ / ‖(p s).1‖) ^ 2 / C.B ‖(p s).1‖ + C.kappa ‖(p s).1‖ * ‖(p s).1‖ *
          (‖(p s).2‖ ^ 2 - (⟪(p s).1, (p s).2⟫ / ‖(p s).1‖) ^ 2))) s ∧
    HasDerivAt (fun t => ‖(p t).2‖ ^ 2) 0 s := by
  have hx' : HasDerivAt (fun t => (p t).1) (C.field (p s)).1 s :=
    (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt s hp
  have hΩ' : HasDerivAt (fun t => (p t).2) (C.field (p s)).2 s :=
    (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt s hp
  have hr0 : 0 < ‖(p s).1‖ := C.a_pos.trans_le hr.1
  have hB0 := (C.B_pos _ hr).ne'
  have e1 : (C.field (p s)).1 = (C.ρ ‖(p s).1‖ * C.θ (p s).2) • (C.ray (p s)).1 := rfl
  have e2 : (C.field (p s)).2 = (C.ρ ‖(p s).1‖ * C.θ (p s).2) • (C.ray (p s)).2 := rfl
  have hm : ⟪unitVec (p s).1, (p s).2⟫ = ⟪(p s).1, (p s).2⟫ / ‖(p s).1‖ := by
    rw [unitVec, real_inner_smul_left, div_eq_inv_mul]
  have hnx : ⟪(p s).1, unitVec (p s).1⟫ = ‖(p s).1‖ := by
    rw [unitVec, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hnΩ : ⟪(p s).2, unitVec (p s).1⟫ = ⟪(p s).1, (p s).2⟫ / ‖(p s).1‖ := by
    rw [real_inner_comm, hm]
  have h1 : ⟪(p s).1, (C.ray (p s)).1⟫ = ⟪(p s).1, (p s).2⟫ / C.B ‖(p s).1‖ := by
    simp only [ray, inner_add_right, inner_sub_right, real_inner_smul_right, hm, hnx]
    field_simp
    ring
  have h2 : ⟪(p s).1, (C.ray (p s)).2⟫ = (C.kappa ‖(p s).1‖ - 1 / ‖(p s).1‖) * ‖(p s).1‖ *
      (‖(p s).2‖ ^ 2 - (⟪(p s).1, (p s).2⟫ / ‖(p s).1‖) ^ 2) := by
    simp only [ray, inner_sub_right, real_inner_smul_right, hm, hnx]
    field_simp
  have h3 : ⟪(p s).2, (C.ray (p s)).1⟫ = (⟪(p s).1, (p s).2⟫ / ‖(p s).1‖) ^ 2 / C.B ‖(p s).1‖ +
      (‖(p s).2‖ ^ 2 - (⟪(p s).1, (p s).2⟫ / ‖(p s).1‖) ^ 2) := by
    simp only [ray, inner_add_right, inner_sub_right, real_inner_smul_right, hm, hnΩ,
      real_inner_self_eq_norm_sq]
    field_simp
  have h4 : ⟪(p s).2, (C.ray (p s)).2⟫ = 0 := by
    simp only [ray, inner_sub_right, real_inner_smul_right, hm, hnΩ,
      real_inner_self_eq_norm_sq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h5 := (hx'.norm_sq).sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h5
    refine h5.congr_deriv ?_
    rw [e1, real_inner_smul_right, h1]
    field_simp
  · refine (hx'.inner ℝ hΩ').congr_deriv ?_
    rw [e1, e2, real_inner_smul_right, real_inner_smul_left, h2,
      real_inner_comm (p s).2 (C.ray (p s)).1, h3]
    field_simp
    ring
  · refine hΩ'.norm_sq.congr_deriv ?_
    rw [e2, real_inner_smul_right, h4]
    simp

/-- The impact parameter is constant along a ray. -/
theorem hasDerivAt_impactSq {p : ℝ → E3 × E3} {s : ℝ} (hp : HasDerivAt p (C.field (p s)) s)
    (hr : ‖(p s).1‖ ∈ Icc C.a C.b) : HasDerivAt (fun t => impactSq C.N (p t)) 0 s := by
  obtain ⟨h1, h2, h3⟩ := C.hasDerivAt_along hp hr
  have hr0 : 0 < ‖(p s).1‖ := C.a_pos.trans_le hr.1
  have hB0 := (C.B_pos _ hr).ne'
  have hN0 := (C.N_pos _ hr).ne'
  have hN : HasDerivAt C.N (deriv C.N ‖(p s).1‖) ‖(p s).1‖ :=
    (C.contDiff_N.differentiable (by norm_num) _).hasDerivAt
  have h4 := hN.comp s h1
  have h5 := (((h1.pow 2).mul h3).sub (h2.pow 2)).div (h4.pow 2) (pow_ne_zero 2 hN0)
  refine h5.congr_deriv ?_
  simp only [kappa, Function.comp, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

namespace IsRay

variable {C} {p : ℝ → E3 × E3}

theorem impactSq_eq (hp : C.IsRay p) (s : ℝ) :
    impactSq C.N (p s) = impactSq C.N (p 0) ∧ ‖(p s).2‖ = ‖(p 0).2‖ := by
  by_cases hout : ∃ t, ‖(p t).1‖ ∉ Icc C.a C.b
  · obtain ⟨t, ht⟩ := hout
    have h := hp.stationary t (C.field_eq_zero ht)
    rw [h s, h 0]
    exact ⟨rfl, rfl⟩
  · push Not at hout
    constructor
    · have h1 := fun t => C.hasDerivAt_impactSq (hp.hasDerivAt t) (hout t)
      exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
        (fun t => (h1 t).deriv) s 0
    · have h1 := fun t => (C.hasDerivAt_along (hp.hasDerivAt t) (hout t)).2.2
      have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
        (fun t => (h1 t).deriv) s 0
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- A ray that starts outwards (`σ = 1`) or inwards (`σ = -1`) at the radius `R₀`, with an impact
parameter below `r/N(r)` for all radii `r` further on, stays on that side of `R₀`. -/
theorem stays (hp : C.IsRay p) {σ R₀ : ℝ} (hΩ : ‖(p 0).2‖ = 1)
    (hR : σ * R₀ ≤ σ * ‖(p 0).1‖) (hm : 0 < σ * ⟪(p 0).1, (p 0).2⟫)
    (hh : ∀ r ∈ Icc C.a C.b, σ * R₀ ≤ σ * r → impactSq C.N (p 0) < (r / C.N r) ^ 2)
    {s : ℝ} (hs : 0 ≤ s) : σ * R₀ ≤ σ * ‖(p s).1‖ := by
  by_cases hout : ∃ t, ‖(p t).1‖ ∉ Icc C.a C.b
  · obtain ⟨t, ht⟩ := hout
    have h := hp.stationary t (C.field_eq_zero ht)
    rw [h s, ← h 0]
    exact hR
  push Not at hout
  have hd := fun t => C.hasDerivAt_along (hp.hasDerivAt t) (hout t)
  have hr0 : ∀ t, 0 < ‖(p t).1‖ := fun t => C.a_pos.trans_le (hout t).1
  have hMc : Continuous fun t => σ * ⟪(p t).1, (p t).2⟫ :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun t => (hd t).2.1.continuousAt)
  have hmono : ∀ t, 0 ≤ t → (∀ y ∈ Ioo 0 t, 0 < σ * ⟪(p y).1, (p y).2⟫) →
      σ * R₀ ≤ σ * ‖(p t).1‖ := by
    intro t ht hpos
    refine hR.trans ?_
    have h1 : ∀ y, HasDerivAt (fun y => σ * ‖(p y).1‖) _ y := fun y => (hd y).1.const_mul σ
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun y _ => (h1 y).continuousAt.continuousWithinAt)
      (fun y _ => (h1 y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    rw [interior_Icc] at hy
    rw [(h1 y).deriv]
    have h2 : 0 ≤ σ * ⟪(p y).1, (p y).2⟫ / (‖(p y).1‖ * C.B ‖(p y).1‖) :=
      div_nonneg (hpos y hy).le (mul_pos (hr0 y) (C.B_pos _ (hout y))).le
    have h3 := mul_nonneg (mul_nonneg (C.ρ_nonneg ‖(p y).1‖) (C.θ_nonneg (p y).2)) h2
    refine h3.trans_eq ?_
    ring
  refine hmono s hs fun y hy => ?_
  by_contra hneg
  rw [not_lt] at hneg
  set S : Set ℝ := Icc 0 y ∩ {t | σ * ⟪(p t).1, (p t).2⟫ ≤ 0} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le hMc continuous_const)
  obtain ⟨t, ⟨ht, ht0⟩, hleast⟩ := hSc.exists_isLeast ⟨y, ⟨hy.1.le, le_rfl⟩, hneg⟩
  have hbefore : ∀ z ∈ Ico 0 t, 0 < σ * ⟪(p z).1, (p z).2⟫ := by
    intro z hz
    by_contra hz'
    exact (hleast ⟨⟨hz.1, hz.2.le.trans ht.2⟩, not_lt.1 hz'⟩).not_gt hz.2
  have hRt := hmono t ht.1 fun z hz => hbefore z ⟨hz.1.le, hz.2⟩
  have himp := hh _ (hout t) hRt
  obtain ⟨hI, hnorm⟩ := hp.impactSq_eq t
  have hne : σ * ⟪(p t).1, (p t).2⟫ ≠ 0 := by
    intro h0
    have hM : ⟪(p t).1, (p t).2⟫ = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h, zero_mul] at hm
        exact absurd hm (lt_irrefl _)
      · exact h
    rw [← hI, impactSq, hM, hnorm, hΩ, div_pow] at himp
    simp at himp
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' ht.1 hMc.continuousOn ⟨ht0, hm.le⟩
  have hz0' : σ * ⟪(p z).1, (p z).2⟫ = 0 := hz0
  have hzt : t ≤ z := hleast ⟨⟨hz.1, hz.2.trans ht.2⟩, hz0'.le⟩
  have : z = t := le_antisymm hz.2 hzt
  exact hne (this ▸ hz0')

end IsRay

end RayCoeffs

/-- The metric functions of a shell continue to a slightly larger shell, on which `r/N(r)` has
hardly dropped below its values at the two boundary radii. -/
theorem StaticMetric.exists_rayCoeffs (G : StaticMetric) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : RayCoeffs, C.a < G.Rin ∧ G.Rout < C.b ∧
      EqOn C.N G.N (Icc G.Rin G.Rout) ∧ EqOn C.B G.B (Icc G.Rin G.Rout) ∧
      (∀ r ∈ Icc G.Rin G.Rout, C.ρ r = 1) ∧ (∀ Ω, ‖Ω‖ = 1 → C.θ Ω = 1) ∧
      (∀ r ∈ Icc C.a C.b, G.Rout ≤ r → G.bout ^ 2 - δ < (r / C.N r) ^ 2) ∧
      ∀ r ∈ Icc C.a C.b, r ≤ G.Rin → G.bin ^ 2 - δ < (r / C.N r) ^ 2 := by
  have hlt := G.Rin_lt_Rout
  obtain ⟨N, hN, hNe⟩ := exists_contDiff_eqOn_Icc 2 hlt (by exact_mod_cast G.contDiffOn_N)
  obtain ⟨B, hB, hBe⟩ := exists_contDiff_eqOn_Icc 2 hlt (by exact_mod_cast G.contDiffOn_B)
  have hev : ∀ R ∈ Icc G.Rin G.Rout, ∃ ε > 0, ∀ r, |r - R| < ε →
      0 < r ∧ 0 < N r ∧ 0 < B r ∧ G.b R ^ 2 - δ < (r / N r) ^ 2 := by
    intro R hR
    have hNR : 0 < N R := by rw [hNe hR]; exact G.N_pos R hR
    have hBR : 0 < B R := by rw [hBe hR]; exact G.B_pos R hR
    have hR0 : 0 < R := G.Rin_pos.trans_le hR.1
    have h1 : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR0
    have h2 : ∀ᶠ r in 𝓝 R, 0 < N r := hN.continuous.continuousAt.eventually (lt_mem_nhds hNR)
    have h3 : ∀ᶠ r in 𝓝 R, 0 < B r := hB.continuous.continuousAt.eventually (lt_mem_nhds hBR)
    have h4 : ContinuousAt (fun r => (r / N r) ^ 2) R :=
      (continuousAt_id.div hN.continuous.continuousAt hNR.ne').pow 2
    have h5 : ∀ᶠ r in 𝓝 R, G.b R ^ 2 - δ < (r / N r) ^ 2 := by
      refine h4.eventually (lt_mem_nhds ?_)
      change (R / G.N R) ^ 2 - δ < (R / N R) ^ 2
      rw [hNe hR]
      linarith
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and (h3.and h5)))
    exact ⟨ε, hε, fun r hr => h6 (by rwa [Real.dist_eq])⟩
  obtain ⟨ε₁, hε₁, h1⟩ := hev G.Rin (left_mem_Icc.2 hlt.le)
  obtain ⟨ε₂, hε₂, h2⟩ := hev G.Rout (right_mem_Icc.2 hlt.le)
  set ε : ℝ := min ε₁ ε₂ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < ε₁ := by
    have := min_le_left ε₁ ε₂
    linarith [lt_min hε₁ hε₂]
  have hε2 : ε < ε₂ := by
    have := min_le_right ε₁ ε₂
    linarith [lt_min hε₁ hε₂]
  have hin : ∀ r ∈ Icc (G.Rin - ε) (G.Rout + ε), r ≤ G.Rin → |r - G.Rin| < ε₁ := by
    intro r hr hr'
    rw [abs_lt]
    constructor <;> linarith [hr.1]
  have hout : ∀ r ∈ Icc (G.Rin - ε) (G.Rout + ε), G.Rout ≤ r → |r - G.Rout| < ε₂ := by
    intro r hr hr'
    rw [abs_lt]
    constructor <;> linarith [hr.2]
  have hpos : ∀ r ∈ Icc (G.Rin - ε) (G.Rout + ε), 0 < N r ∧ 0 < B r := by
    intro r hr
    rcases le_total r G.Rin with h | h
    · have := h1 r (hin r hr h)
      exact ⟨this.2.1, this.2.2.1⟩
    rcases le_total G.Rout r with h' | h'
    · have := h2 r (hout r hr h')
      exact ⟨this.2.1, this.2.2.1⟩
    · rw [hNe ⟨h, h'⟩, hBe ⟨h, h'⟩]
      exact ⟨G.N_pos r ⟨h, h'⟩, G.B_pos r ⟨h, h'⟩⟩
  have ha : 0 < G.Rin - ε :=
    (h1 (G.Rin - ε) (hin _ ⟨le_rfl, by linarith⟩ (by linarith))).1
  let ρ : ContDiffBump ((G.Rin + G.Rout) / 2) :=
    ⟨(G.Rout - G.Rin) / 2, (G.Rout - G.Rin) / 2 + ε, by linarith, by linarith⟩
  let θ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨{ N := N, B := B, ρ := ρ, θ := θ, a := G.Rin - ε, b := G.Rout + ε, a_pos := ha,
            contDiff_N := by exact_mod_cast hN
            contDiff_B := hB.of_le (by norm_num)
            contDiff_ρ := ρ.contDiff
            contDiff_θ := θ.contDiff
            N_pos := fun r hr => (hpos r hr).1
            B_pos := fun r hr => (hpos r hr).2
            ρ_nonneg := fun r => ρ.nonneg
            θ_nonneg := fun Ω => θ.nonneg
            tsupport_ρ := ?_
            compact_θ := θ.hasCompactSupport }, by simpa using hε0, by simpa using hε0, hNe, hBe,
          fun r hr => ?_, fun Ω hΩ => ?_, fun r hr hr' => (h2 r (hout r hr hr')).2.2.2,
          fun r hr hr' => (h1 r (hin r hr hr')).2.2.2⟩
  · rw [ρ.tsupport_eq, Real.closedBall_eq_Icc]
    refine Icc_subset_Icc ?_ ?_ <;> simp only [ρ] <;> linarith
  · refine ρ.one_of_mem_closedBall ?_
    rw [Real.closedBall_eq_Icc]
    constructor <;> simp only [ρ] <;> linarith [hr.1, hr.2]
  · refine θ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hΩ]

end RadiativeBounds
