-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.SlabTrial
public import RadiativeBounds.Analysis.LFunction

/-!
# The dual bound for trial functions of the cosine alone

An odd bounded function `f(μ)` is an admissible odd trial function with derivative zero. Its
collision energy is bounded by the mean optical depths `τ_*` and `τ_tr`. The best choice
`f(μ) = c μ/(2|μ| + τ_*)` gives the rank-one bound `L_*`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

namespace Medium

variable {X : Type*} [MeasurableSpace X] (M : Medium X)

theorem gMinOdd3_nonpos (x : X) : M.gMinOdd3 x ≤ 0 := min_le_left _ _

theorem neg_one_le_gMinOdd3 (x : X) : -1 ≤ M.gMinOdd3 x :=
  le_min (by norm_num) (le_ciInf fun k => (M.g_mem (2 * k + 3) x).1)

/-- The coefficient of `τ_*` lies between `χ` and `2 χ`. -/
theorem χstar_mem (x : X) :
    M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) ∈ Icc (M.χ x) (2 * M.χ x) := by
  obtain ⟨h0, h1⟩ := M.ω₀_mem x
  have h2 := M.gMinOdd3_nonpos x
  have h3 := M.neg_one_le_gMinOdd3 x
  have h4 := M.χ_nonneg x
  have h5 : M.ω₀ x * M.gMinOdd3 x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 h2
  have h6 : -1 ≤ M.ω₀ x * M.gMinOdd3 x := by nlinarith
  constructor <;> nlinarith

theorem χtr_le (x : X) : M.χtr x ≤ 2 * M.χ x := by
  obtain ⟨h0, h1⟩ := M.ω₀_mem x
  have h3 := (M.g_mem 1 x).1
  have h4 := M.χ_nonneg x
  have h6 : -1 ≤ M.ω₀ x * M.g 1 x := by nlinarith
  rw [χtr]
  nlinarith

theorem measurable_transport_χ : Measurable M.χtr :=
  M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul (M.measurable_g 1)))

theorem measurable_χstar : Measurable fun x => M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) :=
  M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul M.measurable_gMinOdd3))

theorem χtr_bounded : ∃ C, ∀ x, |M.χtr x| ≤ C := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  exact ⟨2 * C, fun x => by
    rw [abs_of_nonneg (M.χtr_nonneg x)]
    linarith [M.χtr_le x, hC x]⟩

end Medium

variable (D : Slab) (M : Medium SlabPos)

namespace Slab

theorem integrable_χ : Integrable M.χ D.posMeasure := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  exact integrable_position D M.measurable_χ
    ⟨C, fun x => by rw [abs_of_nonneg (M.χ_nonneg x)]; exact hC x⟩

theorem integrable_χtr : Integrable M.χtr D.posMeasure :=
  integrable_position D M.measurable_transport_χ M.χtr_bounded

theorem integrable_χstar :
    Integrable (fun x => M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x)) D.posMeasure := by
  refine ((D.integrable_χ M).const_mul 2).mono' M.measurable_χstar.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h := M.χstar_mem x
  rw [Real.norm_eq_abs, abs_of_nonneg ((M.χ_nonneg x).trans h.1)]
  exact h.2

theorem tau_eq : D.tau M = ∫ x, M.χ x ∂D.posMeasure := D.depth_eq_integral (D.integrable_χ M)

theorem tauTr_eq : D.tauTr M = ∫ x, M.χtr x ∂D.posMeasure :=
  D.depth_eq_integral (D.integrable_χtr M)

theorem tauStar_eq :
    D.tauStar M = ∫ x, M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) ∂D.posMeasure :=
  D.depth_eq_integral (D.integrable_χstar M)

theorem tau_nonneg : 0 ≤ D.tau M := by
  rw [tau_eq]
  exact integral_nonneg M.χ_nonneg

theorem tauTr_nonneg : 0 ≤ D.tauTr M := by
  rw [tauTr_eq]
  exact integral_nonneg M.χtr_nonneg

theorem tau_le_tauStar' : D.tau M ≤ D.tauStar M := by
  rw [tau_eq, tauStar_eq]
  exact integral_mono (D.integrable_χ M) (D.integrable_χstar M) fun x => (M.χstar_mem x).1

theorem zero_le_tauStar : 0 ≤ D.tauStar M := (D.tau_nonneg M).trans (D.tau_le_tauStar' M)

end Slab

/-- A bounded function of `μ` is square integrable. -/
theorem memLp_comp_mu {f : ℝ → ℝ} (hm : Measurable f) (hb : ∃ C, ∀ t, |f t| ≤ C) :
    MemLp (fun Ω => f (mu Ω)) 2 sphereProb := by
  obtain ⟨C, hC⟩ := hb
  exact MemLp.of_bound (hm.comp measurable_cosine).aestronglyMeasurable C (ae_of_all _ fun Ω => hC _)

theorem memLp_phase_comp_mu {f : ℝ → ℝ} (hm : Measurable f) (hb : ∃ C, ∀ t, |f t| ≤ C) :
    MemLp (fun q : SlabPos × S2 => f (mu q.2)) 2 (D.posMeasure.prod sphereProb) := by
  obtain ⟨C, hC⟩ := hb
  exact MemLp.of_bound (hm.comp (measurable_cosine.comp measurable_snd)).aestronglyMeasurable C
    (ae_of_all _ fun q => hC _)

theorem bounded_sq {f : ℝ → ℝ} (hb : ∃ C, ∀ t, |f t| ≤ C) : ∃ C, ∀ t, |f t ^ 2| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C ^ 2, fun t => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2⟩

/-- A bounded function of `μ` is a transport function with derivative zero. -/
theorem data_W_comp_mu {f : ℝ → ℝ} (hm : Measurable f) (hb : ∃ C, ∀ t, |f t| ≤ C) :
    D.data.W (fun q => f (mu q.2)) (fun _ => 0) (fun q => f (mu q.2)) (fun q => f (mu q.2)) := by
  have h := D.H1_one.mul_dir (s := fun Ω => f (mu Ω)) (hm.comp measurable_cosine)
    (by
      obtain ⟨C, hC⟩ := hb
      exact ⟨C, fun Ω => hC _⟩)
  simpa only [one_mul, inner_zero_left, mul_zero] using h

/-- **The dual bound for a trial function of `μ`.** -/
theorem zonal_dual_bound {M : Medium SlabPos} {I DI : SlabPos × S2 → ℝ}
    {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.IsSolution M 1 0 I DI I0 IL) {f : ℝ → ℝ}
    (hm : Measurable f) (hb : ∃ C, ∀ t, |f t| ≤ C) (hodd : ∀ t, f (-t) = -f t) :
    2 * (∫ t in (0 : ℝ)..1, t * f t) - 2 * (∫ t in (0 : ℝ)..1, t * f t ^ 2)
        - slabEnergy D M (fun q => f (mu q.2)) ≤ (1 - fluxDown D.Lx D.Ly I0) / 4 := by
  have hpar : ∀ {Z : Type} (q : Z × S2), parity (fun q : Z × S2 => f (mu q.2)) q =
      -f (mu q.2) := fun q => by simp only [parity, mu_neg, hodd]
  have hQ : D.data.DualEnergyEven M (fun _ => 0) 0 := fun g hg _ => by
    simp only [mul_zero, integral_zero, add_zero]
    exact D.valid.energy_nonneg M hg
  have h := (D.data_solution_iff.2 hI).dual_bound D.valid (data_W_comp_mu D hm hb)
    (ae_of_all _ hpar) (ae_of_all _ hpar) (ae_of_all _ hpar) hQ
  rw [half_comp_mu D (intervalIntegrable_of_bounded hm hb _ _),
    half_comp_mu D (h := fun t => f t ^ 2)
      (intervalIntegrable_of_bounded (hm.pow_const 2) (bounded_sq hb) _ _)] at h
  have h' : 2 * (1 * 1 * (∫ t in (0 : ℝ)..1, t * f t) - 1 * 0 * (∫ t in (0 : ℝ)..1, t * f t))
      - slabEnergy D M (fun q => f (mu q.2)) - 0 - 1 * (∫ t in (0 : ℝ)..1, t * f t ^ 2)
      - 1 * (∫ t in (0 : ℝ)..1, t * f t ^ 2) ≤
      1 * (1 * (1 - fluxDown D.Lx D.Ly I0) / 4) + 1 * (0 * (0 - fluxUp D.Lx D.Ly IL) / 4) := h
  linarith

/-- The collision energy of a function of `μ` as an integral over the slab. -/
theorem slabEnergy_comp_mu {f : ℝ → ℝ} (hm : Measurable f) (hb : ∃ C, ∀ t, |f t| ≤ C)
    (hodd : ∀ t, f (-t) = -f t) :
    Integrable (fun x => M.χ x * ((∫ t in (0 : ℝ)..1, f t ^ 2) - M.ω₀ x *
      ∫ Ω, f (mu Ω) * M.scatter (fun q => f (mu q.2)) (x, Ω) ∂sphereProb)) D.posMeasure ∧
    slabEnergy D M (fun q => f (mu q.2)) = ∫ x, M.χ x * ((∫ t in (0 : ℝ)..1, f t ^ 2) - M.ω₀ x *
      ∫ Ω, f (mu Ω) * M.scatter (fun q => f (mu q.2)) (x, Ω) ∂sphereProb) ∂D.posMeasure := by
  have h1 := memLp_phase_comp_mu D hm hb
  have h2 := memLp_comp_mu hm hb
  have i1 : Integrable (fun q : SlabPos × S2 => f (mu q.2) *
      M.collision (fun q => f (mu q.2)) q) (D.posMeasure.prod sphereProb) :=
    h1.integrable_mul_two (M.memLp_collision h1)
  have e : ∀ x, ∫ Ω, f (mu Ω) * M.collision (fun q => f (mu q.2)) (x, Ω) ∂sphereProb =
      M.χ x * ((∫ t in (0 : ℝ)..1, f t ^ 2) - M.ω₀ x *
        ∫ Ω, f (mu Ω) * M.scatter (fun q => f (mu q.2)) (x, Ω) ∂sphereProb) := fun x => by
    have h3 := M.integral_mul_collision_slice x (f := fun q => f (mu q.2)) h2 h2
    have h4 : ∫ Ω, f (mu Ω) * f (mu Ω) ∂sphereProb = ∫ t in (0 : ℝ)..1, f t ^ 2 := by
      simp only [← pow_two]
      exact integral_comp_mu_even (h := fun t => f t ^ 2)
        (intervalIntegrable_of_bounded (hm.pow_const 2) (bounded_sq hb) _ _)
        fun t => by simp only [hodd, neg_sq]
    rw [h3, h4]
    rfl
  have i2 := i1.integral_prod_left
  simp only [e] at i2
  refine ⟨i2, ?_⟩
  have h5 : slabEnergy D M (fun q => f (mu q.2)) = ∫ q : SlabPos × S2, f (mu q.2) *
      M.collision (fun q => f (mu q.2)) q ∂(D.posMeasure.prod sphereProb) := rfl
  rw [h5, integral_prod _ i1]
  simp only [e]

/-- The collision energy of an odd function of `μ` in terms of `τ_*` and `τ_tr`. -/
theorem slabEnergy_comp_mu_le {f : ℝ → ℝ} (hm : Measurable f) (hb : ∃ C, ∀ t, |f t| ≤ C)
    (hodd : ∀ t, f (-t) = -f t) :
    slabEnergy D M (fun q => f (mu q.2)) ≤ D.tauStar M * (∫ t in (0 : ℝ)..1, f t ^ 2)
      - 3 * (D.tauStar M - D.tauTr M) * (∫ t in (0 : ℝ)..1, t * f t) ^ 2 := by
  obtain ⟨i1, h1⟩ := slabEnergy_comp_mu D M hm hb hodd
  set A := ∫ t in (0 : ℝ)..1, f t ^ 2 with hA
  set m := ∫ t in (0 : ℝ)..1, t * f t with hmdef
  have i2 := D.integrable_χstar M
  have i3 := D.integrable_χtr M
  have h2 : D.tauStar M * A - 3 * (D.tauStar M - D.tauTr M) * m ^ 2 =
      ∫ x, (M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x) * (A - 3 * m ^ 2) + M.χtr x * (3 * m ^ 2))
        ∂D.posMeasure := by
    rw [integral_add (i2.mul_const _) (i3.mul_const _), integral_mul_const, integral_mul_const,
      ← D.tauStar_eq, ← D.tauTr_eq]
    ring
  rw [h1, h2]
  refine integral_mono i1 ((i2.mul_const _).add (i3.mul_const _)) fun x => ?_
  have hi := intervalIntegrable_of_bounded hm hb (-1) 1
  have h3 := M.zonal_scatter_ge_three x vertDir hm hb hodd
  have h4 : ∫ Ω : S2, f ⟪(vertDir : E3), (Ω : E3)⟫ ^ 2 ∂sphereProb = A := by
    simp only [inner_vertDir]
    exact integral_comp_mu_even (h := fun t => f t ^ 2)
      (intervalIntegrable_of_bounded (hm.pow_const 2) (bounded_sq hb) _ _)
      fun t => by simp only [hodd, neg_sq]
  have h5 : ∫ Ω : S2, ⟪(vertDir : E3), (Ω : E3)⟫ * f ⟪(vertDir : E3), (Ω : E3)⟫ ∂sphereProb =
      m := by
    simp only [inner_vertDir]
    exact integral_comp_mu_even (h := fun t => t * f t) (hi.continuousOn_mul (by fun_prop))
      fun t => by simp only [hodd]; ring
  rw [h4, h5] at h3
  simp only [inner_vertDir] at h3
  have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (M.χ_nonneg x) (M.ω₀_mem x).1)
  have h7 : ∀ Ω, M.scatter (fun q => f (mu q.2)) (x, Ω) =
      ∫ Ω' : S2, M.p x ⟪(Ω : E3), (Ω' : E3)⟫ * f (mu Ω') ∂sphereProb := fun Ω => rfl
  simp only [h7, Medium.χtr]
  nlinarith

/-- The rank-one lower bound. -/
theorem Lstar_le_of_solution {M : Medium SlabPos} {I DI : SlabPos × S2 → ℝ}
    {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.IsSolution M 1 0 I DI I0 IL) :
    Lstar (D.tauStar M) (D.tauTr M) ≤ 1 - fluxDown D.Lx D.Ly I0 := by
  have hx := D.zero_le_tauStar M
  have hy := D.tauTr_nonneg M
  set x := D.tauStar M with hxd
  set y := D.tauTr M with hyd
  have hden := Lstar_denominator_pos hx hy
  set c := 1 / (1 - 3 / 4 * (x - y) * Lfun x) with hc
  set f : ℝ → ℝ := fun t => c * (t / (2 * |t| + x)) with hf
  have hm : Measurable f := by
    have : Measurable fun t : ℝ => t / (2 * |t| + x) :=
      measurable_id.div (by fun_prop)
    exact this.const_mul c
  have hb : ∃ C, ∀ t, |f t| ≤ C := by
    refine ⟨|c| * 1, fun t => ?_⟩
    rw [hf]
    simp only
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h0 : 0 ≤ 2 * |t| + x := by positivity
    rw [abs_div, abs_of_nonneg h0]
    refine div_le_one_of_le₀ ?_ h0
    have := abs_nonneg t
    linarith
  have hodd : ∀ t, f (-t) = -f t := fun t => by
    simp only [hf, abs_neg]
    ring
  have h1 := zonal_dual_bound D hI hm hb hodd
  have h2 := slabEnergy_comp_mu_le D M hm hb hodd
  rw [← hxd, ← hyd] at h2
  have e1 : ∫ t in (0 : ℝ)..1, t * f t = c * (Lfun x / 4) := by
    rw [← integral_sq_div_eq_Lfun hx, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf]
    ring
  have hi : ∀ a b, IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    intervalIntegrable_of_bounded (hm.pow_const 2) (bounded_sq hb)
  have e2 : 2 * (∫ t in (0 : ℝ)..1, t * f t ^ 2) + x * (∫ t in (0 : ℝ)..1, f t ^ 2) =
      c ^ 2 * (Lfun x / 4) := by
    rw [← integral_sq_div_eq_Lfun hx, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (((hi 0 1).continuousOn_mul (by fun_prop)).const_mul 2)
        ((hi 0 1).const_mul x)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hf, abs_of_nonneg ht.1]
    by_cases h0 : 2 * t + x = 0
    · simp [h0]
    · field_simp
  rw [e1] at h1 h2
  have hce : c * (1 - 3 / 4 * (x - y) * Lfun x) = 1 := by
    rw [hc]
    exact div_mul_cancel₀ _ hden.ne'
  have e3 : Lstar x y = c * Lfun x := by
    rw [Lstar, hc]
    ring
  rw [e3]
  have e4 : 2 * (c * (Lfun x / 4)) - c ^ 2 * (Lfun x / 4)
      + 3 * (x - y) * (c * (Lfun x / 4)) ^ 2 = c * Lfun x / 4 := by
    linear_combination (-(c * Lfun x / 4)) * hce
  linarith

end RadiativeBounds
