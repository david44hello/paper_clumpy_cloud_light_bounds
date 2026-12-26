-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1
public import RadiativeBounds.Transport.ShellRadial

/-!
# The diffusive upper bound in a curved shell

For conservative scattering the primal inequality is evaluated at a function of the radius with
the derivative `k N² B χ_{tr,H}/r²`. The resistance of the shell is that of three resistors in
series.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-! ### Shell-harmonic means -/

section Harmonic

variable {f : E3 → ℝ}

theorem measurable_lintegral_shell_inv (hf : Measurable f) :
    Measurable fun r : ℝ => ∫⁻ n : S2, (ENNReal.ofReal (f (r • (n : E3))))⁻¹ ∂sphereProb :=
  Measurable.lintegral_prod_left' (f := fun p : S2 × ℝ => (ENNReal.ofReal (f (p.2 • (p.1 : E3))))⁻¹)
    ((hf.comp measurable_smul_sphere).ennreal_ofReal.inv)

theorem measurable_shellHarmonic (hf : Measurable f) : Measurable (shellHarmonic f) :=
  (measurable_lintegral_shell_inv hf).inv.ennreal_toReal

theorem shellHarmonic_nonneg (r : ℝ) : 0 ≤ shellHarmonic f r := ENNReal.toReal_nonneg

theorem inv_lintegral_shell_le {C : ℝ} (hC : ∀ x, f x ≤ C) (r : ℝ) :
    (∫⁻ n : S2, (ENNReal.ofReal (f (r • (n : E3))))⁻¹ ∂sphereProb)⁻¹ ≤ ENNReal.ofReal C := by
  rw [ENNReal.inv_le_iff_inv_le]
  calc (ENNReal.ofReal C)⁻¹ = ∫⁻ _ : S2, (ENNReal.ofReal C)⁻¹ ∂sphereProb := by simp
    _ ≤ _ := lintegral_mono fun n => ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hC _))

theorem shellHarmonic_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, f x ≤ C) (r : ℝ) :
    shellHarmonic f r ≤ C := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (inv_lintegral_shell_le hC r)
  rwa [ENNReal.toReal_ofReal hC0] at h

/-- Where the harmonic mean is not zero, `f` is positive almost everywhere on the sphere. -/
theorem ae_ne_zero_of_shellHarmonic (hf : Measurable f) {r : ℝ} (h : shellHarmonic f r ≠ 0) :
    ∀ᵐ n : S2 ∂sphereProb, f (r • (n : E3)) ≠ 0 := by
  have h1 : ∫⁻ n : S2, (ENNReal.ofReal (f (r • (n : E3))))⁻¹ ∂sphereProb ≠ ∞ := by
    intro h2
    rw [shellHarmonic, h2] at h
    simp at h
  have h3 : Measurable fun n : S2 => (ENNReal.ofReal (f (r • (n : E3))))⁻¹ :=
    (hf.comp (measurable_subtypeVal.const_smul r)).ennreal_ofReal.inv
  filter_upwards [ae_lt_top h3 h1] with n hn h0
  rw [h0] at hn
  simp at hn

/-- `⟨f⁻¹⟩ (χ_H)² = χ_H`, with the conventions for vanishing `f`. -/
theorem shellHarmonic_sq_mul_le {C : ℝ} (hC : ∀ x, f x ≤ C) (r : ℝ) :
    ENNReal.ofReal (shellHarmonic f r ^ 2) *
        ∫⁻ n : S2, (ENNReal.ofReal (f (r • (n : E3))))⁻¹ ∂sphereProb ≤
      ENNReal.ofReal (shellHarmonic f r) := by
  set H := ∫⁻ n : S2, (ENNReal.ofReal (f (r • (n : E3))))⁻¹ ∂sphereProb with hH
  have hH0 : H⁻¹ ≠ ∞ := ((inv_lintegral_shell_le hC r).trans_lt ENNReal.ofReal_lt_top).ne
  have h1 : ENNReal.ofReal (shellHarmonic f r) = H⁻¹ := ENNReal.ofReal_toReal hH0
  rw [pow_two, ENNReal.ofReal_mul (shellHarmonic_nonneg r), h1, mul_assoc]
  exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one H)

end Harmonic

variable (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}

theorem Medium.measurable_transportExtinction : Measurable M.χtr :=
  M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul (M.measurable_g 1)))

theorem Medium.exists_χtr_bound : ∃ C, 0 ≤ C ∧ ∀ x, M.χtr x ≤ C := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  have hC0 : 0 ≤ C := (M.χ_nonneg 0).trans (hC 0)
  refine ⟨C * 2, by positivity, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := M.ω₀_mem x
  have h3 := (M.g_mem 1 x).1
  have h4 : 1 - M.ω₀ x * M.g 1 x ≤ 2 := by nlinarith
  have h5 : 0 ≤ 1 - M.ω₀ x * M.g 1 x := by nlinarith [(M.g_mem 1 x).2]
  exact mul_le_mul (hC x) h4 h5 hC0

/-- The resistance integral of the shell. -/
def StaticMetric.resistance (G : StaticMetric) (M : Medium E3) : ℝ :=
  ∫ r in G.Rin..G.Rout, G.N r ^ 2 * G.B r * shellHarmonic M.χtr r / r ^ 2

/-- The energy of the radial flux is `(4π/3) k²` times the resistance integral. -/
theorem StaticMetric.radial_dual_energy (k : ℝ) {γ g : ℝ → ℝ}
    (hγ : Measurable γ) (hγb : ∃ C, ∀ r, |γ r| ≤ C)
    (hγe : ∀ r ∈ Icc G.Rin G.Rout, γ r = G.N r ^ 2 / r ^ 2)
    (hg : Measurable g) (hgb : ∃ C, ∀ r, |g r| ≤ C)
    (hge : ∀ r ∈ Icc G.Rin G.Rout, g r = G.B r * (γ r * shellHarmonic M.χtr r)) :
    G.data.DualEnergyOdd M (fun q => radialMu q.1 q.2 / G.B ‖q.1‖ * (k * g ‖q.1‖))
      (4 * Real.pi / 3 * k ^ 2 * ∫ r in G.Rin..G.Rout, g r) := by
  have hfin := G.isFiniteMeasure_posMeasure
  have hPfin : IsFiniteMeasure G.phase := G.isFiniteMeasure_phase
  obtain ⟨Cχ, hCχ0, hCχ⟩ := M.exists_χtr_bound
  obtain ⟨Cγ, hCγ⟩ := hγb
  have hχm := M.measurable_transportExtinction
  have hHm := measurable_shellHarmonic hχm
  have hreg := G.ae_phase_mem_region
  set ψ : ℝ → ℝ := fun r => k * (γ r * shellHarmonic M.χtr r) with hψ
  have hψm : Measurable ψ := (hγ.mul hHm).const_mul k
  have hψb : ∀ r, |ψ r| ≤ |k| * (Cγ * Cχ) := fun r => by
    rw [hψ, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hCγ r) ?_ (abs_nonneg _)
      ((abs_nonneg _).trans (hCγ r))) (abs_nonneg _)
    rw [abs_of_nonneg (shellHarmonic_nonneg r)]
    exact shellHarmonic_le hCχ0 hCχ r
  -- the derivative of the trial function in short form
  have hDt : ∀ᵐ q ∂G.phase, radialMu q.1 q.2 / G.B ‖q.1‖ * (k * g ‖q.1‖) =
      radialMu q.1 q.2 * ψ ‖q.1‖ := by
    filter_upwards [hreg] with q hq
    have hr := G.region_subset_closedRegion hq
    have hB := (G.B_pos _ hr).ne'
    rw [hge _ hr, hψ]
    field_simp
  -- the integrand vanishes where the transport coefficient vanishes
  have hvoid : ∀ᵐ q ∂G.phase, M.χtr q.1 = 0 → ψ ‖q.1‖ = 0 := by
    have h1 : ∀ᵐ x ∂G.posMeasure, M.χtr x = 0 → ψ ‖x‖ = 0 := by
      refine G.ae_posMeasure_of_polar ?_ fun r hr => ?_
      · have e : {x : E3 | M.χtr x = 0 → ψ ‖x‖ = 0} =
            {x | M.χtr x = 0}ᶜ ∪ {x | ψ ‖x‖ = 0} := by
          ext x
          simp [imp_iff_not_or]
        rw [e]
        exact (hχm (measurableSet_singleton 0)).compl.union
          ((hψm.comp measurable_norm) (measurableSet_singleton 0))
      · have hr0 := G.pos_of_mem (Ioo_subset_Icc_self hr)
        by_cases h0 : shellHarmonic M.χtr r = 0
        · refine Eventually.of_forall fun n _ => ?_
          rw [norm_smul_sphere hr0, hψ]
          simp only [h0, mul_zero]
        · filter_upwards [ae_ne_zero_of_shellHarmonic hχm h0] with n hn h
          exact absurd h hn
    exact Measure.quasiMeasurePreserving_fst.ae h1
  -- the odd function `r = Dt/χ_tr`
  set r : E3 × S2 → ℝ := fun q => ⟪(ψ ‖q.1‖ / M.χtr q.1) • unitVec q.1, (q.2 : E3)⟫ with hr
  have hre : ∀ q, r q = radialMu q.1 q.2 * ψ ‖q.1‖ / M.χtr q.1 := fun q => by
    rw [hr]
    simp only [real_inner_smul_left, radialMu]
    ring
  have hKr : ∀ q, M.collision r q = M.χtr q.1 * r q := fun q => by
    have e1 : M.scatter r q = M.g 1 q.1 * r q :=
      M.scatter_linear (fun x => (ψ ‖x‖ / M.χtr x) • unitVec x) q
    have e2 : M.χtr q.1 = M.χ q.1 * (1 - M.ω₀ q.1 * M.g 1 q.1) := rfl
    rw [Medium.collision, e1, e2]
    ring
  -- the density of the energy
  set Φ : E3 → ℝ := fun x => ψ ‖x‖ ^ 2 / M.χtr x with hΦ
  have hΦm : Measurable Φ := ((hψm.comp measurable_norm).pow_const 2).div hχm
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => div_nonneg (sq_nonneg _) (M.χtr_nonneg x)
  have hgi : IntegrableOn g (Ioo G.Rin G.Rout) := by
    obtain ⟨C, hC⟩ := hgb
    exact StaticMetric.integrable_of_bounded_measurable hg.aestronglyMeasurable
      (Eventually.of_forall hC)
  have hg0 : ∀ s ∈ Ioo G.Rin G.Rout, 0 ≤ g s := fun s hs => by
    have hs' := Ioo_subset_Icc_self hs
    rw [hge s hs', hγe s hs']
    exact mul_nonneg (G.B_pos s hs').le (mul_nonneg (by positivity) (shellHarmonic_nonneg s))
  have hJ : ∫ s in G.Rin..G.Rout, g s = ∫ s in Ioo G.Rin G.Rout, g s := by
    rw [intervalIntegral.integral_of_le G.Rin_lt_Rout.le, integral_Ioc_eq_integral_Ioo]
  have hJ0 : 0 ≤ ∫ s in Ioo G.Rin G.Rout, g s := setIntegral_nonneg measurableSet_Ioo hg0
  have hΦl : ∫⁻ x, ENNReal.ofReal (Φ x) ∂G.posMeasure ≤
      ENNReal.ofReal (4 * Real.pi * k ^ 2 * ∫ s in Ioo G.Rin G.Rout, g s) := by
    rw [G.lintegral_posMeasure hΦm.ennreal_ofReal, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs =>
          mul_nonneg (by positivity) (hg0 s hs)))]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    have hs' := Ioo_subset_Icc_self hs
    have hs0 := G.pos_of_mem hs'
    have hN := G.N_pos s hs'
    have hB := G.B_pos s hs'
    set H := shellHarmonic M.χtr s with hH
    have h1 : ∀ n : S2, ENNReal.ofReal (Φ (s • (n : E3))) ≤
        ENNReal.ofReal ((k * γ s) ^ 2) *
          (ENNReal.ofReal (H ^ 2) * (ENNReal.ofReal (M.χtr (s • (n : E3))))⁻¹) := by
      intro n
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), hΦ]
      simp only [norm_smul_sphere hs0, hψ]
      have e : (k * (γ s * shellHarmonic M.χtr s)) ^ 2 = (k * γ s) ^ 2 * H ^ 2 := by rw [hH]; ring
      rw [e]
      rcases (M.χtr_nonneg (s • (n : E3))).eq_or_lt with h0 | h0
      · rw [← h0, div_zero, ENNReal.ofReal_zero]
        exact zero_le
      · rw [ENNReal.ofReal_div_of_pos h0, ENNReal.div_eq_inv_mul, mul_comm]
    have h2 : ∫⁻ n : S2, ENNReal.ofReal (Φ (s • (n : E3))) ∂sphereProb ≤
        ENNReal.ofReal ((k * γ s) ^ 2) * ENNReal.ofReal H := by
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (shellHarmonic_sq_mul_le hCχ s) _
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (G.polarDensity_pos hs').le]
    congr 1
    rw [hge s hs', hγe s hs', ← hH, StaticMetric.polarDensity]
    field_simp
  have hΦi : Integrable Φ G.posMeasure := by
    refine ⟨hΦm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hΦ0)]
    exact hΦl.trans_lt ENNReal.ofReal_lt_top
  have hΦle : ∫ x, Φ x ∂G.posMeasure ≤ 4 * Real.pi * k ^ 2 * ∫ s in Ioo G.Rin G.Rout, g s := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hΦ0) hΦm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hΦl
  have hΦμ : Integrable (fun q : E3 × S2 => Φ q.1 * radialMu q.1 q.2 ^ 2) G.phase := by
    refine (hΦi.comp_fst sphereProb).mul_bdd (c := 1)
      (measurable_radialMu.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact radialMu_sq_le_one q.1 q.2
  have hprod : ∀ᵐ q ∂G.phase, radialMu q.1 q.2 / G.B ‖q.1‖ * (k * g ‖q.1‖) * r q =
      Φ q.1 * radialMu q.1 q.2 ^ 2 := by
    filter_upwards [hDt] with q hq
    rw [hq, hre, hΦ]
    ring
  have hval : ∫ q, radialMu q.1 q.2 / G.B ‖q.1‖ * (k * g ‖q.1‖) * r q ∂G.phase ≤
      4 * Real.pi / 3 * k ^ 2 * ∫ r in G.Rin..G.Rout, g r := by
    rw [integral_congr_ae hprod, G.integral_phase_mul_mu
      (continuous_pow 2).aestronglyMeasurable hΦμ, integral_pow, hJ]
    norm_num
    linarith
  -- the derivative of the trial function is square integrable
  have hDtLp : MemLp (fun q : E3 × S2 => radialMu q.1 q.2 / G.B ‖q.1‖ * (k * g ‖q.1‖)) 2
      G.phase := by
    have h1 : MemLp (fun q : E3 × S2 => radialMu q.1 q.2 * ψ ‖q.1‖) 2 G.phase := by
      refine MemLp.of_bound (measurable_radialMu.mul
        (hψm.comp (measurable_norm.comp measurable_fst))).aestronglyMeasurable
        (1 * (|k| * (Cγ * Cχ))) (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((sq_le_one_iff_abs_le_one _).1 (radialMu_sq_le_one q.1 q.2)) (hψb _)
        (abs_nonneg _) zero_le_one
    exact (memLp_congr_ae hDt).2 h1
  have hrm : Measurable r := by
    have e : r = fun q => radialMu q.1 q.2 * ψ ‖q.1‖ / M.χtr q.1 := funext hre
    rw [e]
    exact (measurable_radialMu.mul (hψm.comp (measurable_norm.comp measurable_fst))).div
      (hχm.comp measurable_fst)
  intro f hf _
  have key := M.dual_energy_of_collision_eq (m := G.posMeasure) (r := r)
    (g := fun q => radialMu q.1 q.2 / G.B ‖q.1‖ * (k * g ‖q.1‖)) (by
      filter_upwards [hDt, hvoid] with q h1 h2
      rw [hKr, h1, hre]
      by_cases h0 : M.χtr q.1 = 0
      · rw [h2 h0, h0]
        simp
      · field_simp) hDtLp hrm.aestronglyMeasurable
    (hΦμ.congr (hprod.mono fun q hq => hq.symm))
    (fun n => {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x})
    (fun n => measurableSet_le measurable_const hχm)
    (fun i j hij x hx => by
      have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij
      have h2 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact h2.trans hx)
    (fun n => by
      refine MemLp.of_bound (C := 1 * (|k| * (Cγ * Cχ)) * ((n : ℝ) + 1)) ?_
        (Eventually.of_forall fun q => ?_)
      · have e : (fun q : E3 × S2 => {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x}.indicator
            (fun _ => r q) q.1) =
            (Prod.fst ⁻¹' {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x}).indicator r := by
          funext q
          by_cases hq : q.1 ∈ {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x}
          · rw [indicator_of_mem hq]
            exact (indicator_of_mem (s := Prod.fst ⁻¹' {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x}) hq r).symm
          · rw [indicator_of_notMem hq]
            exact (indicator_of_notMem
              (s := Prod.fst ⁻¹' {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x}) hq r).symm
        rw [e]
        exact (hrm.indicator (measurable_fst
          (measurableSet_le measurable_const hχm))).aestronglyMeasurable
      · have hb0 : 0 ≤ |k| * (Cγ * Cχ) := (abs_nonneg _).trans (hψb 0)
        by_cases hq : q.1 ∈ {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x}
        · have hq' : 1 / ((n : ℝ) + 1) ≤ M.χtr q.1 := hq
          have hpos : 0 < M.χtr q.1 := lt_of_lt_of_le (by positivity) hq'
          have hinv : (M.χtr q.1)⁻¹ ≤ (n : ℝ) + 1 := by
            rw [inv_le_comm₀ hpos (by positivity), ← one_div]
            exact hq'
          rw [indicator_of_mem hq, hre, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul,
            abs_of_pos (inv_pos.2 hpos)]
          exact mul_le_mul (mul_le_mul ((sq_le_one_iff_abs_le_one _).1
            (radialMu_sq_le_one q.1 q.2)) (hψb _) (abs_nonneg _) zero_le_one) hinv
            (inv_nonneg.2 hpos.le) (by positivity)
        · rw [indicator_of_notMem hq, norm_zero]
          positivity)
    (by
      filter_upwards [hDt, hvoid] with q h1 h2 h3
      rw [h1]
      have h4 : M.χtr q.1 = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (M.χtr_nonneg q.1) (Ne.symm hne))
        exact h3 (mem_iUnion.2 ⟨n, hn.le⟩)
      rw [h2 h4, mul_zero]) hf
  exact key.trans (add_le_add_right hval _)

/-- The primal inequality at a function of the radius with inner value `a` and slope `k`. -/
theorem StaticMetric.primal_radial (hc : M.Conservative) (hI : G.IsSolution M I DI Iin Iout)
    (a k : ℝ) :
    Real.pi * G.bin ^ 2 * (1 - G.returned Iin) ≤
      4 * Real.pi / 3 * k ^ 2 * G.resistance M + 2 * Real.pi * G.bin ^ 2 * (1 - a) ^ 2
        + 2 * Real.pi * G.bout ^ 2 * (a + k * G.resistance M) ^ 2 := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := M.exists_χtr_bound
  have hχm := M.measurable_transportExtinction
  have hHm := measurable_shellHarmonic hχm
  have hpow : ∀ r ∈ Icc G.Rin G.Rout, r ^ 2 ≠ 0 := fun r hr =>
    pow_ne_zero 2 (G.pos_of_mem hr).ne'
  obtain ⟨γ, hγc, hγb, hγe⟩ := G.exists_continuous_bounded_eqOn
    (f := fun r => G.N r ^ 2 / r ^ 2)
    ((G.contDiffOn_N.continuousOn.pow 2).div (continuousOn_id.pow 2) hpow)
  obtain ⟨β, hβc, ⟨Cβ, hβb⟩, hβe⟩ := G.exists_continuous_bounded_eqOn G.contDiffOn_B.continuousOn
  set g : ℝ → ℝ := fun r => β r * (γ r * shellHarmonic M.χtr r) with hg
  have hgm : Measurable g := hβc.measurable.mul (hγc.measurable.mul hHm)
  have hgb : ∃ C, ∀ r, |g r| ≤ C := by
    obtain ⟨Cγ, hCγ⟩ := hγb
    refine ⟨Cβ * (Cγ * Cχ), fun r => ?_⟩
    rw [hg, abs_mul, abs_mul, abs_of_nonneg (shellHarmonic_nonneg r)]
    exact mul_le_mul (hβb r) (mul_le_mul (hCγ r) (shellHarmonic_le hCχ0 hCχ r)
      (shellHarmonic_nonneg r) ((abs_nonneg _).trans (hCγ r)))
      (mul_nonneg (abs_nonneg _) (shellHarmonic_nonneg r)) ((abs_nonneg _).trans (hβb r))
  have hge : ∀ r ∈ Icc G.Rin G.Rout, g r = G.B r * (γ r * shellHarmonic M.χtr r) := fun r hr => by
    rw [hg]
    simp only [hβe hr]
  have hJ : ∫ r in G.Rin..G.Rout, g r = G.resistance M := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le G.Rin_lt_Rout.le] at hr
    simp only [hge r hr, hγe hr]
    ring
  have hW := G.W_primitive (g := fun r => k * g r) (hgm.const_mul k) (by
    obtain ⟨C, hC⟩ := hgb
    refine ⟨|k| * C, fun r => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC r) (abs_nonneg _)) a
  have hQ := G.radial_dual_energy M k hγc.measurable hγb hγe hgm hgb hge
  have h := (G.data_solution_iff.2 hI).primal_bound G.valid hW (.of_eq rfl) (.of_eq rfl)
    (.of_eq rfl) hQ
  have hE : G.data.energy M (fun q : E3 × S2 => a + ∫ s in G.Rin..‖q.1‖, k * g s) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
    have h1 := M.scatter_const (fun x : E3 => a + ∫ s in G.Rin..‖x‖, k * g s) q
    simp only [Medium.collision, hc q.1, h1]
    simp
  rw [hE, G.valid.half_const, G.valid.half_const, intervalIntegral.integral_const_mul, hJ] at h
  change 4 * Real.pi * G.bin ^ 2 * (1 * (1 - G.returned Iin) / 4)
    + 4 * Real.pi * G.bout ^ 2 * (0 * (0 - G.data.outL Iout) / 4) ≤
      0 + _ + 4 * Real.pi * G.bin ^ 2 * ((1 - a) ^ 2 / 2)
        + 4 * Real.pi * G.bout ^ 2 * ((0 - (a + k * G.resistance M)) ^ 2 / 2) at h
  linarith

theorem StaticMetric.resistance_nonneg : 0 ≤ G.resistance M := by
  refine intervalIntegral.integral_nonneg G.Rin_lt_Rout.le fun r hr => ?_
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (G.B_pos r hr).le)
    (shellHarmonic_nonneg r)) (sq_nonneg _)

/-- Three resistances in series. -/
theorem StaticMetric.one_sub_returned_le (hc : M.Conservative)
    (hI : G.IsSolution M I DI Iin Iout) :
    1 - G.returned Iin ≤
      4 / (2 + 2 * (G.bin / G.bout) ^ 2 + 3 * G.bin ^ 2 * G.resistance M) := by
  have hp := Real.pi_pos
  have h1 := G.bin_pos
  have h2 := G.bout_pos
  have h3 := G.resistance_nonneg M
  set J := G.resistance M
  set D := 2 + 2 * (G.bin / G.bout) ^ 2 + 3 * G.bin ^ 2 * J with hD
  have hD0 : 0 < D := by positivity
  have h := G.primal_radial M hc hI (1 - 2 / D) (-(3 * G.bin ^ 2 / D))
  have e1 : 1 - 2 / D + -(3 * G.bin ^ 2 / D) * J = 2 * (G.bin / G.bout) ^ 2 / D := by
    field_simp
    rw [hD]
    field_simp
    ring
  rw [e1] at h
  have e2 : 4 * Real.pi / 3 * (-(3 * G.bin ^ 2 / D)) ^ 2 * J
      + 2 * Real.pi * G.bin ^ 2 * (1 - (1 - 2 / D)) ^ 2
      + 2 * Real.pi * G.bout ^ 2 * (2 * (G.bin / G.bout) ^ 2 / D) ^ 2 =
      Real.pi * G.bin ^ 2 * (4 / D ^ 2 * D) := by
    nth_rewrite 5 [hD]
    field_simp
    ring
  rw [e2] at h
  have h4 := le_of_mul_le_mul_left h (by positivity)
  refine h4.trans (le_of_eq ?_)
  field_simp

end RadiativeBounds
