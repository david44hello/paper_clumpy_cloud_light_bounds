-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Theorem1
public import RadiativeBounds.Transport.AbsorptionTrials
public import RadiativeBounds.Transport.HalfTrace

/-!
# Theorem 2: absorption, Kirchhoff emission and the semi-infinite Bond albedo
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

variable {D : Slab} {M : Medium SlabPos}

/-! ### The symmetric and the antisymmetric problem -/

namespace SlabPair

/-- `I + s J` solves the problem with incoming data `(1, s)`. -/
theorem superposition (S : SlabPair D M) (s : ℝ) :
    D.data.Solution M 1 s (S.I + s • S.J) (S.DI + s • S.DJ) (S.I0 + s • S.J0)
      (S.IL + s • S.JL) := by
  have h := (D.data_solution_iff.2 S.solI).add_smul D.valid (D.data_solution_iff.2 S.solJ) s
  rwa [mul_zero, add_zero, mul_one, zero_add] at h

theorem fluxDown_superposition (S : SlabPair D M) (s : ℝ) :
    fluxDown D.Lx D.Ly (S.I0 + s • S.J0) = S.R0 + s * S.TL0 :=
  D.valid.out0_add_smul S.solI.mem_W2.memLp_trace0 S.solJ.mem_W2.memLp_trace0 s

theorem fluxUp_superposition (S : SlabPair D M) (s : ℝ) :
    fluxUp D.Lx D.Ly (S.IL + s • S.JL) = S.T0L + s * S.RL :=
  D.valid.outL_add_smul S.solI.mem_W2.memLp_traceL S.solJ.mem_W2.memLp_traceL s

/-- The net dissipation of the symmetric problem. -/
theorem net_symmetric (S : SlabPair D M) :
    D.data.net 1 1 (S.I0 + (1 : ℝ) • S.J0) (S.IL + (1 : ℝ) • S.JL) = S.Abar / 2 := by
  rw [LayerTrial.slab_net, S.fluxDown_superposition, S.fluxUp_superposition, Abar]
  ring

/-- The mean outgoing flux of the symmetric problem. -/
theorem mean_out_symmetric (S : SlabPair D M) :
    (D.data.out0 (S.I0 + (1 : ℝ) • S.J0) + D.data.outL (S.IL + (1 : ℝ) • S.JL)) / 2 =
      1 - S.Abar := by
  have h1 : D.data.out0 (S.I0 + (1 : ℝ) • S.J0) = S.R0 + 1 * S.TL0 := S.fluxDown_superposition 1
  have h2 : D.data.outL (S.IL + (1 : ℝ) • S.JL) = S.T0L + 1 * S.RL := S.fluxUp_superposition 1
  rw [h1, h2, Abar]
  ring

/-- The average absorptance is non-negative. -/
theorem Abar_nonneg (S : SlabPair D M) : 0 ≤ S.Abar := by
  have hsol := S.superposition 1
  have h1 := hsol.dissipation D.valid
  obtain ⟨he, ho, -, -⟩ := hsol.parts D.valid
  have e1 := D.valid.energy_nonneg M he.memLp
  have e2 := D.valid.energy_nonneg M ho.memLp
  have e3 := mul_nonneg D.valid.w0_nonneg (TransportData.half_nonneg (T := D.data)
    fun q => sq_nonneg (oddPart (S.I0 + (1 : ℝ) • S.J0) q))
  have e4 := mul_nonneg D.valid.wL_nonneg (TransportData.half_nonneg (T := D.data)
    fun q => sq_nonneg (oddPart (S.IL + (1 : ℝ) • S.JL) q))
  rw [S.net_symmetric] at h1
  linarith

end SlabPair

/-- The absorption depth as a phase-space integral. -/
theorem Slab.integral_abs_phase (D : Slab) (M : Medium SlabPos) :
    ∫ q, M.χa q.1 ∂D.data.P = D.tauAbs M := by
  have hν : IsProbabilityMeasure (cellProb D.Lx D.Ly) := D.valid.prob_ν
  have h1 : ∫ q, M.χa q.1 ∂D.data.P = ∫ x, M.χa x ∂D.posMeasure := by
    change ∫ q : SlabPos × S2, M.χa q.1 ∂(D.posMeasure.prod sphereProb) = _
    rw [integral_fun_fst]
    simp
  have h2 := (LayerTrial.integral_orderCoeff D M 0).2
  rw [LayerTrial.orderCoeff_zero] at h2
  rw [h1, h2, Slab.tauAbs]

theorem Bc_nonneg {χa χH L : ℝ} (hL : 0 ≤ L) : 0 ≤ Bc χa χH L := by
  have h1 : 0 ≤ Real.tanh (√(3 * χa * χH) * L / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
  unfold Bc
  positivity

/-! ### The theorem -/

/-- **Theorem 2, hemispherical reciprocity.** For every slab, every bounded measurable medium and
every pair of admissible solutions with the incoming intensities `(1, 0)` and `(0, 1)`,
`T_{0→L} = T_{L→0}`. -/
theorem theorem2_reciprocity (S : SlabPair D M) : S.T0L = S.TL0 := by
  have h := (D.data_solution_iff.2 S.solI).reciprocity D.valid (D.data_solution_iff.2 S.solJ)
  have h1 : (1 : ℝ) * (1 * (S.T0L / 4) - 0 * (S.RL / 4)) =
      1 * (1 * (S.TL0 / 4) - 0 * (S.R0 / 4)) := h
  linarith

/-- **Theorem 2 (1), the absorptance ceiling.** For every slab, every bounded measurable medium
(any phase function, any albedo, arbitrary vacuum voids) and every pair of admissible solutions with
unit isotropic illumination of `z = 0` and of `z = L`, the absorptance averaged over the two sides is
at most `1 - e^{-2 τ_a} ≤ min(1, 2 τ_a/(1 + τ_a))`. -/
theorem theorem2_part1 (S : SlabPair D M) :
    S.Abar ≤ 1 - Real.exp (-2 * D.tauAbs M) ∧
      1 - Real.exp (-2 * D.tauAbs M) ≤ min 1 (2 * D.tauAbs M / (1 + D.tauAbs M)) := by
  refine ⟨?_, AbsorptionCalculus.one_sub_exp_le (LayerTrial.tauAbs_nonneg D M)⟩
  have h := (S.superposition 1).exp_le_mean_out D.valid D.isFiniteMeasure_posMeasure rfl rfl
  rw [S.mean_out_symmetric, D.integral_abs_phase] at h
  linarith

/-- The exponential ceiling is strictly sharper than the rational one for `x > 0`, and stays
below `1`. -/
theorem theorem2_exp_strict {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-2 * x) < min 1 (2 * x / (1 + x)) := by
  exact lt_min (by linarith [Real.exp_pos (-2 * x)]) (AbsorptionCalculus.one_sub_exp_lt hx)

/-- The classical pure-absorption bound: `1 - 2 E₃(x) ≤ 1 - e^{-2x}` for `x ≥ 0`, with `E₃(x) = ∫₀¹
μ e^{-x/μ} dμ`. -/
theorem theorem2_pure_absorption {x : ℝ} (hx : 0 ≤ x) :
    1 - 2 * (∫ t in (0 : ℝ)..1, t * Real.exp (-x / t)) ≤ 1 - Real.exp (-2 * x) := by
  linarith [AbsorptionCalculus.integral_mul_exp_ge hx]

/-- **Theorem 2 (1), Kirchhoff's law.** The face-averaged emitted flux of an isothermal slab with
source `χ_a B`, `B ≥ 0`, is `π B` times the average absorptance, so it is at most `π B (1 -
e^{-2τ_a})`. The function `B (1 - I_S)` with `I_S = I + J` is such an emission. -/
theorem theorem2_kirchhoff (S : SlabPair D M) {B : ℝ} (hB : 0 ≤ B) :
    D.IsEmission M B (fun q => B * (1 - (S.I q + S.J q))) (fun q => -B * (S.DI q + S.DJ q))
        (fun q => B * (1 - (S.I0 q + S.J0 q))) (fun q => B * (1 - (S.IL q + S.JL q))) ∧
      ∀ E DE E0 EL, D.IsEmission M B E DE E0 EL →
        (Real.pi * fluxDown D.Lx D.Ly E0 + Real.pi * fluxUp D.Lx D.Ly EL) / 2 =
            Real.pi * B * S.Abar ∧
          Real.pi * B * S.Abar ≤ Real.pi * B * (1 - Real.exp (-2 * D.tauAbs M)) := by
  have hm : IsFiniteMeasure D.data.m := D.isFiniteMeasure_posMeasure
  have hsol := S.superposition 1
  have hone := D.valid.W_of_core (D.valid.core_one hm)
  constructor
  · refine ⟨D.data_W_iff.1 ?_, ?_, ?_, ?_⟩
    · have hW := (hone.add D.valid (hsol.mem_W.smul D.valid (-1))).smul D.valid B
      convert hW using 1 <;> funext q <;>
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring
    · have h1 := M.scatter_add_ae (m := D.data.m) hone.memLp (hsol.mem_W.memLp.const_smul (-1 : ℝ))
      have h2 : ∀ᵐ q ∂D.phase, M.scatter ((fun _ => 1) + (-1 : ℝ) • (S.I + (1 : ℝ) • S.J)) q =
          (M.scatter (fun _ => 1) + M.scatter ((-1 : ℝ) • (S.I + (1 : ℝ) • S.J))) q := h1
      have h3 : ∀ᵐ q ∂D.phase, (S.DI + (1 : ℝ) • S.DJ) q
          + M.χ q.1 * (S.I + (1 : ℝ) • S.J) q =
            M.χs q.1 * M.scatter (S.I + (1 : ℝ) • S.J) q := hsol.transfer
      filter_upwards [h2, h3] with q q2 q3
      have h4 : (fun q => B * (1 - (S.I q + S.J q))) =
          B • ((fun _ => 1) + (-1 : ℝ) • (S.I + (1 : ℝ) • S.J)) := by
        funext q
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have h5 : M.scatter (fun _ => (1 : ℝ)) q = 1 := M.scatter_const (fun _ => 1) q
      rw [h4, M.scatter_smul, Pi.smul_apply, q2, Pi.add_apply, h5, M.scatter_smul]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Medium.χs, Medium.χa] at q3 ⊢
      linear_combination -B * q3
    · filter_upwards [hsol.incoming0] with q hq hc
      have h1 : S.I0 q + 1 * S.J0 q = 1 := hq hc
      rw [one_mul] at h1
      rw [h1, sub_self, mul_zero]
    · filter_upwards [hsol.incomingL] with q hq hc
      have h1 : S.IL q + 1 * S.JL q = 1 := hq hc
      rw [one_mul] at h1
      rw [h1, sub_self, mul_zero]
  · intro E DE E0 EL hE
    refine ⟨?_, mul_le_mul_of_nonneg_left (theorem2_part1 S).1 (by positivity)⟩
    have h := TransportData.emission_flux D.valid hsol (D.data_W_iff.2 hE.mem_W2) hE.transfer
      hE.incoming0 hE.incomingL hm
    have h1 : 1 * fluxUp D.Lx D.Ly EL + 1 * fluxDown D.Lx D.Ly E0 =
        B * (1 * (1 - D.data.out0 (S.I0 + (1 : ℝ) • S.J0))
          + 1 * (1 - D.data.outL (S.IL + (1 : ℝ) • S.JL))) := h
    have h2 := S.mean_out_symmetric
    have h3 : fluxDown D.Lx D.Ly E0 + fluxUp D.Lx D.Ly EL = 2 * B * S.Abar := by
      linear_combination h1 + (-2 * B) * h2
    linear_combination (Real.pi / 2) * h3

/-- The emission ceiling matches `2 π B τ_a` with asymptotic ratio `1` as `τ_a → 0⁺`, for `B >
0`. -/
theorem theorem2_emission_asymptotic {B : ℝ} (hB : 0 < B) :
    Tendsto (fun x : ℝ => Real.pi * B * (1 - Real.exp (-2 * x)) / (2 * Real.pi * B * x))
      (𝓝[>] 0) (𝓝 1) := by
  refine AbsorptionCalculus.tendsto_one_sub_exp_div.congr fun x => ?_
  have h1 : Real.pi * B ≠ 0 := by positivity
  rw [show 2 * Real.pi * B * x = Real.pi * B * (2 * x) by ring, mul_div_mul_left _ _ h1]

/-- **Theorem 2 (2), the diffusive ceiling.** Suppose `⟨χ_a⟩ ≤ χa` and `⟨χ_tr⁻¹⟩⁻¹ ≥ χH > 0` in
almost every layer. Then for every pair of admissible solutions the two-sided absorptance is at most
`min(1 - e^{-2 τ_a}, 2 B_c/(1 + B_c))`, which is at most
`min(1, 2 B_c/(1 + B_c), 2 τ_a/(1 + τ_a))`. -/
theorem theorem2_part2_diffusive (S : SlabPair D M) {χa χH : ℝ} (hχa : 0 ≤ χa) (hχH : 0 < χH)
    (ha : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), ∫ y, M.χa (y, z) ∂cellProb D.Lx D.Ly ≤ χa)
    (hH : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), χH ≤ layerHarmonic D.Lx D.Ly M.χtr z) :
    S.Abar ≤ min (1 - Real.exp (-2 * D.tauAbs M)) (2 * Bc χa χH D.L / (1 + Bc χa χH D.L)) ∧
      min (1 - Real.exp (-2 * D.tauAbs M)) (2 * Bc χa χH D.L / (1 + Bc χa χH D.L)) ≤
        min (min 1 (2 * Bc χa χH D.L / (1 + Bc χa χH D.L)))
          (2 * D.tauAbs M / (1 + D.tauAbs M)) := by
  obtain ⟨h1, h2⟩ := theorem2_part1 S
  refine ⟨le_min h1 ?_, ?_⟩
  · refine AbsorptionCalculus.le_two_mul_div_of_forall (Bc_nonneg D.L_pos.le) fun c => ?_
    rw [← S.net_symmetric]
    exact LayerTrial.slab_symmetric_primal D (S.superposition 1) hχa hχH ha hH c
  · exact le_min (le_min ((min_le_left _ _).trans (h2.trans (min_le_left _ _)))
      (min_le_right _ _)) ((min_le_left _ _).trans (h2.trans (min_le_right _ _)))

/-- **Theorem 2 (2), the antisymmetric bound.** For every bounded measurable medium, vacuum voids
included, and every pair of admissible solutions: `1 - R + T ≥ 2 L_*(τ_*, τ_tr)`, where `R` is the
two-sided average reflectance and `T` the transmittance. -/
theorem theorem2_part2_antisymmetric (S : SlabPair D M) :
    2 * Lstar (D.tauStar M) (D.tauTr M) ≤ 1 - S.Rbar + S.T0L := by
  have h := LayerTrial.Lstar_tauStar_le_net D M (S.superposition (-1))
  rw [LayerTrial.slab_net, S.fluxDown_superposition, S.fluxUp_superposition] at h
  have h1 := theorem2_reciprocity S
  rw [SlabPair.Rbar]
  linarith

/-- **Theorem 2 (2), separate bounds.** Let `Aub` be any upper bound of the average absorptance,
for example `1 - e^{-2τ_a}` or the diffusive one. Then `T ≥ max(0, L_* - Aub/2)`, and the average
reflectance is at most `1 - L_*` minus half of the average absorptance. -/
theorem theorem2_part2_separate (S : SlabPair D M) {Aub : ℝ} (hA : S.Abar ≤ Aub) :
    max 0 (Lstar (D.tauStar M) (D.tauTr M) - Aub / 2) ≤ S.T0L ∧
      S.Rbar ≤ 1 - Lstar (D.tauStar M) (D.tauTr M) - S.Abar / 2 ∧
      1 - Lstar (D.tauStar M) (D.tauTr M) - S.Abar / 2 ≤
        1 - Lstar (D.tauStar M) (D.tauTr M) := by
  have h1 := theorem2_part2_antisymmetric S
  have h2 := theorem2_reciprocity S
  have h3 := S.Abar_nonneg
  have h4 : S.Abar = 1 - S.Rbar - S.T0L := by
    rw [SlabPair.Abar, SlabPair.Rbar, ← h2]
    ring
  have h5 : 0 ≤ S.T0L := (slab_flux_bounds D M S.solI).2.1
  exact ⟨max_le h5 (by linarith), by linarith, by linarith⟩

/-- The layer bounds exclude vacuum voids and conservative regions: `χ_a > 0`, so `χ > 0` and
`ω₀ < 1`, almost everywhere. -/
theorem LayerBounds.abs_pos {Lx Ly : ℝ} {M : Medium SlabPos} {χa χtrH χtr χaH χ2H : ℝ}
    (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H) :
    ∀ᵐ x ∂halfPos Lx Ly, 0 < M.χa x ∧ 0 < M.χ x ∧ M.ω₀ x < 1 := by
  have hs : SFinite (cellProb Lx Ly) := by
    unfold cellProb
    infer_instance
  have hm : Measurable M.χa := by
    rw [← LayerTrial.orderCoeff_zero]
    exact LayerTrial.measurable_orderCoeff M 0
  have h : ∀ᵐ x ∂halfPos Lx Ly, 0 < M.χa x :=
    LayerTrial.ae_pos_of_harmonic hm hb.χaH_pos hb.le_absH
  filter_upwards [h] with x hx
  have h1 : 0 < (1 - M.ω₀ x) * M.χ x := hx
  have h2 : 0 ≤ 1 - M.ω₀ x := sub_nonneg.2 (M.ω₀_mem x).2
  have h3 : 0 < 1 - M.ω₀ x := pos_of_mul_pos_left h1 (M.χ_nonneg x)
  exact ⟨hx, pos_of_mul_pos_right h1 h2, by linarith⟩

/-- The layer-harmonic mean of `χ (1 - ω₀ g₂)` is at least the one of `χ_a`, so the bound `χ2H`
can always be chosen at least as large as `χaH`. -/
theorem layerHarmonic_abs_le {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (M : Medium SlabPos)
    (z : ℝ) :
    layerHarmonic Lx Ly M.χa z ≤
      layerHarmonic Lx Ly (fun x => M.χ x * (1 - M.ω₀ x * M.g 2 x)) z := by
  have hν : IsProbabilityMeasure (cellProb Lx Ly) := (halfData_valid hx hy).prob_ν
  have hle : ∀ x, M.χa x ≤ M.χ x * (1 - M.ω₀ x * M.g 2 x) := fun x => by
    have h1 := mul_le_of_le_one_right (M.ω₀_mem x).1 (M.g_mem 2 x).2
    have h2 := mul_le_mul_of_nonneg_left h1 (M.χ_nonneg x)
    simp only [Medium.χa]
    linarith
  unfold layerHarmonic
  refine ENNReal.toReal_mono ?_ (ENNReal.inv_le_inv.2 (lintegral_mono fun y =>
    ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (hle (y, z)))))
  rw [ENNReal.inv_ne_top]
  intro h0
  have hm : Measurable fun y : ℝ × ℝ =>
      (ENNReal.ofReal (M.χ (y, z) * (1 - M.ω₀ (y, z) * M.g 2 (y, z))))⁻¹ :=
    ((LayerTrial.measurable_orderCoeff M 2).comp measurable_prodMk_right).ennreal_ofReal.inv
  have h1 := (lintegral_eq_zero_iff hm).1 h0
  have h2 : ∀ᵐ y ∂cellProb Lx Ly, False := by
    filter_upwards [h1] with y hy
    have h3 : (ENNReal.ofReal (M.χ (y, z) * (1 - M.ω₀ (y, z) * M.g 2 (y, z))))⁻¹ = 0 := hy
    exact ENNReal.ofReal_ne_top (ENNReal.inv_eq_zero.1 h3)
  exact (Eventually.exists h2).elim fun _ h => h

/-- The upper bounds of the layer means of `χ_a` and `χ_tr` are positive. -/
theorem LayerBounds.pos {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {χa χtrH χtr χaH χ2H : ℝ} (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H) :
    0 < χa ∧ 0 < χtr := by
  have hν : IsProbabilityMeasure (cellProb Lx Ly) := (halfData_valid hx hy).prob_ν
  have key : ∀ (l : ℕ) {A H : ℝ}, 0 < H →
      (∀ᵐ z ∂volume.restrict (Ioi 0),
        ∫ y, LayerTrial.orderCoeff M l (y, z) ∂cellProb Lx Ly ≤ A) →
      (∀ᵐ z ∂volume.restrict (Ioi 0),
        H ≤ layerHarmonic Lx Ly (LayerTrial.orderCoeff M l) z) → 0 < A := by
    intro l A H hH hA hHl
    have hne : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]
      simp
    obtain ⟨z, h1, h2⟩ := (hA.and hHl).exists
    refine lt_of_lt_of_le ?_ h1
    have hm : Measurable fun y : ℝ × ℝ => LayerTrial.orderCoeff M l (y, z) :=
      (LayerTrial.measurable_orderCoeff M l).comp measurable_prodMk_right
    obtain ⟨C, hC⟩ := LayerTrial.exists_orderCoeff_bound M l
    have hi : Integrable (fun y : ℝ × ℝ => LayerTrial.orderCoeff M l (y, z)) (cellProb Lx Ly) :=
      Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun y => hC _)
    have hnn : ∀ y : ℝ × ℝ, 0 ≤ LayerTrial.orderCoeff M l (y, z) := fun y =>
      (LayerTrial.orderCoeff_mem M l _).1
    refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
    have h3 := (integral_eq_zero_iff_of_nonneg hnn hi).1 h0.symm
    have h4 : ∫⁻ y, (ENNReal.ofReal (LayerTrial.orderCoeff M l (y, z)))⁻¹ ∂cellProb Lx Ly ≠ ∞ :=
      ne_top_of_le_ne_top (by simp [hH]) (LayerTrial.lintegral_inv_le h2)
    have h5 : ∀ᵐ y ∂cellProb Lx Ly, (ENNReal.ofReal (LayerTrial.orderCoeff M l (y, z)))⁻¹ < ∞ :=
      ae_lt_top hm.ennreal_ofReal.inv h4
    obtain ⟨y, h6, h7⟩ := (h3.and h5).exists
    have h8 : LayerTrial.orderCoeff M l (y, z) = 0 := h6
    simp [h8] at h7
  refine ⟨key 0 hb.χaH_pos ?_ ?_, key 1 hb.χtrH_pos hb.tr_le hb.le_trH⟩
  · rw [LayerTrial.orderCoeff_zero]
    exact hb.abs_le
  · rw [LayerTrial.orderCoeff_zero]
    exact hb.le_absH

/-- **Theorem 2 (3), the zero floor.** For every bounded measurable medium, vacuum voids included, the
Bond albedo of every admissible solution in the half-space with unit isotropic illumination of
`z = 0` is non-negative. The layer bounds are not needed. -/
theorem theorem2_part3_nonneg {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {I DI : SlabPos × S2 → ℝ} {I0 : (ℝ × ℝ) × S2 → ℝ} (hI : IsHalfSolution Lx Ly M I DI I0) :
    0 ≤ fluxDown Lx Ly I0 :=
  LayerTrial.half_flux_nonneg hx hy hI

/-- **Theorem 2 (3), half-space solutions.** If the layer means of the medium satisfy the bounds
`LayerBounds` (with positive lower bounds `χtrH`, `χaH`, `χ2H`), then the Bond albedo of every
admissible solution in the half-space `T² × (0, ∞)` with unit isotropic illumination of `z = 0` lies
between `max(0, bondLower)` and `bondUpper`. -/
theorem theorem2_part3_halfspace {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {χa χtrH χtr χaH χ2H : ℝ} (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H)
    {I DI : SlabPos × S2 → ℝ} {I0 : (ℝ × ℝ) × S2 → ℝ} (hI : IsHalfSolution Lx Ly M I DI I0) :
    max 0 (bondLower χa χtrH) ≤ fluxDown Lx Ly I0 ∧
      fluxDown Lx Ly I0 ≤ bondUpper χtr χaH χ2H := by
  obtain ⟨ha, ht⟩ := hb.pos hx hy
  refine ⟨max_le (theorem2_part3_nonneg hx hy hI) ?_, ?_⟩
  · exact AbsorptionCalculus.sandwich_lower_of_forall fun c =>
      LayerTrial.half_primal hx hy hI ha hb.χtrH_pos hb.abs_le hb.le_trH c
  · exact AbsorptionCalculus.sandwich_upper_of_forall ht hb.χaH_pos hb.χ2H_pos fun c k hk =>
      LayerTrial.half_dual hx hy hI ht.le hb.χaH_pos hb.χ2H_pos hb.tr_le hb.le_absH hb.le_2H c hk

/-- **Theorem 2 (3), `T = 0` for a half-space solution.** Every admissible half-space solution `I` has
a trace on each section `z = H`: the trace on the upper face of the slab `0 < z < H`, in whose
transport space the restriction of `I` lies. The upward flux of these traces tends to `0` as `H → ∞`.
The layer bounds are not needed, and vacuum voids are allowed. -/
theorem theorem2_part3_zero_transmittance {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    {M : Medium SlabPos} {I DI : SlabPos × S2 → ℝ} {I0 : (ℝ × ℝ) × S2 → ℝ}
    (hI : IsHalfSolution Lx Ly M I DI I0) :
    (∀ H, ∀ hH : 0 < H, ∃ J, (⟨Lx, Ly, H, hx, hy, hH⟩ : Slab).W2 I DI I0 J) ∧
      ∀ J : ℝ → (ℝ × ℝ) × S2 → ℝ,
        (∀ H, ∀ hH : 0 < H, (⟨Lx, Ly, H, hx, hy, hH⟩ : Slab).W2 I DI I0 (J H)) →
          Tendsto (fun H => fluxUp Lx Ly (J H)) atTop (𝓝 0) := by
  refine ⟨fun H hH => ?_, fun J hJ => HalfTrace.tendsto_fluxUp hx hy hI.mem_W2 hJ⟩
  obtain ⟨J, hJ, -⟩ := HalfTrace.exists_trace hx hy hI.mem_W2 hH
  exact ⟨J, hJ⟩

/-- **Theorem 2 (3), the transmittances tend to `0`.** `T n` is the transmittance of an admissible
solution with the incoming intensities `1` and `0` in a slab of thickness `L n → ∞`. All slabs are
cut out of the same half-space, whose layer means satisfy the bounds `LayerBounds`. Then `T n → 0`.
Convergence of the reflectances is not assumed. -/
theorem theorem2_part3_transmittance {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {χa χtrH χtr χaH χ2H : ℝ} (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H)
    {L T : ℕ → ℝ} (hL : ∀ n, 0 < L n) (hlim : Tendsto L atTop atTop)
    (hsol : ∀ n, ∃ I DI I0 IL, (⟨Lx, Ly, L n, hx, hy, hL n⟩ : Slab).IsSolution M 1 0 I DI I0 IL ∧
      T n = fluxUp Lx Ly IL) :
    Tendsto T atTop (𝓝 0) := by
  choose I DI I0 IL hsol hTn using hsol
  have hD := fun n => (Slab.data_solution_iff ⟨Lx, Ly, L n, hx, hy, hL n⟩).2 (hsol n)
  have h1 : Tendsto (fun n => 2 * (1 / 8 + 1 / (3 * χtrH)) / √(L n)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hlim).const_div_atTop _
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h1
  · rw [hTn n]
    exact (slab_flux_bounds ⟨Lx, Ly, L n, hx, hy, hL n⟩ M (hsol n)).2.1
  · rw [hTn n]
    exact LayerTrial.slab_transmission_le ⟨Lx, Ly, L n, hx, hy, hL n⟩ (hD n) hb.χtrH_pos
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hb.le_trH)

/-- **Theorem 2 (3), limits of finite slabs.** `A n` and `T n` are the reflectance and the
transmittance of admissible solutions with the incoming intensities `1` and `0` in slabs of thickness
`L n → ∞` cut out of the same half-space,
whose layer means satisfy the bounds `LayerBounds`. If `A n` converges, then its limit satisfies the
same two bounds as the albedo of a half-space solution. The transmittances tend to `0`, also without
this condition (`theorem2_part3_transmittance`). -/
theorem theorem2_part3_limit {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {χa χtrH χtr χaH χ2H : ℝ} (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H)
    {L A T : ℕ → ℝ} (hL : ∀ n, 0 < L n) (hlim : Tendsto L atTop atTop)
    (hsol : ∀ n, ∃ I DI I0 IL, (⟨Lx, Ly, L n, hx, hy, hL n⟩ : Slab).IsSolution M 1 0 I DI I0 IL ∧
      A n = fluxDown Lx Ly I0 ∧ T n = fluxUp Lx Ly IL)
    {Ainf : ℝ} (hA : Tendsto A atTop (𝓝 Ainf)) :
    max 0 (bondLower χa χtrH) ≤ Ainf ∧ Ainf ≤ bondUpper χtr χaH χ2H ∧
      Tendsto T atTop (𝓝 0) := by
  obtain ⟨ha, ht⟩ := hb.pos hx hy
  have hT := theorem2_part3_transmittance hx hy hb hL hlim (T := T) fun n => by
    obtain ⟨I, DI, I0, IL, h, -, hTn⟩ := hsol n
    exact ⟨I, DI, I0, IL, h, hTn⟩
  choose I DI I0 IL hsol hAn _ using hsol
  have hD := fun n => (Slab.data_solution_iff ⟨Lx, Ly, L n, hx, hy, hL n⟩).2 (hsol n)
  have hres : ∀ (n : ℕ) {p : ℝ → Prop}, (∀ᵐ z ∂volume.restrict (Ioi 0), p z) →
      ∀ᵐ z ∂volume.restrict (Ioo 0 (L n)), p z := fun n p hp =>
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hp
  have hflux := fun n => slab_flux_bounds ⟨Lx, Ly, L n, hx, hy, hL n⟩ M (hsol n)
  have hdecay : ∀ (c : ℝ) {k : ℝ}, 0 < k →
      Tendsto (fun n => LayerTrial.decay c k (L n) ^ 2) atTop (𝓝 0) := fun c k hk => by
    have h1 : Tendsto (fun n => -k * L n) atTop atBot :=
      hlim.const_mul_atTop_of_neg (by linarith)
    have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul c).pow 2
    simpa [LayerTrial.decay] using h2
  have hA4 : Tendsto (fun n => (1 - A n) / 4) atTop (𝓝 ((1 - Ainf) / 4)) :=
    (hA.const_sub 1).div_const 4
  refine ⟨max_le (ge_of_tendsto' hA fun n => ?_) ?_, ?_, hT⟩
  · rw [hAn n]
    exact (hflux n).1
  · refine AbsorptionCalculus.sandwich_lower_of_forall fun c => ?_
    have hκ : 0 < √(3 * χa * χtrH) := by
      have := hb.χtrH_pos
      positivity
    have h1 : Tendsto (fun n => (1 - c) ^ 2 / 2 + c ^ 2 * √(χa / (3 * χtrH))
        + LayerTrial.decay c (√(3 * χa * χtrH)) (L n) ^ 2 / 2) atTop
          (𝓝 ((1 - c) ^ 2 / 2 + c ^ 2 * √(χa / (3 * χtrH)))) := by
      simpa using ((hdecay c hκ).div_const 2).const_add
        ((1 - c) ^ 2 / 2 + c ^ 2 * √(χa / (3 * χtrH)))
    refine le_of_tendsto_of_tendsto' hA4 h1 fun n => ?_
    rw [hAn n]
    exact LayerTrial.slab_primal ⟨Lx, Ly, L n, hx, hy, hL n⟩ (hD n) ha hb.χtrH_pos
      (hres n hb.abs_le) (hres n hb.le_trH) c
  · refine AbsorptionCalculus.sandwich_upper_of_forall ht hb.χaH_pos hb.χ2H_pos fun c k hk => ?_
    have h1 : Tendsto (fun n => 2 / 3 * c - c ^ 2 * (1 / 4 + χtr / (6 * k)
        + k / 2 * (1 / (9 * χaH) + 4 / (45 * χ2H))) - LayerTrial.decay c k (L n) ^ 2 / 4) atTop
          (𝓝 (2 / 3 * c - c ^ 2 * (1 / 4 + χtr / (6 * k)
            + k / 2 * (1 / (9 * χaH) + 4 / (45 * χ2H))))) := by
      simpa using ((hdecay c hk).div_const 4).const_sub (2 / 3 * c - c ^ 2 * (1 / 4 + χtr / (6 * k)
        + k / 2 * (1 / (9 * χaH) + 4 / (45 * χ2H))))
    refine le_of_tendsto_of_tendsto' h1 hA4 fun n => ?_
    rw [hAn n]
    exact LayerTrial.slab_dual ⟨Lx, Ly, L n, hx, hy, hL n⟩ (hD n) ht.le hb.χaH_pos hb.χ2H_pos
      (hres n hb.tr_le) (hres n hb.le_absH) (hres n hb.le_2H) c hk

theorem layerHarmonic_of_const {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {f : SlabPos → ℝ} {a : ℝ}
    (ha : 0 < a) (hf : ∀ x, f x = a) (z : ℝ) : layerHarmonic Lx Ly f z = a := by
  have hν : IsProbabilityMeasure (cellProb Lx Ly) := (halfData_valid hx hy).prob_ν
  simp [layerHarmonic, hf, ha.le]

/-- In a homogeneous medium all layer means are the constant coefficients. -/
theorem layerBounds_homogeneous {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {c w g₁ g₂ : ℝ} (hc : 0 < c) (hw : w < 1) (h1 : ∀ x, M.χ x = c) (h2 : ∀ x, M.ω₀ x = w)
    (h3 : ∀ x, M.g 1 x = g₁) (h4 : ∀ x, M.g 2 x = g₂) :
    0 < (1 - w) * c ∧ 0 < c * (1 - w * g₁) ∧ 0 < c * (1 - w * g₂) ∧
      ((1 - w) * c) / (c * (1 - w * g₁)) = (1 - w) / (1 - w * g₁) ∧
      ((1 - w) * c) / (c * (1 - w * g₂)) = (1 - w) / (1 - w * g₂) ∧
      LayerBounds Lx Ly M ((1 - w) * c) (c * (1 - w * g₁)) (c * (1 - w * g₁)) ((1 - w) * c)
        (c * (1 - w * g₂)) := by
  have hν : IsProbabilityMeasure (cellProb Lx Ly) := (halfData_valid hx hy).prob_ν
  let x₀ : SlabPos := ((0, 0), 0)
  have hw0 : 0 ≤ w := h2 x₀ ▸ (M.ω₀_mem x₀).1
  have hg1 : w * g₁ ≤ w := mul_le_of_le_one_right hw0 (h3 x₀ ▸ (M.g_mem 1 x₀).2)
  have hg2 : w * g₂ ≤ w := mul_le_of_le_one_right hw0 (h4 x₀ ▸ (M.g_mem 2 x₀).2)
  have p0 : 0 < (1 - w) * c := mul_pos (by linarith) hc
  have p1 : 0 < c * (1 - w * g₁) := mul_pos hc (by linarith)
  have p2 : 0 < c * (1 - w * g₂) := mul_pos hc (by linarith)
  have ea : ∀ x, M.χa x = (1 - w) * c := fun x => by rw [Medium.χa, h1, h2]
  have et : ∀ x, M.χtr x = c * (1 - w * g₁) := fun x => by rw [Medium.χtr, h1, h2, h3]
  have e2 : ∀ x, M.χ x * (1 - M.ω₀ x * M.g 2 x) = c * (1 - w * g₂) := fun x => by
    rw [h1, h2, h4]
  refine ⟨p0, p1, p2, ?_, ?_, ⟨p1, p0, p2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [mul_comm (1 - w) c, mul_div_mul_left _ _ hc.ne']
  · rw [mul_comm (1 - w) c, mul_div_mul_left _ _ hc.ne']
  · exact Eventually.of_forall fun z => by simp [ea]
  · exact Eventually.of_forall fun z => (layerHarmonic_of_const hx hy p1 et z).ge
  · exact Eventually.of_forall fun z => by simp [et]
  · exact Eventually.of_forall fun z => (layerHarmonic_of_const hx hy p0 ea z).ge
  · exact Eventually.of_forall fun z => (layerHarmonic_of_const hx hy p2 e2 z).ge

/-- **Theorem 2 (3), asymptotic ratio one.** For homogeneous half-spaces with extinction `c > 0`,
albedo `ω₀ < 1` and constant moments `g₁`, `g₂`, put `ε₁ = (1-ω₀)/(1-ω₀g₁)` and
`ε₂ = (1-ω₀)/(1-ω₀g₂)`. Then `1 - A = (4/√3) √ε₁ (1 + o(1))` as `ε₁, ε₂ → 0`, for every admissible
solution with unit isotropic illumination of `z = 0`. -/
theorem theorem2_part3_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Lx Ly : ℝ), 0 < Lx → 0 < Ly → ∀ (M : Medium SlabPos) (c w g₁ g₂ : ℝ),
      0 < c → w < 1 → (∀ x, M.χ x = c) → (∀ x, M.ω₀ x = w) → (∀ x, M.g 1 x = g₁) →
      (∀ x, M.g 2 x = g₂) → (1 - w) / (1 - w * g₁) < δ → (1 - w) / (1 - w * g₂) < δ →
      ∀ I DI I0, IsHalfSolution Lx Ly M I DI I0 →
        |(1 - fluxDown Lx Ly I0) / (4 / √3 * √((1 - w) / (1 - w * g₁))) - 1| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := AbsorptionCalculus.sandwich_asymptotic hη
  refine ⟨δ, hδ, fun Lx Ly hx hy M c w g₁ g₂ hc hw h1 h2 h3 h4 hd1 hd2 I DI I0 hI => ?_⟩
  obtain ⟨p0, p1, p2, r1, r2, hb⟩ := layerBounds_homogeneous hx hy hc hw h1 h2 h3 h4
  obtain ⟨b1, b2⟩ := theorem2_part3_halfspace hx hy hb hI
  obtain ⟨a1, a2⟩ := h _ _ _ p0 p1 p2 (r1 ▸ hd1) (r2 ▸ hd2)
  have hpos : 0 < 4 / √3 * √((1 - w) * c / (c * (1 - w * g₁))) := by positivity
  rw [← r1]
  exact AbsorptionCalculus.ratio_of_sandwich hpos ((le_max_right _ _).trans b1) b2 a1 a2

/-- **Theorem 2 (3), asymptotics of both bounds.** For a homogeneous half-space, with its positive
opacities as the layer bounds, the two ends of the sandwich depend only on `ε₁ = χ_a/χ_tr` and `ε₂ = χ_a/(χ (1 - ω₀
g₂))`. Both give `1 - A = (4/√3) √ε₁ (1 + o(1))` as `ε₁, ε₂ → 0`. -/
theorem theorem2_part3_bounds_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χa χtr χ2 : ℝ, 0 < χa → 0 < χtr → 0 < χ2 →
      χa / χtr < δ → χa / χ2 < δ →
        |(1 - bondLower χa χtr) / (4 / √3 * √(χa / χtr)) - 1| ≤ η ∧
          |(1 - bondUpper χtr χa χ2) / (4 / √3 * √(χa / χtr)) - 1| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := AbsorptionCalculus.sandwich_asymptotic hη
  exact ⟨δ, hδ, fun χa χtr χ2 ha ht h2 => h χa χtr χ2 ha ht h2⟩

/-- **Theorem 2 (3), asymptotic ratio one in the finite-slab limit convention.** The medium is
homogeneous as in `theorem2_part3_asymptotic`, and the reflectances of the slabs are assumed to
converge. -/
theorem theorem2_part3_asymptotic_limit {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly) (M : Medium SlabPos)
      (c w g₁ g₂ : ℝ), 0 < c → w < 1 → (∀ x, M.χ x = c) → (∀ x, M.ω₀ x = w) →
      (∀ x, M.g 1 x = g₁) → (∀ x, M.g 2 x = g₂) →
      (1 - w) / (1 - w * g₁) < δ → (1 - w) / (1 - w * g₂) < δ →
      ∀ (L A : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        (∀ n, ∃ I DI I0 IL, (⟨Lx, Ly, L n, hx, hy, hL n⟩ : Slab).IsSolution M 1 0 I DI I0 IL ∧
          A n = fluxDown Lx Ly I0) →
        ∀ Ainf, Tendsto A atTop (𝓝 Ainf) →
          |(1 - Ainf) / (4 / √3 * √((1 - w) / (1 - w * g₁))) - 1| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := AbsorptionCalculus.sandwich_asymptotic hη
  refine ⟨δ, hδ, fun Lx Ly hx hy M c w g₁ g₂ hc hw h1 h2 h3 h4 hd1 hd2 L A hL hlim hsol Ainf hA =>
    ?_⟩
  obtain ⟨p0, p1, p2, r1, r2, hb⟩ := layerBounds_homogeneous hx hy hc hw h1 h2 h3 h4
  choose I DI I0 IL hs hAn using hsol
  obtain ⟨b1, b2, -⟩ := theorem2_part3_limit hx hy hb hL hlim (A := A)
    (T := fun n => fluxUp Lx Ly (IL n))
    (fun n => ⟨I n, DI n, I0 n, IL n, hs n, hAn n, rfl⟩) hA
  obtain ⟨a1, a2⟩ := h _ _ _ p0 p1 p2 (r1 ▸ hd1) (r2 ▸ hd2)
  have hpos : 0 < 4 / √3 * √((1 - w) * c / (c * (1 - w * g₁))) := by positivity
  rw [← r1]
  exact AbsorptionCalculus.ratio_of_sandwich hpos ((le_max_right _ _).trans b1) b2 a1 a2

/-- A Legendre moment of order `l ≥ 1` does not reach `±1`: `P_l = ±1` only at finitely many
points, and the phase function has mean one. -/
theorem mul_moment_ne_one {X : Type*} [MeasurableSpace X] (M : Medium X) {l : ℕ} (hl : 1 ≤ l)
    (x : X) {σ : ℝ} (hσ : |σ| = 1) : σ * M.g l x ≠ 1 := by
  intro h
  have hp := (M.isPhase x).intervalIntegrable
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  have hPc : Continuous fun t : ℝ => σ * (legendreP l).eval t := by fun_prop
  have hi : IntervalIntegrable (fun t => M.p x t * (1 - σ * (legendreP l).eval t)) volume (-1) 1 :=
    hp.mul_continuousOn (by fun_prop)
  have hi2 : IntervalIntegrable (fun t => M.p x t * (legendreP l).eval t) volume (-1) 1 :=
    hp.mul_continuousOn (by fun_prop)
  have h0 : ∫ t in (-1 : ℝ)..1, M.p x t * (1 - σ * (legendreP l).eval t) = 0 := by
    have h1 : ∀ t : ℝ, M.p x t * (1 - σ * (legendreP l).eval t) =
        M.p x t - σ * (M.p x t * (legendreP l).eval t) := fun t => by ring
    simp only [h1]
    rw [intervalIntegral.integral_sub hp (hi2.const_mul σ), intervalIntegral.integral_const_mul]
    have h2 := M.p_normalized x
    simp only [Medium.g] at h
    linarith
  have hnn : ∀ t ∈ Ioc (-1 : ℝ) 1, 0 ≤ M.p x t * (1 - σ * (legendreP l).eval t) := fun t ht => by
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    refine mul_nonneg (M.p_nonneg x t ht') (sub_nonneg.2 ((le_abs_self _).trans ?_))
    rw [abs_mul, hσ, one_mul]
    exact abs_legendreP_le_one l ht'
  rw [intervalIntegral.integral_of_le (by norm_num)] at h0
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hnn)) hi.1).1 h0
  -- the exceptional directions
  have hq : legendreP l - Polynomial.C (1 / σ) ≠ 0 := fun h2 => by
    have h3 := natDegree_legendreP l
    rw [sub_eq_zero.1 h2, Polynomial.natDegree_C] at h3
    omega
  have hfin : (legendreP l - Polynomial.C (1 / σ)).rootSet ℝ |>.Finite :=
    Polynomial.rootSet_finite _ _
  have h2 : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), 1 - σ * (legendreP l).eval t ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have h3 := hfin.countable.ae_notMem volume
    filter_upwards [h3] with t ht h4
    refine ht ((Polynomial.mem_rootSet_of_ne hq).2 ?_)
    have h5 : (legendreP l).eval t = 1 / σ := by
      rw [eq_div_iff hσ0]
      linarith
    simp [h5]
  have h3 : ∫ t in Ioc (-1 : ℝ) 1, M.p x t = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h1, h2] with t h4 h5
    have h6 : M.p x t * (1 - σ * (legendreP l).eval t) = 0 := h4
    exact (mul_eq_zero.1 h6).resolve_right h5
  have h4 := M.p_normalized x
  rw [intervalIntegral.integral_of_le (by norm_num), h3] at h4
  norm_num at h4

/-- For a fixed phase function `p ∈ L¹` the moments satisfy `g_ℓ < 1` for `ℓ ≥ 1`, so
`(1-ω₀)/(1-ω₀g_ℓ) → 0` as `ω₀ → 1⁻`. -/
theorem theorem2_part3_nondegenerate {X : Type*} [MeasurableSpace X] (M : Medium X) {l : ℕ}
    (hl : 1 ≤ l) (x : X) :
    |M.g l x| < 1 ∧
      Tendsto (fun w : ℝ => (1 - w) / (1 - w * M.g l x)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨h1, h2⟩ := M.g_mem l x
  have h3 := mul_moment_ne_one M hl x (σ := 1) (by simp)
  have h4 := mul_moment_ne_one M hl x (σ := -1) (by simp)
  rw [one_mul] at h3
  have h5 : M.g l x < 1 := lt_of_le_of_ne h2 h3
  have h6 : -1 < M.g l x := lt_of_le_of_ne h1 fun h => h4 (by rw [← h]; norm_num)
  refine ⟨abs_lt.2 ⟨h6, h5⟩, ?_⟩
  have h7 : ContinuousAt (fun w : ℝ => (1 - w) / (1 - w * M.g l x)) 1 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [one_mul]
    linarith
  have h8 := h7.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  simpa using h8

end RadiativeBounds
