-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.DiffusionResistance

/-!
# The primal bound for diffusion potentials

In a conservative slab the trial function `c₀ + (c_L - c₀) u(x)` with a diffusion potential `u` has
no collision energy, and the dual energy of its derivative is `(c_L - c₀)² E[u]/3`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

variable {D : Slab} {M : Medium SlabPos}

/-- The dual energy of `c Ω·∇u` on odd functions is at most `c² E[u]/3`. -/
theorem Slab.Potential.dualEnergy (hc : M.Conservative) {u : SlabPos → ℝ} {du : SlabPos → E3}
    (h : D.Potential M u du) (c : ℝ) :
    D.data.DualEnergyOdd M (fun q => c * ⟪du q.1, (q.2 : E3)⟫) (c ^ 2 * D.gradEnergy M du / 3) := by
  intro f hf _
  have hχm := M.measurable_transport_χ
  have hdu := h.mem_H1.memLp_grad
  have hdum : AEStronglyMeasurable (fun q : SlabPos × S2 => du q.1)
      (D.posMeasure.prod sphereProb) := hdu.aestronglyMeasurable.comp_fst
  have hin : AEStronglyMeasurable (fun q : SlabPos × S2 => ⟪du q.1, (q.2 : E3)⟫)
      (D.posMeasure.prod sphereProb) :=
    hdum.inner (measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable
  have hle : ∀ q : SlabPos × S2, |⟪du q.1, (q.2 : E3)⟫| ≤ ‖du q.1‖ := fun q => by
    have := norm_inner_le_norm (𝕜 := ℝ) (du q.1) (q.2 : E3)
    rwa [norm_eq_of_mem_sphere, mul_one] at this
  have hinL : MemLp (fun q : SlabPos × S2 => ⟪du q.1, (q.2 : E3)⟫) 2
      (D.posMeasure.prod sphereProb) :=
    (hdu.comp_fst sphereProb).of_le hin (ae_of_all _ hle)
  set g : SlabPos × S2 → ℝ := fun q => c * ⟪du q.1, (q.2 : E3)⟫ with hg
  set r : SlabPos × S2 → ℝ := fun q => ⟪(c / M.χtr q.1) • du q.1, (q.2 : E3)⟫ with hr
  have hre : ∀ q, r q = c / M.χtr q.1 * ⟪du q.1, (q.2 : E3)⟫ := fun q => real_inner_smul_left _ _ _
  have hrm : AEStronglyMeasurable r (D.posMeasure.prod sphereProb) := by
    have h1 : r = fun q => c / M.χtr q.1 * ⟪du q.1, (q.2 : E3)⟫ := funext hre
    rw [h1]
    exact ((measurable_const.div hχm).comp measurable_fst).aestronglyMeasurable.mul hin
  have hvoid : ∀ᵐ q : SlabPos × S2 ∂(D.posMeasure.prod sphereProb),
      M.χtr q.1 = 0 → du q.1 = 0 := Medium.ae_fst h.void
  have hKr : ∀ᵐ q ∂(D.posMeasure.prod sphereProb), M.collision r q = g q := by
    filter_upwards [hvoid] with q hq
    have h1 : M.collision r q = M.χtr q.1 * r q := by
      have h2 := M.scatter_linear (fun x => (c / M.χtr x) • du x) q
      have h3 : M.scatter r q = M.g 1 q.1 * r q := h2
      rw [Medium.collision, h3, Medium.χtr, hc]
      ring
    rw [h1, hre, hg]
    by_cases h0 : M.χtr q.1 = 0
    · simp [h0, hq h0]
    · field_simp
  have hgr : ∀ q, g q * r q = c ^ 2 * (⟪du q.1, (q.2 : E3)⟫ ^ 2 / M.χtr q.1) := fun q => by
    rw [hre, hg]
    ring
  have hint : Integrable (fun q => g q * r q) (D.posMeasure.prod sphereProb) := by
    refine ((h.finite.comp_fst sphereProb).const_mul (c ^ 2)).mono'
      ((hinL.const_mul c).aestronglyMeasurable.mul hrm) (ae_of_all _ fun q => ?_)
    have h0 := M.χtr_nonneg q.1
    rw [hgr, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h0) (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle q) 2
  have hval : ∫ q, g q * r q ∂(D.posMeasure.prod sphereProb) = c ^ 2 * D.gradEnergy M du / 3 := by
    rw [integral_prod _ hint]
    simp only [hgr, integral_const_mul, integral_div, integral_inner_sq_sphereProb]
    rw [Slab.gradEnergy, mul_div_assoc, ← integral_div]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  let A : ℕ → Set SlabPos := fun n => {x | 1 / ((n : ℝ) + 1) ≤ M.χtr x}
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_le measurable_const hχm
  have hmono : Monotone A := fun i j hij x hx =>
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
      (by exact_mod_cast Nat.succ_le_succ hij)).trans hx
  have hAr : ∀ n, MemLp (fun q : SlabPos × S2 => (A n).indicator (fun _ => r q) q.1) 2
      (D.posMeasure.prod sphereProb) := by
    intro n
    have e : (fun q : SlabPos × S2 => (A n).indicator (fun _ => r q) q.1) =
        (Prod.fst ⁻¹' A n).indicator r := by
      funext q
      by_cases hq : q.1 ∈ A n
      · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' A n from hq)]
      · rw [indicator_of_notMem hq, indicator_of_notMem (show q ∉ Prod.fst ⁻¹' A n from hq)]
    rw [e]
    refine hinL.of_le_mul (c := |c| * ((n : ℝ) + 1)) (hrm.indicator (measurable_fst (hAm n)))
      (ae_of_all _ fun q => ?_)
    by_cases hq : q.1 ∈ A n
    · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' A n from hq), hre, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : 1 / ((n : ℝ) + 1) ≤ M.χtr q.1 := hq
      have h2 : 0 < M.χtr q.1 := lt_of_lt_of_le (by positivity) h1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, div_le_iff₀ h2, mul_assoc]
      refine le_mul_of_one_le_right (abs_nonneg _) ?_
      rwa [div_le_iff₀' (by positivity)] at h1
    · rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' A n from hq), norm_zero]
      positivity
  have hcover : ∀ᵐ q ∂(D.posMeasure.prod sphereProb), q.1 ∉ ⋃ n, A n → g q = 0 := by
    filter_upwards [hvoid] with q hq hqA
    have h0 : M.χtr q.1 = 0 := by
      by_contra h1
      have h2 : 0 < M.χtr q.1 := lt_of_le_of_ne (M.χtr_nonneg _) (Ne.symm h1)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h2
      exact hqA (mem_iUnion.2 ⟨n, hn.le⟩)
    simp [hg, hq h0]
  have h1 := M.dual_energy_of_collision_eq hKr (hinL.const_mul c) hrm hint A hAm hmono hAr hcover hf
  rw [hval] at h1
  exact h1

/-- The primal bound for the trial function `c₀ + (c_L - c₀) u`. -/
theorem Slab.Potential.primal (hc : M.Conservative) {I DI : SlabPos × S2 → ℝ}
    {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.IsSolution M 1 0 I DI I0 IL)
    {u : SlabPos → ℝ} {du : SlabPos → E3} (h : D.Potential M u du) (c0 cL : ℝ) :
    (1 - fluxDown D.Lx D.Ly I0) / 4 ≤
      (cL - c0) ^ 2 * D.gradEnergy M du / 3 + (1 - c0) ^ 2 / 2 + cL ^ 2 / 2 := by
  have w1 := D.H1_one.mul_dir (s := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  have w2 := h.mem_H1.mul_dir (s := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  have w3 := (w1.smul D.valid c0).add D.valid (w2.smul D.valid (cL - c0))
  have w : D.data.W (fun q => c0 + (cL - c0) * u q.1)
      (fun q => (cL - c0) * ⟪du q.1, (q.2 : E3)⟫) (fun _ => c0) (fun _ => cL) := by
    convert w3 using 1 <;> funext q <;> simp
  have hE : D.data.energy M (fun q => c0 + (cL - c0) * u q.1) = 0 := by
    have h1 : ∀ q : SlabPos × S2, M.collision (fun q => c0 + (cL - c0) * u q.1) q = 0 := fun q => by
      have h2 := M.scatter_const (fun x => c0 + (cL - c0) * u x) q
      rw [Medium.collision, h2, hc]
      ring
    simp only [TransportData.energy, h1, mul_zero, integral_zero]
  have h1 := (D.data_solution_iff.2 hI).primal_bound D.valid w (ae_of_all _ fun q => rfl)
    (ae_of_all _ fun q => rfl) (ae_of_all _ fun q => rfl) (h.dualEnergy hc (cL - c0))
  rw [hE, D.valid.half_const, D.valid.half_const] at h1
  have h2 : 1 * (1 * (1 - fluxDown D.Lx D.Ly I0) / 4) + 1 * (0 * (0 - fluxUp D.Lx D.Ly IL) / 4) ≤
      0 + (cL - c0) ^ 2 * D.gradEnergy M du / 3 + 1 * ((1 - c0) ^ 2 / 2)
        + 1 * ((0 - cL) ^ 2 / 2) := h1
  linarith

/-- The upper bound of the transmittance by the homogenized diffusion resistance. -/
theorem transmittance_le_of_tauEff (hc : M.Conservative) {I DI : SlabPos × S2 → ℝ}
    {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.IsSolution M 1 0 I DI I0 IL) :
    1 - fluxDown D.Lx D.Ly I0 ≤ 4 / (3 * D.tauEff M + 4) := by
  obtain ⟨hA, -, -⟩ := slab_flux_bounds D M hI
  set T := 1 - fluxDown D.Lx D.Ly I0 with hT
  have hT1 : T ≤ 1 := by linarith
  rw [D.tauEff_eq]
  rcases (D.potentialEnergies M).eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty, inv_zero]
    norm_num
    exact hT1
  obtain ⟨h1, h2⟩ := D.potentialEnergies_pos M h
  -- the bound for one potential
  have key : ∀ e ∈ D.potentialEnergies M, 3 * T ≤ 4 * (1 - T) * e := by
    rintro e ⟨u, du, hu, rfl⟩
    have h3 := hu.one_le_mul
    set E := D.gradEnergy M du with hE
    have hE0 : 0 < E := by
      refine lt_of_le_of_ne (D.gradEnergy_nonneg M du) fun h0 => ?_
      rw [← h0, zero_mul] at h3
      linarith
    have h4 := hu.primal hc hI (1 - 2 * E / (4 * E + 3)) (2 * E / (4 * E + 3))
    rw [← hT, ← hE] at h4
    have h5 : (2 * E / (4 * E + 3) - (1 - 2 * E / (4 * E + 3))) ^ 2 * E / 3 +
        (1 - (1 - 2 * E / (4 * E + 3))) ^ 2 / 2 + (2 * E / (4 * E + 3)) ^ 2 / 2 =
        E / (4 * E + 3) := by
      field_simp
      ring
    rw [h5, le_div_iff₀ (by positivity)] at h4
    linarith
  set J := sInf (D.potentialEnergies M) with hJ
  have hJ0 : 0 < J := (inv_pos.2 h1).trans_le h2
  have h3 : 3 * T ≤ 4 * (1 - T) * J := by
    rcases (sub_nonneg.2 hT1).eq_or_lt with h0 | h0
    · obtain ⟨e, he⟩ := h
      have := key e he
      rw [← h0] at this ⊢
      linarith
    · have h5 : 3 * T / (4 * (1 - T)) ≤ J := le_csInf h fun e he => by
        rw [div_le_iff₀ (by positivity)]
        linarith [key e he]
      rw [div_le_iff₀ (by positivity)] at h5
      linarith
  have h6 : 4 / (3 * J⁻¹ + 4) = 4 * J / (3 + 4 * J) := by
    field_simp
  rw [h6, le_div_iff₀ (by positivity)]
  linarith

end RadiativeBounds
