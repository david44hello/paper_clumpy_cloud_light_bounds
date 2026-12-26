-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.ZonalDual

/-!
# The homogenized diffusion resistance

The energy of a diffusion potential is at least `1/τ_tr`. The potential that depends on the height
alone has the energy `1/τ_{tr,H}`. Every potential gives an upper bound of the transmittance of a
conservative slab.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

variable (D : Slab) (M : Medium SlabPos)

/-- The energies of the admissible potentials. -/
def Slab.potentialEnergies : Set ℝ := {e | ∃ u du, D.Potential M u du ∧ e = D.gradEnergy M du}

theorem Slab.tauEff_eq : D.tauEff M = (sInf (D.potentialEnergies M))⁻¹ := rfl

theorem Slab.gradEnergy_nonneg (du : SlabPos → E3) : 0 ≤ D.gradEnergy M du :=
  integral_nonneg fun x => div_nonneg (sq_nonneg _) (M.χtr_nonneg x)

variable {D M} in
/-- The vertical component of the gradient of a potential has the mean `1`. -/
theorem Slab.Potential.integral_vertical {u : SlabPos → ℝ} {du : SlabPos → E3}
    (h : D.Potential M u du) : ∫ x, ⟪du x, (vertDir : E3)⟫ ∂D.posMeasure = 1 := by
  have h1 := h.mem_H1.green (fun _ => 1) contDiff_const (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    vertDir
  have h2 : (vertDir : E3) 2 = 1 := by simp [vertDir]
  simpa [h2] using h1

variable {D M} in
/-- The energy of a potential is at least the inverse transport depth. -/
theorem Slab.Potential.one_le_mul {u : SlabPos → ℝ} {du : SlabPos → E3}
    (h : D.Potential M u du) : 1 ≤ D.gradEnergy M du * D.tauTr M := by
  have hE := D.gradEnergy_nonneg M du
  have hτ := D.tauTr_nonneg M
  have key : ∀ l : ℝ, 0 < l → 2 ≤ l * D.gradEnergy M du + D.tauTr M / l := by
    intro l hl
    have i1 : Integrable (fun x => ⟪du x, (vertDir : E3)⟫) D.posMeasure :=
      (h.mem_H1.memLp_grad.integrable one_le_two).inner_const _
    have i2 : Integrable (fun x => l / 2 * (‖du x‖ ^ 2 / M.χtr x) + M.χtr x / (2 * l))
        D.posMeasure := (h.finite.const_mul _).add ((D.integrable_χtr M).div_const _)
    have h1 : ∫ x, ⟪du x, (vertDir : E3)⟫ ∂D.posMeasure ≤
        ∫ x, (l / 2 * (‖du x‖ ^ 2 / M.χtr x) + M.χtr x / (2 * l)) ∂D.posMeasure := by
      refine integral_mono_ae i1 i2 ?_
      filter_upwards [h.void] with x hx
      have h2 : ⟪du x, (vertDir : E3)⟫ ≤ ‖du x‖ := by
        have := real_inner_le_norm (du x) (vertDir : E3)
        rwa [norm_eq_of_mem_sphere, mul_one] at this
      refine h2.trans ?_
      rcases (M.χtr_nonneg x).eq_or_lt with h0 | h0
      · rw [hx h0.symm, ← h0]
        simp
      · have h3 : l / 2 * (‖du x‖ ^ 2 / M.χtr x) + M.χtr x / (2 * l) - ‖du x‖ =
            (l * ‖du x‖ - M.χtr x) ^ 2 / (2 * l * M.χtr x) := by
          field_simp
          ring
        have h4 : 0 ≤ (l * ‖du x‖ - M.χtr x) ^ 2 / (2 * l * M.χtr x) := by positivity
        linarith
    rw [h.integral_vertical, integral_add (h.finite.const_mul _)
      ((D.integrable_χtr M).div_const _), integral_const_mul, integral_div, ← D.tauTr_eq] at h1
    have h5 : ∫ x, ‖du x‖ ^ 2 / M.χtr x ∂D.posMeasure = D.gradEnergy M du := rfl
    rw [h5] at h1
    have h6 : D.tauTr M / (2 * l) = D.tauTr M / l / 2 := by
      field_simp
    rw [h6] at h1
    linarith
  rcases hτ.eq_or_lt with h0 | h0
  · have h1 := key (1 / (D.gradEnergy M du + 1)) (by positivity)
    rw [← h0, zero_div, add_zero, one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    linarith
  · have h1 := key _ h0
    rw [div_self h0.ne'] at h1
    linarith

theorem Slab.potentialEnergies_pos (hne : (D.potentialEnergies M).Nonempty) :
    0 < D.tauTr M ∧ (D.tauTr M)⁻¹ ≤ sInf (D.potentialEnergies M) := by
  have h1 : ∀ e ∈ D.potentialEnergies M, 0 ≤ e ∧ 1 ≤ e * D.tauTr M := by
    rintro e ⟨u, du, h, rfl⟩
    exact ⟨D.gradEnergy_nonneg M du, h.one_le_mul⟩
  obtain ⟨e, he⟩ := hne
  have h2 : 0 < D.tauTr M := by
    refine lt_of_le_of_ne (D.tauTr_nonneg M) fun h0 => ?_
    have := (h1 e he).2
    rw [← h0, mul_zero] at this
    linarith
  refine ⟨h2, le_csInf ⟨e, he⟩ fun b hb => ?_⟩
  rw [inv_eq_one_div, div_le_iff₀ h2]
  exact (h1 b hb).2

theorem Slab.potentialEnergies_bddBelow : BddBelow (D.potentialEnergies M) :=
  ⟨0, by rintro e ⟨u, du, -, rfl⟩; exact D.gradEnergy_nonneg M du⟩

theorem Slab.tauEff_nonneg : 0 ≤ D.tauEff M := by
  rw [Slab.tauEff_eq]
  refine inv_nonneg.2 (Real.sInf_nonneg ?_)
  rintro e ⟨u, du, -, rfl⟩
  exact D.gradEnergy_nonneg M du

theorem Slab.tauEff_le_tauTr : D.tauEff M ≤ D.tauTr M := by
  rw [Slab.tauEff_eq]
  rcases (D.potentialEnergies M).eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty, inv_zero]
    exact D.tauTr_nonneg M
  · obtain ⟨h1, h2⟩ := D.potentialEnergies_pos M h
    exact inv_le_of_inv_le₀ h1 h2

theorem Slab.tauEff_pos_iff_nonempty :
    0 < D.tauEff M ↔ (D.potentialEnergies M).Nonempty := by
  rw [Slab.tauEff_eq]
  constructor
  · intro h
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, Real.sInf_empty, inv_zero] at h
    exact lt_irrefl _ h
  · intro h
    obtain ⟨h1, h2⟩ := D.potentialEnergies_pos M h
    exact inv_pos.2 ((inv_pos.2 h1).trans_le h2)

/-! ### The potential of the height alone -/

/-- The mean of `χ_tr⁻¹` over a layer. -/
def Slab.layerInv (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, (ENNReal.ofReal (M.χtr (y, z)))⁻¹ ∂cellProb D.Lx D.Ly

theorem Slab.layerHarmonic_eq (z : ℝ) :
    layerHarmonic D.Lx D.Ly M.χtr z = (D.layerInv M z)⁻¹.toReal := rfl

theorem Slab.measurable_layerInv : Measurable (D.layerInv M) := by
  have h : Measurable fun x : SlabPos => (ENNReal.ofReal (M.χtr x))⁻¹ :=
    M.measurable_transport_χ.ennreal_ofReal.inv
  exact h.lintegral_prod_left'

theorem Slab.measurable_layerHarmonic : Measurable (layerHarmonic D.Lx D.Ly M.χtr) :=
  (D.measurable_layerInv M).inv.ennreal_toReal

theorem Slab.layerHarmonic_nonneg (z : ℝ) : 0 ≤ layerHarmonic D.Lx D.Ly M.χtr z :=
  ENNReal.toReal_nonneg

theorem Slab.layerHarmonic_bounded : ∃ C, ∀ z, |layerHarmonic D.Lx D.Ly M.χtr z| ≤ C := by
  obtain ⟨C, hC⟩ := M.χtr_bounded
  refine ⟨C, fun z => ?_⟩
  rw [abs_of_nonneg (D.layerHarmonic_nonneg M z), D.layerHarmonic_eq]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ((0, 0), 0))
  refine ENNReal.toReal_le_of_le_ofReal hC0 ?_
  rw [← inv_inv (ENNReal.ofReal C)]
  refine ENNReal.inv_le_inv.2 ?_
  calc (ENNReal.ofReal C)⁻¹ = ∫⁻ _, (ENNReal.ofReal C)⁻¹ ∂cellProb D.Lx D.Ly := by simp
    _ ≤ D.layerInv M z := lintegral_mono fun y =>
      ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC _)))

/-- In a layer with positive harmonic mean, `χ_tr` is positive almost everywhere. -/
theorem Slab.layer_pos {z : ℝ} (hz : layerHarmonic D.Lx D.Ly M.χtr z ≠ 0) :
    ∀ᵐ y ∂cellProb D.Lx D.Ly, 0 < M.χtr (y, z) := by
  have h1 : D.layerInv M z ≠ ∞ := fun h => hz (by rw [D.layerHarmonic_eq, h]; simp)
  have h2 : Measurable fun y => (ENNReal.ofReal (M.χtr (y, z)))⁻¹ :=
    (M.measurable_transport_χ.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.inv
  filter_upwards [ae_lt_top h2 h1] with y hy
  exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 (ENNReal.inv_ne_top.1 hy.ne))

/-- The energy of the layer. -/
theorem Slab.lintegral_layer (z : ℝ) :
    ∫⁻ y, ENNReal.ofReal (layerHarmonic D.Lx D.Ly M.χtr z ^ 2 / M.χtr (y, z))
      ∂cellProb D.Lx D.Ly = ENNReal.ofReal (layerHarmonic D.Lx D.Ly M.χtr z) := by
  set H := layerHarmonic D.Lx D.Ly M.χtr z with hH
  by_cases h0 : H = 0
  · simp [h0]
  have hpos : 0 < H := lt_of_le_of_ne (D.layerHarmonic_nonneg M z) (Ne.symm h0)
  have h1 : ∫⁻ y, ENNReal.ofReal (H ^ 2 / M.χtr (y, z)) ∂cellProb D.Lx D.Ly =
      ∫⁻ y, ENNReal.ofReal (H ^ 2) * (ENNReal.ofReal (M.χtr (y, z)))⁻¹ ∂cellProb D.Lx D.Ly := by
    refine lintegral_congr_ae ?_
    filter_upwards [D.layer_pos M h0] with y hy
    rw [ENNReal.ofReal_div_of_pos hy, div_eq_mul_inv]
  have h2 : ENNReal.ofReal H = (D.layerInv M z)⁻¹ := by
    rw [hH, D.layerHarmonic_eq, ENNReal.ofReal_toReal]
    intro h
    rw [hH, D.layerHarmonic_eq, h] at h0
    simp at h0
  have h3 : D.layerInv M z = (ENNReal.ofReal H)⁻¹ := by rw [h2, inv_inv]
  have h4 : ∫⁻ y, (ENNReal.ofReal (M.χtr (y, z)))⁻¹ ∂cellProb D.Lx D.Ly = (ENNReal.ofReal H)⁻¹ := h3
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h4, pow_two, ENNReal.ofReal_mul hpos.le,
    mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top,
    mul_one]

theorem Slab.tauH_nonneg : 0 ≤ D.tauH M :=
  intervalIntegral.integral_nonneg D.L_pos.le fun z _ => D.layerHarmonic_nonneg M z

theorem Slab.intervalIntegrable_layerHarmonic (a b : ℝ) :
    IntervalIntegrable (layerHarmonic D.Lx D.Ly M.χtr) volume a b :=
  intervalIntegrable_of_bounded (D.measurable_layerHarmonic M) (D.layerHarmonic_bounded M) a b

/-- The energy density of the height potential. -/
theorem Slab.integral_layerHarmonic_sq :
    Integrable (fun x : SlabPos => layerHarmonic D.Lx D.Ly M.χtr x.2 ^ 2 / M.χtr x) D.posMeasure ∧
      ∫ x : SlabPos, layerHarmonic D.Lx D.Ly M.χtr x.2 ^ 2 / M.χtr x ∂D.posMeasure = D.tauH M := by
  have hHm := D.measurable_layerHarmonic M
  have hm : Measurable fun x : SlabPos => layerHarmonic D.Lx D.Ly M.χtr x.2 ^ 2 / M.χtr x :=
    ((hHm.comp measurable_snd).pow_const 2).div M.measurable_transport_χ
  have h0 : ∀ x : SlabPos, 0 ≤ layerHarmonic D.Lx D.Ly M.χtr x.2 ^ 2 / M.χtr x := fun x =>
    div_nonneg (sq_nonneg _) (M.χtr_nonneg x)
  have hi : IntegrableOn (layerHarmonic D.Lx D.Ly M.χtr) (Ioo 0 D.L) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le D.L_pos.le).1
      (D.intervalIntegrable_layerHarmonic M 0 D.L)
  have h1 : ∫⁻ x : SlabPos, ENNReal.ofReal (layerHarmonic D.Lx D.Ly M.χtr x.2 ^ 2 / M.χtr x)
      ∂D.posMeasure = ENNReal.ofReal (D.tauH M) := by
    rw [Slab.posMeasure, lintegral_prod_symm' _ hm.ennreal_ofReal]
    simp only [D.lintegral_layer]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => D.layerHarmonic_nonneg M z),
      Slab.tauH, intervalIntegral.integral_of_le D.L_pos.le, integral_Ioc_eq_integral_Ioo]
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), h1]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal (D.tauH_nonneg M)]

/-- If the harmonic depth is positive, the potential of the height has the energy `1/τ_{tr,H}`. -/
theorem Slab.inv_tauH_mem (h : 0 < D.tauH M) : (D.tauH M)⁻¹ ∈ D.potentialEnergies M := by
  have hHm := D.measurable_layerHarmonic M
  obtain ⟨C, hC⟩ := D.layerHarmonic_bounded M
  set k := (D.tauH M)⁻¹ with hk
  obtain ⟨i1, e1⟩ := D.integral_layerHarmonic_sq M
  have h1 := D.H1_primitive (h := fun z => k * layerHarmonic D.Lx D.Ly M.χtr z)
    (hHm.const_mul k) ⟨|k| * C, fun z => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)⟩
  have h2 : ∫ s in (0 : ℝ)..D.L, k * layerHarmonic D.Lx D.Ly M.χtr s = 1 := by
    rw [intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ h.ne'
  rw [h2] at h1
  have e2 : ∀ x : SlabPos, ‖(k * layerHarmonic D.Lx D.Ly M.χtr x.2) • (vertDir : E3)‖ ^ 2 / M.χtr x =
      k ^ 2 * (layerHarmonic D.Lx D.Ly M.χtr x.2 ^ 2 / M.χtr x) := fun x => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨_, _, ⟨h1, ?_, ?_⟩, ?_⟩
  · -- the harmonic mean vanishes in layers with voids of positive measure
    have h3 : ∀ᵐ x : SlabPos ∂D.posMeasure,
        ¬(M.χtr x = 0 ∧ layerHarmonic D.Lx D.Ly M.χtr x.2 ≠ 0) := by
      have hms : MeasurableSet
          {x : SlabPos | M.χtr x = 0 ∧ layerHarmonic D.Lx D.Ly M.χtr x.2 ≠ 0} :=
        (M.measurable_transport_χ (measurableSet_singleton 0)).inter
          ((hHm.comp measurable_snd) (measurableSet_singleton 0).compl)
      rw [ae_iff]
      simp only [not_not]
      rw [Slab.posMeasure, Measure.prod_apply_symm hms, lintegral_eq_zero_of_ae_eq_zero]
      refine ae_of_all _ fun z => ?_
      by_cases hz : layerHarmonic D.Lx D.Ly M.χtr z = 0
      · simp [hz]
      · have h4 := D.layer_pos M hz
        rw [Pi.zero_apply]
        refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h4)
        have h5 : M.χtr (y, z) = 0 := hy.1
        simp [h5]
    filter_upwards [h3] with x hx h0
    have : layerHarmonic D.Lx D.Ly M.χtr x.2 = 0 := by
      by_contra h6
      exact hx ⟨h0, h6⟩
    rw [this, mul_zero, zero_smul]
  · simp only [e2]
    exact i1.const_mul _
  · simp only [Slab.gradEnergy, e2]
    rw [integral_const_mul, e1, hk]
    field_simp

theorem Slab.tauH_le_tauEff : D.tauH M ≤ D.tauEff M := by
  rcases (D.tauH_nonneg M).eq_or_lt with h | h
  · rw [← h]
    exact D.tauEff_nonneg M
  · have h1 := D.inv_tauH_mem M h
    obtain ⟨h2, h3⟩ := D.potentialEnergies_pos M ⟨_, h1⟩
    rw [Slab.tauEff_eq]
    refine le_inv_of_le_inv₀ ((inv_pos.2 h2).trans_le h3) ?_
    exact csInf_le (D.potentialEnergies_bddBelow M) h1

end RadiativeBounds
