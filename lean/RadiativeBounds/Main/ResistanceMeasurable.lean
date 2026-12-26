-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Sphere.Scatter
public import RadiativeBounds.Analysis.MonotoneQuadratic
public import RadiativeBounds.Transport.SlabPoincare

/-!
# The homogenized resistance as a countable supremum, and measurability in the frequency

With the regularized energies `E_n[u] = ∫₀ᴸ ⟨|∇u|²/(χ_tr + 1/(n+1))⟩ dz` one has
`1/τ_tr^eff = sup_n inf_u E_n[u]`, where `u` runs over all `H¹` functions with traces `0` and `1`.
The infimum is a countable one, because `L²` is separable. Hence all optical depths of a
frequency-dependent medium are measurable functions of the frequency.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-! ### The regularized weights -/

namespace Medium

variable {X : Type*} [MeasurableSpace X] (M : Medium X)

theorem measurable_χtr : Measurable M.χtr :=
  M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul (M.measurable_g 1)))

/-- The transport extinction is bounded. -/
theorem exists_χtr_le : ∃ C, 0 ≤ C ∧ ∀ x, M.χtr x ≤ C := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  refine ⟨2 * max C 0, by positivity, fun x => ?_⟩
  obtain ⟨h0, h1⟩ := M.ω₀_mem x
  have h2 := (M.g_mem 1 x).1
  have h3 := M.χ_nonneg x
  have h4 : 1 - M.ω₀ x * M.g 1 x ≤ 2 := by nlinarith
  calc M.χtr x ≤ M.χ x * 2 := mul_le_mul_of_nonneg_left h4 h3
    _ ≤ max C 0 * 2 := mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) zero_le_two
    _ = _ := mul_comm _ _

theorem χtr_add_pos (n : ℕ) (x : X) : 0 < M.χtr x + 1 / ((n : ℝ) + 1) :=
  add_pos_of_nonneg_of_pos (M.χtr_nonneg x) Nat.one_div_pos_of_nat

/-- The square root of the regularized resistivity `1/(χ_tr + 1/(n+1))`. -/
def resWeight (n : ℕ) (x : X) : ℝ := √(1 / (M.χtr x + 1 / ((n : ℝ) + 1)))

theorem resWeight_nonneg (n : ℕ) (x : X) : 0 ≤ M.resWeight n x := Real.sqrt_nonneg _

theorem resWeight_sq (n : ℕ) (x : X) :
    M.resWeight n x ^ 2 = 1 / (M.χtr x + 1 / ((n : ℝ) + 1)) :=
  Real.sq_sqrt (one_div_pos.2 (M.χtr_add_pos n x)).le

theorem measurable_resWeight (n : ℕ) : Measurable (M.resWeight n) :=
  (measurable_const.div (M.measurable_χtr.add measurable_const)).sqrt

theorem resWeight_mono {n m : ℕ} (h : n ≤ m) (x : X) : M.resWeight n x ≤ M.resWeight m x :=
  Real.sqrt_le_sqrt (one_div_le_one_div_of_le (M.χtr_add_pos m x)
    (add_le_add le_rfl (Nat.one_div_le_one_div h)))

theorem resWeight_le (n : ℕ) (x : X) : M.resWeight n x ≤ √((n : ℝ) + 1) := by
  refine Real.sqrt_le_sqrt ?_
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have h := one_div_le_one_div_of_le hn (le_add_of_nonneg_left (M.χtr_nonneg x))
  rwa [one_div_one_div] at h

/-- The weights are bounded below, uniformly in `n`. -/
theorem exists_le_resWeight : ∃ c, 0 < c ∧ ∀ n x, c ≤ M.resWeight n x := by
  obtain ⟨C, hC0, hC⟩ := M.exists_χtr_le
  refine ⟨√(1 / (C + 1)), Real.sqrt_pos.2 (by positivity), fun n x => Real.sqrt_le_sqrt ?_⟩
  refine one_div_le_one_div_of_le (M.χtr_add_pos n x) (add_le_add (hC x) ?_)
  have h := Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)
  simpa using h

theorem memLp_resWeight (n : ℕ) (m : Measure X) : MemLp (M.resWeight n) ∞ m :=
  memLp_top_of_bound (M.measurable_resWeight n).aestronglyMeasurable (√((n : ℝ) + 1))
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.resWeight_nonneg n x)]
      exact M.resWeight_le n x)

end Medium

/-! ### The variational formula -/

namespace Slab

variable (D : Slab) (M : Medium SlabPos)

/-- Multiplication by the regularized weight on `L²`. -/
def resOp (n : ℕ) : Lp E3 2 D.posMeasure →L[ℝ] Lp E3 2 D.posMeasure :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3).holderL D.posMeasure ∞ 2 2
    ((M.memLp_resWeight n D.posMeasure).toLp _)

theorem coeFn_resOp (n : ℕ) (d : Lp E3 2 D.posMeasure) :
    D.resOp M n d =ᵐ[D.posMeasure] fun x => M.resWeight n x • d x := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E3 →L[ℝ] E3).coeFn_holder (r := 2)
    ((M.memLp_resWeight n D.posMeasure).toLp _) d
  filter_upwards [h1, (M.memLp_resWeight n D.posMeasure).coeFn_toLp] with x h2 h3
  refine Eq.trans h2 ?_
  rw [h3]
  rfl

theorem norm_resOp_ae (n : ℕ) (d : Lp E3 2 D.posMeasure) :
    ∀ᵐ x ∂D.posMeasure, ‖D.resOp M n d x‖ = M.resWeight n x * ‖d x‖ := by
  filter_upwards [D.coeFn_resOp M n d] with x hx
  rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (M.resWeight_nonneg n x)]

/-- The square of the norm is the regularized energy. -/
theorem sq_norm_resOp (n : ℕ) (d : Lp E3 2 D.posMeasure) :
    ‖D.resOp M n d‖ ^ 2 = ∫ x, ‖d x‖ ^ 2 / (M.χtr x + 1 / ((n : ℝ) + 1)) ∂D.posMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [D.norm_resOp_ae M n d] with x hx
  simp only [real_inner_self_eq_norm_sq]
  rw [hx, mul_pow, M.resWeight_sq]
  ring

theorem norm_resOp_mono {n m : ℕ} (h : n ≤ m) (d : Lp E3 2 D.posMeasure) :
    ‖D.resOp M n d‖ ≤ ‖D.resOp M m d‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [D.norm_resOp_ae M n d, D.norm_resOp_ae M m d] with x h1 h2
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (M.resWeight_mono h x) (norm_nonneg _)

theorem exists_le_norm_resOp :
    ∃ c, 0 < c ∧ ∀ n (d : Lp E3 2 D.posMeasure), c * ‖d‖ ≤ ‖D.resOp M n d‖ := by
  obtain ⟨c, hc, h⟩ := M.exists_le_resWeight
  refine ⟨c, hc, fun n d => ?_⟩
  have h1 : ‖d‖ ≤ c⁻¹ * ‖D.resOp M n d‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [D.norm_resOp_ae M n d] with x hx
    rw [hx, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [← div_eq_inv_mul, one_le_div hc]
    exact h n x
  rwa [← div_eq_inv_mul, le_div_iff₀' hc] at h1

variable {D M}

theorem zero_le_gradEnergy (du : SlabPos → E3) : 0 ≤ D.gradEnergy M du :=
  integral_nonneg fun x => div_nonneg (sq_nonneg _) (M.χtr_nonneg x)

/-- The regularized energies of an admissible potential are at most its energy. -/
theorem Potential.exists_gradient {u : SlabPos → ℝ} {du : SlabPos → E3}
    (h : D.Potential M u du) :
    ∃ d ∈ D.potentialGradients, ∀ n, ‖D.resOp M n d‖ ^ 2 ≤ D.gradEnergy M du := by
  have hd := h.mem_H1.memLp_grad.coeFn_toLp
  refine ⟨h.mem_H1.memLp_grad.toLp du, ⟨u, h.mem_H1.congr (ae_eq_refl _) hd.symm⟩, fun n => ?_⟩
  rw [D.sq_norm_resOp M n]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    div_nonneg (sq_nonneg _) (M.χtr_add_pos n x).le) h.finite ?_
  filter_upwards [hd, h.void] with x h1 h2
  rw [h1]
  rcases (M.χtr_nonneg x).eq_or_lt with h3 | h3
  · simp [h2 h3.symm]
  · exact div_le_div_of_nonneg_left (sq_nonneg _) h3
      (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)

/-- A gradient with bounded regularized energies belongs to an admissible potential. -/
theorem exists_potential_of_resOp_le {d : Lp E3 2 D.posMeasure} (hd : d ∈ D.potentialGradients)
    {B : ℝ} (hB : ∀ n, ‖D.resOp M n d‖ ^ 2 ≤ B) :
    ∃ u, D.Potential M u d ∧ D.gradEnergy M d ≤ B := by
  obtain ⟨u, hu⟩ := hd
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hB 0)
  have hdm : AEStronglyMeasurable (fun x => ‖d x‖ ^ 2) D.posMeasure :=
    (Lp.aestronglyMeasurable d).norm.pow 2
  have hwm : ∀ n : ℕ, AEStronglyMeasurable
      (fun x => ‖d x‖ ^ 2 / (M.χtr x + 1 / ((n : ℝ) + 1))) D.posMeasure := fun n =>
    (hdm.aemeasurable.div
      (M.measurable_χtr.add measurable_const).aemeasurable).aestronglyMeasurable
  set F : ℕ → SlabPos → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (‖d x‖ ^ 2 / (M.χtr x + 1 / ((n : ℝ) + 1))) with hF
  have hint : ∀ n, ∫⁻ x, F n x ∂D.posMeasure ≤ ENNReal.ofReal B := by
    intro n
    have h1 : Integrable (fun x => ‖d x‖ ^ 2 / (M.χtr x + 1 / ((n : ℝ) + 1))) D.posMeasure := by
      refine (Lp.memLp (D.resOp M n d)).integrable_norm_pow two_ne_zero |>.congr ?_
      filter_upwards [D.norm_resOp_ae M n d] with x hx
      rw [hx]
      simp only [mul_pow, M.resWeight_sq]
      ring
    rw [hF, ← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun x =>
      div_nonneg (sq_nonneg _) (M.χtr_add_pos n x).le), ← D.sq_norm_resOp M n]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hmono : ∀ x, Monotone fun n => F n x := fun x n m hnm =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) (M.χtr_add_pos m x)
      (add_le_add le_rfl (Nat.one_div_le_one_div hnm)))
  have hsup : ∫⁻ x, ⨆ n, F n x ∂D.posMeasure ≤ ENNReal.ofReal B := by
    rw [lintegral_iSup' (fun n => (hwm n).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall hmono)]
    exact iSup_le hint
  have hfin : ∀ᵐ x ∂D.posMeasure, ⨆ n, F n x < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup fun n => (hwm n).aemeasurable.ennreal_ofReal)
      (hsup.trans_lt ENNReal.ofReal_lt_top).ne
  have hle : ∀ x, ENNReal.ofReal (‖d x‖ ^ 2 / M.χtr x) ≤ ⨆ n, F n x := by
    intro x
    rcases (M.χtr_nonneg x).eq_or_lt with h3 | h3
    · simp [← h3]
    · have h1 : Tendsto (fun n : ℕ => ‖d x‖ ^ 2 / (M.χtr x + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (‖d x‖ ^ 2 / (M.χtr x + 0))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat) (by simpa using h3.ne')
      rw [add_zero] at h1
      exact le_of_tendsto' (ENNReal.tendsto_ofReal h1) fun n => le_iSup (fun n => F n x) n
  have hm : AEStronglyMeasurable (fun x => ‖d x‖ ^ 2 / M.χtr x) D.posMeasure :=
    (hdm.aemeasurable.div M.measurable_χtr.aemeasurable).aestronglyMeasurable
  have h0 : ∀ x, 0 ≤ ‖d x‖ ^ 2 / M.χtr x := fun x => div_nonneg (sq_nonneg _) (M.χtr_nonneg x)
  have hE : ∫⁻ x, ENNReal.ofReal (‖d x‖ ^ 2 / M.χtr x) ∂D.posMeasure ≤ ENNReal.ofReal B :=
    (lintegral_mono hle).trans hsup
  refine ⟨u, ⟨hu, ?_, ?_⟩, ?_⟩
  · filter_upwards [hfin] with x hx h3
    by_contra hdx
    have h4 : 0 < ‖d x‖ ^ 2 := by
      have := norm_pos_iff.2 hdx
      positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((⨆ n, F n x).toReal / ‖d x‖ ^ 2)
    rw [div_lt_iff₀ h4] at hn
    have h5 : F n x ≤ ⨆ n, F n x := le_iSup (fun n => F n x) n
    have h6 := (ENNReal.ofReal_le_iff_le_toReal hx.ne).1 h5
    rw [h3, zero_add, div_div_eq_mul_div, div_one] at h6
    nlinarith
  · refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    exact hE.trans_lt ENNReal.ofReal_lt_top
  · rw [gradEnergy, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hE

variable (D M)

/-- **The homogenized resistance as a countable supremum.** -/
theorem tauEff_eq_iSup_iInf :
    D.tauEff M = (⨆ n, ⨅ d : D.potentialGradients, ‖D.resOp M n d‖ ^ 2)⁻¹ := by
  set l : ℕ → ℝ := fun n => ⨅ d : D.potentialGradients, ‖D.resOp M n d‖ ^ 2 with hl
  -- a bound of the infima gives an admissible potential
  have hexists : D.potentialGradients.Nonempty → BddAbove (range l) →
      ∃ u du, D.Potential M u du ∧ D.gradEnergy M du ≤ ⨆ n, l n := by
    intro hne hbdd
    obtain ⟨c, hc, hcoer⟩ := D.exists_le_norm_resOp M
    obtain ⟨d, hd, hdB⟩ := exists_forall_sq_norm_le_iSup_iInf isClosed_potentialGradients hne
      (fun x hx y hy => midpoint_mem_potentialGradients hx hy)
      (fun n m hnm x => D.norm_resOp_mono M hnm x) hc hcoer hbdd
    obtain ⟨u, hu, hE⟩ := exists_potential_of_resOp_le hd hdB
    exact ⟨u, d, hu, hE⟩
  set E : Set ℝ := {e | ∃ u du, D.Potential M u du ∧ e = D.gradEnergy M du} with hE
  have hE0 : BddBelow E := ⟨0, by rintro _ ⟨u, du, -, rfl⟩; exact zero_le_gradEnergy du⟩
  rw [tauEff]
  congr 1
  change sInf E = _
  rcases E.eq_empty_or_nonempty with hemp | hne
  · have hno : ¬∃ u du, D.Potential M u du ∧ D.gradEnergy M du ≤ ⨆ n, l n := by
      rintro ⟨u, du, h, -⟩
      exact (hemp ▸ (⟨u, du, h, rfl⟩ : D.gradEnergy M du ∈ E) : D.gradEnergy M du ∈ (∅ : Set ℝ))
    rw [hemp, Real.sInf_empty]
    rcases D.potentialGradients.eq_empty_or_nonempty with h1 | h1
    · have : IsEmpty D.potentialGradients := isEmpty_coe_sort.2 h1
      simp [hl]
    · exact (Real.iSup_of_not_bddAbove fun h2 => hno (hexists h1 h2)).symm
  · have hle : ∀ n, ∀ e ∈ E, l n ≤ e := by
      rintro n _ ⟨u, du, h, rfl⟩
      obtain ⟨d, hd, h1⟩ := h.exists_gradient
      exact (ciInf_le (bddBelow_sq_norm _ (D.resOp M n)) (⟨d, hd⟩ : D.potentialGradients)).trans
        (h1 n)
    have hG : D.potentialGradients.Nonempty := by
      obtain ⟨_, u, du, h, -⟩ := hne
      obtain ⟨d, hd, -⟩ := h.exists_gradient
      exact ⟨d, hd⟩
    have hbdd : BddAbove (range l) := by
      obtain ⟨e, he⟩ := hne
      exact ⟨e, by rintro _ ⟨n, rfl⟩; exact hle n e he⟩
    refine le_antisymm ?_ (ciSup_le fun n => le_csInf hne (hle n))
    obtain ⟨u, du, h, h1⟩ := hexists hG hbdd
    exact (csInf_le hE0 ⟨u, du, h, rfl⟩).trans h1

end Slab

/-! ### Measurability in a parameter -/

section Parameter

variable {Z : Type*} [MeasurableSpace Z]

/-- Legendre moments depend measurably on parameters. -/
theorem measurable_legendre_moment {f : Z × ℝ → ℝ} (hf : Measurable f) (l : ℕ) :
    Measurable fun z => (1 / 2) * ∫ t in (-1 : ℝ)..1, f (z, t) * (legendreP l).eval t := by
  have h1 : StronglyMeasurable (fun q : Z × ℝ => f q * (legendreP l).eval q.2) :=
    (hf.mul ((legendreP l).continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have h2 : StronglyMeasurable fun z => ∫ t in Ioc (-1 : ℝ) 1, f (z, t) * (legendreP l).eval t :=
    h1.integral_prod_right' (ν := volume.restrict (Ioc (-1 : ℝ) 1))
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact h2.measurable.const_mul _

/-- Optical depths depend measurably on parameters. -/
theorem Slab.measurable_depth (D : Slab) {f : Z × SlabPos → ℝ} (hf : Measurable f) :
    Measurable fun z => D.depth fun x => f (z, x) := by
  have h1 : StronglyMeasurable (fun q : (Z × ℝ) × (ℝ × ℝ) => f (q.1.1, (q.2, q.1.2))) :=
    (hf.comp (by fun_prop)).stronglyMeasurable
  have h2 : StronglyMeasurable fun q : Z × ℝ => ∫ y, f (q.1, (y, q.2)) ∂cellProb D.Lx D.Ly :=
    h1.integral_prod_right' (ν := cellProb D.Lx D.Ly)
  have h3 : StronglyMeasurable fun z => ∫ s in Ioc 0 D.L, ∫ y, f (z, (y, s)) ∂cellProb D.Lx D.Ly :=
    h2.integral_prod_right' (ν := volume.restrict (Ioc 0 D.L))
  simp only [Slab.depth, intervalIntegral.integral_of_le D.L_pos.le]
  exact h3.measurable

/-- Harmonic layer means, integrated over the height, depend measurably on parameters. -/
theorem Slab.measurable_integral_layerHarmonic (D : Slab) {f : Z × SlabPos → ℝ}
    (hf : Measurable f) :
    Measurable fun z => ∫ s in (0 : ℝ)..D.L, layerHarmonic D.Lx D.Ly (fun x => f (z, x)) s := by
  have h1 : Measurable (fun q : (Z × ℝ) × (ℝ × ℝ) =>
      (ENNReal.ofReal (f (q.1.1, (q.2, q.1.2))))⁻¹) :=
    (hf.comp (by fun_prop)).ennreal_ofReal.inv
  have h2 : Measurable fun q : Z × ℝ =>
      ∫⁻ y, (ENNReal.ofReal (f (q.1, (y, q.2))))⁻¹ ∂cellProb D.Lx D.Ly :=
    h1.lintegral_prod_right' (ν := cellProb D.Lx D.Ly)
  have h3 : StronglyMeasurable fun z =>
      ∫ s in Ioc 0 D.L, layerHarmonic D.Lx D.Ly (fun x => f (z, x)) s :=
    h2.inv.ennreal_toReal.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 D.L))
  simp only [intervalIntegral.integral_of_le D.L_pos.le]
  exact h3.measurable

end Parameter

namespace SpectralSlab

variable {D : Slab} (S : SpectralSlab D)

theorem measurable_g (l : ℕ) : Measurable fun q : ℝ × SlabPos => (S.M q.1).g l q.2 :=
  measurable_legendre_moment (Z := ℝ × SlabPos) (f := fun q => (S.M q.1.1).p q.1.2 q.2)
    S.measurable_p l

theorem measurable_gMinOdd3 : Measurable fun q : ℝ × SlabPos => (S.M q.1).gMinOdd3 q.2 :=
  measurable_const.min (Measurable.iInf fun k => S.measurable_g (2 * k + 3))

theorem measurable_χtr : Measurable fun q : ℝ × SlabPos => (S.M q.1).χtr q.2 :=
  S.measurable_χ.mul (measurable_const.sub (S.measurable_ω₀.mul (S.measurable_g 1)))

theorem measurable_tau : Measurable fun ν => D.tau (S.M ν) := D.measurable_depth S.measurable_χ

theorem measurable_tauTr : Measurable fun ν => D.tauTr (S.M ν) := D.measurable_depth S.measurable_χtr

theorem measurable_tauStar : Measurable fun ν => D.tauStar (S.M ν) := by
  have h : Measurable fun q : ℝ × SlabPos =>
      (S.M q.1).χ q.2 * (1 - (S.M q.1).ω₀ q.2 * (S.M q.1).gMinOdd3 q.2) :=
    S.measurable_χ.mul (measurable_const.sub (S.measurable_ω₀.mul S.measurable_gMinOdd3))
  exact D.measurable_depth h

theorem measurable_tauH : Measurable fun ν => D.tauH (S.M ν) := by
  have h := D.measurable_integral_layerHarmonic S.measurable_χtr
  exact h

/-- The regularized energy of a fixed gradient is measurable in the frequency. -/
theorem measurable_sq_norm_resOp (n : ℕ) (d : Lp E3 2 D.posMeasure) :
    Measurable fun ν => ‖D.resOp (S.M ν) n d‖ ^ 2 := by
  have hd : Measurable fun x => ‖d x‖ ^ 2 := (Lp.stronglyMeasurable d).measurable.norm.pow_const 2
  have h1 : StronglyMeasurable fun q : ℝ × SlabPos =>
      ‖d q.2‖ ^ 2 / ((S.M q.1).χtr q.2 + 1 / ((n : ℝ) + 1)) :=
    ((hd.comp measurable_snd).div (S.measurable_χtr.add measurable_const)).stronglyMeasurable
  have h2 := h1.integral_prod_right' (ν := D.posMeasure)
  simp only [D.sq_norm_resOp]
  exact h2.measurable

/-- The homogenized resistance is measurable in the frequency. -/
theorem measurable_tauEff : Measurable fun ν => D.tauEff (S.M ν) := by
  -- `L²` of the slab is separable
  have hgen : MeasurableSpace.CountablyGenerated SlabPos := inferInstance
  have htwo : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hsep : SecondCountableTopology (Lp E3 2 D.posMeasure) := Lp.SecondCountableTopology
  simp only [D.tauEff_eq_iSup_iInf]
  exact (Measurable.iSup fun n => measurable_iInf_sq_norm _ _
    fun d _ => S.measurable_sq_norm_resOp n d).inv

end SpectralSlab

end RadiativeBounds
