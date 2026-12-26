-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Transport.PrimalDual
public import RadiativeBounds.Transport.SlabSystem

/-!
# Trial functions that depend on the height and on the cosine

Trial functions `h(z) p(μ)` in the slab and in the half-space: their membership in the transport
space, their collision energy under bounds on the layer means, and the dual energy of
`s(z) (α P_j(μ) + β P_l(μ))` under bounds on the layer-harmonic means.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds.LayerTrial

/-! ### The vertical axis -/

/-- The vertical direction. -/
def vertical : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩

theorem inner_vertical (Ω : S2) : ⟪(vertical : E3), (Ω : E3)⟫ = mu Ω := by
  simp [vertical, mu, EuclideanSpace.inner_single_left]

theorem inner_vertical' (Ω : S2) : ⟪(Ω : E3), (vertical : E3)⟫ = mu Ω := by
  rw [real_inner_comm, inner_vertical]

theorem continuous_cosine : Continuous mu :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtypeVal

theorem cosine_mem (Ω : S2) : mu Ω ∈ Icc (-1 : ℝ) 1 := by
  rw [← inner_vertical]
  exact inner_sphere_mem_Icc _ _

theorem abs_cosine_le (Ω : S2) : |mu Ω| ≤ 1 := abs_le.2 (cosine_mem Ω)

theorem integral_cosine {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ Ω, f (mu Ω) ∂sphereProb = (1 / 2) * ∫ t in (-1 : ℝ)..1, f t := by
  simp only [← inner_vertical]
  exact integral_continuous_inner_sphereProb vertical hf

theorem half_integral_of_even {f : ℝ → ℝ} (hf : Continuous f) (heven : ∀ t, f (-t) = f t) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
    (hf.intervalIntegrable 0 1)]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
  simp only [heven, neg_zero] at h
  rw [← h]
  ring

theorem integral_cosine_of_even {f : ℝ → ℝ} (hf : Continuous f) (heven : ∀ t, f (-t) = f t) :
    ∫ Ω, f (mu Ω) ∂sphereProb = ∫ t in (0 : ℝ)..1, f t := by
  rw [integral_cosine hf, half_integral_of_even hf heven]

theorem exists_bound_dir {k : S2 → ℝ} (hk : Continuous k) : ∃ K, ∀ Ω, |k Ω| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  exact ⟨K, fun Ω => hK Ω (mem_univ _)⟩

theorem continuous_legendre_cosine (l : ℕ) :
    Continuous fun Ω : S2 => (legendreP l).eval (mu Ω) :=
  (legendreP l).continuous.comp continuous_cosine

theorem abs_legendre_cosine_le (l : ℕ) (Ω : S2) : |(legendreP l).eval (mu Ω)| ≤ 1 :=
  abs_legendreP_le_one l (cosine_mem Ω)

theorem integral_legendre_cosine_mul (j l : ℕ) :
    ∫ Ω, (legendreP j).eval (mu Ω) * (legendreP l).eval (mu Ω) ∂sphereProb =
      if j = l then 1 / (2 * (l : ℝ) + 1) else 0 := by
  have h := integral_zonalP_mul vertical j l
  simpa only [zonalP, inner_vertical] using h

/-! ### Integrals over a strip -/

/-- The position measure over the heights in `S`. -/
abbrev strip (Lx Ly : ℝ) (S : Set ℝ) : Measure SlabPos :=
  (cellProb Lx Ly).prod (volume.restrict S)

section Strip

variable {Lx Ly : ℝ} [IsProbabilityMeasure (cellProb Lx Ly)] {S : Set ℝ}

theorem integral_height (w : ℝ → ℝ) : ∫ x, w x.2 ∂strip Lx Ly S = ∫ z in S, w z := by
  rw [integral_fun_snd]
  simp

theorem integrable_height {w : ℝ → ℝ} (hw : IntegrableOn w S) :
    Integrable (fun x : SlabPos => w x.2) (strip Lx Ly S) :=
  Integrable.comp_snd hw _

theorem memLp_height {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict S)) :
    MemLp (fun x : SlabPos => w x.2) 2 (strip Lx Ly S) :=
  hw.comp_measurePreserving measurePreserving_snd

theorem memLp_height_dir {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict S)) {k : S2 → ℝ}
    (hk : Continuous k) :
    MemLp (fun q : SlabPos × S2 => w q.1.2 * k q.2) 2 ((strip Lx Ly S).prod sphereProb) := by
  obtain ⟨K, hK⟩ := exists_bound_dir hk
  have h1 : MemLp (fun q : SlabPos × S2 => w q.1.2) 2 ((strip Lx Ly S).prod sphereProb) :=
    (memLp_height hw).comp_measurePreserving measurePreserving_fst
  exact memLp_two_mul_bdd h1 (hk.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun q => hK q.2)

/-- The integral of a coefficient with bounded layer means. -/
theorem integral_mean_le {χ : SlabPos → ℝ} (hm : Measurable χ) {C : ℝ} (hC : ∀ x, |χ x| ≤ C)
    {A : ℝ} (hA : ∀ᵐ z ∂volume.restrict S, ∫ y, χ (y, z) ∂cellProb Lx Ly ≤ A) {w : ℝ → ℝ}
    (hw : IntegrableOn w S) (hw0 : ∀ z, 0 ≤ w z) :
    Integrable (fun x => χ x * w x.2) (strip Lx Ly S) ∧
      ∫ x, χ x * w x.2 ∂strip Lx Ly S ≤ A * ∫ z in S, w z := by
  have hi : Integrable (fun x => χ x * w x.2) (strip Lx Ly S) :=
    (integrable_height hw).bdd_mul (c := C) hm.aestronglyMeasurable (Eventually.of_forall hC)
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_right (Integrable.const_mul hw A) ?_
  filter_upwards [hA] with z hz
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hz (hw0 z)

omit [IsProbabilityMeasure (cellProb Lx Ly)] in
theorem lintegral_inv_le {χ : SlabPos → ℝ} {H z : ℝ} (h : H ≤ layerHarmonic Lx Ly χ z) :
    ∫⁻ y, (ENNReal.ofReal (χ (y, z)))⁻¹ ∂cellProb Lx Ly ≤ (ENNReal.ofReal H)⁻¹ :=
  ENNReal.le_inv_iff_le_inv.1 (ENNReal.ofReal_le_of_le_toReal h)

omit [IsProbabilityMeasure (cellProb Lx Ly)] in
/-- A coefficient with positive layer-harmonic means is positive almost everywhere. -/
theorem ae_pos_of_harmonic [SFinite (cellProb Lx Ly)] {χ : SlabPos → ℝ} (hm : Measurable χ) {H : ℝ} (hH : 0 < H)
    (h : ∀ᵐ z ∂volume.restrict S, H ≤ layerHarmonic Lx Ly χ z) :
    ∀ᵐ x ∂strip Lx Ly S, 0 < χ x := by
  have hs : MeasurableSet {x | ¬ 0 < χ x} := (measurableSet_lt measurable_const hm).compl
  rw [ae_iff, Measure.prod_apply_symm hs, lintegral_eq_zero_iff (measurable_measure_prodMk_right hs)]
  filter_upwards [h] with z hz
  have h1 : ∫⁻ y, (ENNReal.ofReal (χ (y, z)))⁻¹ ∂cellProb Lx Ly ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [hH]) (lintegral_inv_le hz)
  have h2 : ∀ᵐ y ∂cellProb Lx Ly, (ENNReal.ofReal (χ (y, z)))⁻¹ < ∞ :=
    ae_lt_top ((hm.comp measurable_prodMk_right).ennreal_ofReal.inv) h1
  change cellProb Lx Ly {y | ¬ 0 < χ (y, z)} = 0
  rw [← ae_iff]
  filter_upwards [h2] with y hy
  by_contra hn
  rw [ENNReal.ofReal_of_nonpos (not_lt.1 hn), ENNReal.inv_zero] at hy
  exact lt_irrefl _ hy

/-- The integral of the inverse of a coefficient with bounded layer-harmonic means. -/
theorem integral_div_harmonic_le {χ : SlabPos → ℝ} (hm : Measurable χ) {H : ℝ} (hH : 0 < H)
    (h : ∀ᵐ z ∂volume.restrict S, H ≤ layerHarmonic Lx Ly χ z) {w : ℝ → ℝ}
    (hw : IntegrableOn w S) (hw0 : ∀ z, 0 ≤ w z) :
    Integrable (fun x => w x.2 / χ x) (strip Lx Ly S) ∧
      ∫ x, w x.2 / χ x ∂strip Lx Ly S ≤ (∫ z in S, w z) / H := by
  have hwm : AEStronglyMeasurable (fun x : SlabPos => w x.2) (strip Lx Ly S) :=
    (integrable_height hw).aestronglyMeasurable
  have hwi : ∫⁻ z in S, ENNReal.ofReal (w z) = ENNReal.ofReal (∫ z in S, w z) :=
    (ofReal_integral_eq_lintegral_ofReal hw (Eventually.of_forall hw0)).symm
  have hbd : ∫⁻ x, ENNReal.ofReal (w x.2 / χ x) ∂strip Lx Ly S ≤
      ENNReal.ofReal ((∫ z in S, w z) / H) := by
    calc ∫⁻ x, ENNReal.ofReal (w x.2 / χ x) ∂strip Lx Ly S
        ≤ ∫⁻ x, ENNReal.ofReal (w x.2) * (ENNReal.ofReal (χ x))⁻¹ ∂strip Lx Ly S := by
          refine lintegral_mono fun x => ?_
          rcases le_or_gt (χ x) 0 with h0 | h0
          · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (hw0 _) h0)]
            exact zero_le
          · rw [ENNReal.ofReal_div_of_pos h0, div_eq_mul_inv]
      _ = ∫⁻ z in S, ∫⁻ y, ENNReal.ofReal (w z) * (ENNReal.ofReal (χ (y, z)))⁻¹
            ∂cellProb Lx Ly :=
          lintegral_prod_symm _ (hwm.aemeasurable.ennreal_ofReal.mul
            hm.ennreal_ofReal.inv.aemeasurable)
      _ ≤ ∫⁻ z in S, ENNReal.ofReal (w z) * (ENNReal.ofReal H)⁻¹ := by
          refine lintegral_mono_ae ?_
          filter_upwards [h] with z hz
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (lintegral_inv_le hz) _
      _ = ENNReal.ofReal ((∫ z in S, w z) / H) := by
          rw [lintegral_mul_const' _ _ (by simp [hH]), hwi, ENNReal.ofReal_div_of_pos hH,
            div_eq_mul_inv]
  have hnn : 0 ≤ᵐ[strip Lx Ly S] fun x => w x.2 / χ x := by
    filter_upwards [ae_pos_of_harmonic hm hH h] with x hx
    exact div_nonneg (hw0 _) hx.le
  have hmeas : AEStronglyMeasurable (fun x : SlabPos => w x.2 / χ x) (strip Lx Ly S) :=
    (hwm.aemeasurable.div hm.aemeasurable).aestronglyMeasurable
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas hnn).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun z => hw0 z) hH.le) hbd

end Strip

/-! ### The coefficients of the collision operator -/

/-- The eigenvalue `χ (1 - ω₀ g_l)` of the collision operator on Legendre order `l`. -/
def orderCoeff (M : Medium SlabPos) (l : ℕ) (x : SlabPos) : ℝ :=
  M.χ x * (1 - M.ω₀ x * M.g l x)

theorem orderCoeff_zero (M : Medium SlabPos) : orderCoeff M 0 = M.χa := by
  funext x
  simp only [orderCoeff, M.g_zero, Medium.χa]
  ring

theorem orderCoeff_one (M : Medium SlabPos) : orderCoeff M 1 = M.χtr := rfl

theorem orderCoeff_mem (M : Medium SlabPos) (l : ℕ) (x : SlabPos) :
    0 ≤ orderCoeff M l x ∧ orderCoeff M l x ≤ 2 * M.χ x := by
  have h1 := M.ω₀_mem x
  have h2 := M.g_mem l x
  have h3 : |M.ω₀ x * M.g l x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [h1.1], h1.2⟩)).trans
      (abs_le.2 h2)
  have h4 := abs_le.1 h3
  have h5 := M.χ_nonneg x
  unfold orderCoeff
  constructor
  · exact mul_nonneg h5 (by linarith [h4.2])
  · nlinarith [mul_le_mul_of_nonneg_left (by linarith [h4.1] : 1 - M.ω₀ x * M.g l x ≤ 2) h5]

theorem measurable_orderCoeff (M : Medium SlabPos) (l : ℕ) : Measurable (orderCoeff M l) :=
  M.measurable_χ.mul (measurable_const.sub (M.measurable_ω₀.mul (M.measurable_g l)))

theorem exists_orderCoeff_bound (M : Medium SlabPos) (l : ℕ) :
    ∃ C, ∀ x, |orderCoeff M l x| ≤ C := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  refine ⟨2 * C, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := orderCoeff_mem M l x
  rw [abs_of_nonneg h1]
  linarith [hC x]

/-- The collision operator on a sum of two Legendre orders with position-dependent
amplitudes. -/
theorem collision_two_orders (M : Medium SlabPos) (u v : SlabPos → ℝ) (j l : ℕ)
    (q : SlabPos × S2) :
    M.collision (fun q => u q.1 * (legendreP j).eval (mu q.2)
        + v q.1 * (legendreP l).eval (mu q.2)) q =
      orderCoeff M j q.1 * (u q.1 * (legendreP j).eval (mu q.2))
        + orderCoeff M l q.1 * (v q.1 * (legendreP l).eval (mu q.2)) := by
  have hint : ∀ (a : ℝ) (n : ℕ), Integrable (fun Ω' : S2 => M.p q.1 ⟪(q.2 : E3), (Ω' : E3)⟫ *
      (a * (legendreP n).eval (mu Ω'))) sphereProb := fun a n => by
    refine ((M.isPhase q.1).integrable_inner q.2).mul_bdd (c := |a|)
      (continuous_const.mul (continuous_legendre_cosine n)).aestronglyMeasurable
      (Eventually.of_forall fun Ω' => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_legendre_cosine_le n Ω')
  have h1 := M.scatter_legendre j (fun _ => vertical) u q
  have h2 := M.scatter_legendre l (fun _ => vertical) v q
  simp only [inner_vertical'] at h1 h2
  have h3 : M.scatter (fun q => u q.1 * (legendreP j).eval (mu q.2)
      + v q.1 * (legendreP l).eval (mu q.2)) q =
      M.scatter (fun q => u q.1 * (legendreP j).eval (mu q.2)) q
        + M.scatter (fun q => v q.1 * (legendreP l).eval (mu q.2)) q := by
    simp only [Medium.scatter, mul_add]
    exact integral_add (hint _ _) (hint _ _)
  simp only [Medium.collision, h3, h1, h2, orderCoeff]
  ring

theorem collision_order (M : Medium SlabPos) (u : SlabPos → ℝ) (l : ℕ) (q : SlabPos × S2) :
    M.collision (fun q => u q.1 * (legendreP l).eval (mu q.2)) q =
      orderCoeff M l q.1 * (u q.1 * (legendreP l).eval (mu q.2)) := by
  have h := collision_two_orders M u (fun _ => 0) l l q
  simpa using h

section Energy

variable {Lx Ly : ℝ} [IsProbabilityMeasure (cellProb Lx Ly)] {S : Set ℝ}

/-- The collision energy of `s(z) P_l(μ)` under a bound on the layer means of `χ (1 - ω₀ g_l)`. -/
theorem energy_order_le (M : Medium SlabPos) (l : ℕ) {s : ℝ → ℝ}
    (hs : IntegrableOn (fun z => s z ^ 2) S) {A : ℝ}
    (hA : ∀ᵐ z ∂volume.restrict S, ∫ y, orderCoeff M l (y, z) ∂cellProb Lx Ly ≤ A) :
    ∫ q, s q.1.2 * (legendreP l).eval (mu q.2) *
        M.collision (fun q => s q.1.2 * (legendreP l).eval (mu q.2)) q
          ∂((strip Lx Ly S).prod sphereProb) ≤
      A * (∫ z in S, s z ^ 2) / (2 * l + 1) := by
  obtain ⟨C, hC⟩ := exists_orderCoeff_bound M l
  have h1 := integral_mean_le (measurable_orderCoeff M l) hC hA hs fun z => sq_nonneg _
  have h2 : ∀ q : SlabPos × S2, s q.1.2 * (legendreP l).eval (mu q.2) *
      M.collision (fun q => s q.1.2 * (legendreP l).eval (mu q.2)) q =
        (orderCoeff M l q.1 * s q.1.2 ^ 2) *
          ((legendreP l).eval (mu q.2) * (legendreP l).eval (mu q.2)) := fun q => by
    have h3 := collision_order M (fun x => s x.2) l q
    rw [h3]
    ring
  simp only [h2]
  rw [integral_prod_mul (fun x : SlabPos => orderCoeff M l x * s x.2 ^ 2)
    (fun Ω : S2 => (legendreP l).eval (mu Ω) * (legendreP l).eval (mu Ω)),
    integral_legendre_cosine_mul, ite_eq_left rfl, mul_one_div]
  have h4 : (0 : ℝ) < 2 * l + 1 := by positivity
  gcongr
  exact h1.2

/-- The dual energy of `s(z) (α P_j(μ) + β P_l(μ))` under bounds on the layer-harmonic means of
`χ (1 - ω₀ g_j)` and `χ (1 - ω₀ g_l)`. -/
theorem dual_energy_two_orders (M : Medium SlabPos) {j l : ℕ} {α β : ℝ}
    (hjl : α * β = 0 ∨ j ≠ l) {s : ℝ → ℝ} (hs : MemLp s 2 (volume.restrict S)) {Hj Hl : ℝ}
    (hHj : 0 < Hj) (hHl : 0 < Hl)
    (hj : ∀ᵐ z ∂volume.restrict S, Hj ≤ layerHarmonic Lx Ly (orderCoeff M j) z)
    (hl : ∀ᵐ z ∂volume.restrict S, Hl ≤ layerHarmonic Lx Ly (orderCoeff M l) z)
    {f : SlabPos × S2 → ℝ} (hf : MemLp f 2 ((strip Lx Ly S).prod sphereProb)) :
    -2 * ∫ q, f q * (s q.1.2 * (α * (legendreP j).eval (mu q.2)
        + β * (legendreP l).eval (mu q.2))) ∂((strip Lx Ly S).prod sphereProb) ≤
      (∫ q, f q * M.collision f q ∂((strip Lx Ly S).prod sphereProb))
        + (α ^ 2 / (2 * j + 1) / Hj + β ^ 2 / (2 * l + 1) / Hl) * ∫ z in S, s z ^ 2 := by
  have hs2 : IntegrableOn (fun z => s z ^ 2) S := hs.integrable_sq
  have hmj := measurable_orderCoeff M j
  have hml := measurable_orderCoeff M l
  have pj := ae_pos_of_harmonic (S := S) hmj hHj hj
  have pl := ae_pos_of_harmonic (S := S) hml hHl hl
  obtain ⟨ij, bj⟩ := integral_div_harmonic_le hmj hHj hj hs2 fun z => sq_nonneg _
  obtain ⟨il, bl⟩ := integral_div_harmonic_le hml hHl hl hs2 fun z => sq_nonneg _
  have cPj := continuous_legendre_cosine j
  have cPl := continuous_legendre_cosine l
  set g : SlabPos × S2 → ℝ := fun q => s q.1.2 * (α * (legendreP j).eval (mu q.2)
        + β * (legendreP l).eval (mu q.2)) with hg
  set r : SlabPos × S2 → ℝ := fun q =>
    s q.1.2 * α / orderCoeff M j q.1 * (legendreP j).eval (mu q.2)
      + s q.1.2 * β / orderCoeff M l q.1 * (legendreP l).eval (mu q.2) with hr
  have hsm : AEStronglyMeasurable (fun q : SlabPos × S2 => s q.1.2)
      ((strip Lx Ly S).prod sphereProb) := by
    have := memLp_height_dir (Lx := Lx) (Ly := Ly) hs (k := fun _ => 1) continuous_const
    simpa using this.aestronglyMeasurable
  have hgL : MemLp g 2 ((strip Lx Ly S).prod sphereProb) :=
    memLp_height_dir hs ((continuous_const.mul cPj).add (continuous_const.mul cPl))
  have hrm : AEStronglyMeasurable r ((strip Lx Ly S).prod sphereProb) := by
    refine AEMeasurable.aestronglyMeasurable ?_
    have a1 := hsm.aemeasurable
    have a2 : AEMeasurable (fun q : SlabPos × S2 => orderCoeff M j q.1)
      ((strip Lx Ly S).prod sphereProb) := (hmj.comp measurable_fst).aemeasurable
    have a3 : AEMeasurable (fun q : SlabPos × S2 => orderCoeff M l q.1)
      ((strip Lx Ly S).prod sphereProb) := (hml.comp measurable_fst).aemeasurable
    have a4 : AEMeasurable (fun q : SlabPos × S2 => (legendreP j).eval (mu q.2))
      ((strip Lx Ly S).prod sphereProb) := (cPj.measurable.comp measurable_snd).aemeasurable
    have a5 : AEMeasurable (fun q : SlabPos × S2 => (legendreP l).eval (mu q.2))
      ((strip Lx Ly S).prod sphereProb) := (cPl.measurable.comp measurable_snd).aemeasurable
    exact (((a1.mul_const α).div a2).mul a4).add (((a1.mul_const β).div a3).mul a5)
  have hKr : ∀ᵐ q ∂((strip Lx Ly S).prod sphereProb), M.collision r q = g q := by
    filter_upwards [Medium.ae_fst pj, Medium.ae_fst pl] with q h1 h2
    have h3 := collision_two_orders M (fun x => s x.2 * α / orderCoeff M j x)
      (fun x => s x.2 * β / orderCoeff M l x) j l q
    rw [hr, h3, hg]
    simp only
    field_simp
  -- the pairing of `g` and `r`
  have hgr : ∀ q : SlabPos × S2, g q * r q =
      (s q.1.2 ^ 2 / orderCoeff M j q.1) * ((α * (legendreP j).eval (mu q.2)
          + β * (legendreP l).eval (mu q.2)) * (α * (legendreP j).eval (mu q.2)))
        + (s q.1.2 ^ 2 / orderCoeff M l q.1) * ((α * (legendreP j).eval (mu q.2)
          + β * (legendreP l).eval (mu q.2)) * (β * (legendreP l).eval (mu q.2))) := fun q => by
    simp only [hg, hr]
    ring
  have k1 : Integrable (fun Ω : S2 => (α * (legendreP j).eval (mu Ω)
      + β * (legendreP l).eval (mu Ω)) * (α * (legendreP j).eval (mu Ω))) sphereProb :=
    integrable_of_continuous_sphere (by fun_prop)
  have k2 : Integrable (fun Ω : S2 => (α * (legendreP j).eval (mu Ω)
      + β * (legendreP l).eval (mu Ω)) * (β * (legendreP l).eval (mu Ω))) sphereProb :=
    integrable_of_continuous_sphere (by fun_prop)
  have m1 := ij.mul_prod k1
  have m2 := il.mul_prod k2
  have cjj := integral_legendre_cosine_mul j j
  have cll := integral_legendre_cosine_mul l l
  have cjl := integral_legendre_cosine_mul j l
  rw [ite_eq_left rfl] at cjj cll
  have hcross : α * β * ∫ Ω, (legendreP j).eval (mu Ω) * (legendreP l).eval (mu Ω) ∂sphereProb
      = 0 := by
    rcases hjl with h | h
    · rw [h, zero_mul]
    · rw [cjl, ite_eq_right h, mul_zero]
  have njj : Integrable (fun Ω : S2 => (legendreP j).eval (mu Ω) * (legendreP j).eval (mu Ω))
    sphereProb := integrable_of_continuous_sphere (by fun_prop)
  have nll : Integrable (fun Ω : S2 => (legendreP l).eval (mu Ω) * (legendreP l).eval (mu Ω))
    sphereProb := integrable_of_continuous_sphere (by fun_prop)
  have njl : Integrable (fun Ω : S2 => (legendreP j).eval (mu Ω) * (legendreP l).eval (mu Ω))
    sphereProb := integrable_of_continuous_sphere (by fun_prop)
  have v1 : ∫ Ω : S2, (α * (legendreP j).eval (mu Ω) + β * (legendreP l).eval (mu Ω))
      * (α * (legendreP j).eval (mu Ω)) ∂sphereProb = α ^ 2 / (2 * j + 1) := by
    have h1 : ∀ Ω : S2, (α * (legendreP j).eval (mu Ω) + β * (legendreP l).eval (mu Ω))
        * (α * (legendreP j).eval (mu Ω)) =
        α ^ 2 * ((legendreP j).eval (mu Ω) * (legendreP j).eval (mu Ω))
          + α * β * ((legendreP j).eval (mu Ω) * (legendreP l).eval (mu Ω)) := fun Ω => by ring
    simp only [h1]
    rw [integral_add (njj.const_mul _) (njl.const_mul _), integral_const_mul, integral_const_mul,
      hcross, cjj]
    ring
  have v2 : ∫ Ω : S2, (α * (legendreP j).eval (mu Ω) + β * (legendreP l).eval (mu Ω))
      * (β * (legendreP l).eval (mu Ω)) ∂sphereProb = β ^ 2 / (2 * l + 1) := by
    have h1 : ∀ Ω : S2, (α * (legendreP j).eval (mu Ω) + β * (legendreP l).eval (mu Ω))
        * (β * (legendreP l).eval (mu Ω)) =
        β ^ 2 * ((legendreP l).eval (mu Ω) * (legendreP l).eval (mu Ω))
          + α * β * ((legendreP j).eval (mu Ω) * (legendreP l).eval (mu Ω)) := fun Ω => by ring
    simp only [h1]
    rw [integral_add (nll.const_mul _) (njl.const_mul _), integral_const_mul, integral_const_mul,
      hcross, cll]
    ring
  have hint : Integrable (fun q => g q * r q) ((strip Lx Ly S).prod sphereProb) := by
    simp only [hgr]
    exact m1.add m2
  have hval : ∫ q, g q * r q ∂((strip Lx Ly S).prod sphereProb) ≤
      (α ^ 2 / (2 * j + 1) / Hj + β ^ 2 / (2 * l + 1) / Hl) * ∫ z in S, s z ^ 2 := by
    simp only [hgr]
    rw [integral_add m1 m2,
      integral_prod_mul (fun x : SlabPos => s x.2 ^ 2 / orderCoeff M j x)
        (fun Ω : S2 => (α * (legendreP j).eval (mu Ω)
          + β * (legendreP l).eval (mu Ω)) * (α * (legendreP j).eval (mu Ω))),
      integral_prod_mul (fun x : SlabPos => s x.2 ^ 2 / orderCoeff M l x)
        (fun Ω : S2 => (α * (legendreP j).eval (mu Ω)
          + β * (legendreP l).eval (mu Ω)) * (β * (legendreP l).eval (mu Ω))), v1, v2]
    have h1 := mul_le_mul_of_nonneg_right bj (by positivity : 0 ≤ α ^ 2 / (2 * (j : ℝ) + 1))
    have h2 := mul_le_mul_of_nonneg_right bl (by positivity : 0 ≤ β ^ 2 / (2 * (l : ℝ) + 1))
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring
  -- the exhaustion
  let A : ℕ → Set SlabPos := fun n =>
    {x | 1 / ((n : ℝ) + 1) ≤ orderCoeff M j x ∧ 1 / ((n : ℝ) + 1) ≤ orderCoeff M l x}
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_le measurable_const hmj).inter (measurableSet_le measurable_const hml)
  have hmono : Monotone A := by
    intro n k hnk x hx
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      gcongr
    exact ⟨h1.trans hx.1, h1.trans hx.2⟩
  have hAr : ∀ n, MemLp (fun q : SlabPos × S2 => (A n).indicator (fun _ => r q) q.1) 2
      ((strip Lx Ly S).prod sphereProb) := by
    intro n
    have h1 : MemLp (fun q : SlabPos × S2 => s q.1.2) 2 ((strip Lx Ly S).prod sphereProb) := by
      have := memLp_height_dir (Lx := Lx) (Ly := Ly) hs (k := fun _ => 1) continuous_const
      simpa using this
    have h2 : (fun q : SlabPos × S2 => (A n).indicator (fun _ => r q) q.1) =
        (Prod.fst ⁻¹' A n).indicator r := by
      funext q
      by_cases hq : q.1 ∈ A n
      · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ Prod.fst ⁻¹' A n from hq)]
      · rw [indicator_of_notMem hq, indicator_of_notMem (show q ∉ Prod.fst ⁻¹' A n from hq)]
    rw [h2]
    refine h1.of_le_mul (c := (n + 1) * (|α| + |β|))
      (hrm.indicator (measurable_fst (hAm n))) (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ Prod.fst ⁻¹' A n
    · rw [indicator_of_mem hq]
      have hn : (0 : ℝ) < n + 1 := by positivity
      have hinv : ∀ {c : ℝ}, 1 / ((n : ℝ) + 1) ≤ c → |c|⁻¹ ≤ n + 1 := fun {c} hc => by
        have h0 : 0 < c := lt_of_lt_of_le (by positivity) hc
        rw [abs_of_pos h0]
        rw [one_div] at hc
        exact inv_le_of_inv_le₀ hn hc
      have e : ∀ (γ c P : ℝ), 1 / ((n : ℝ) + 1) ≤ c → |P| ≤ 1 →
          |s q.1.2 * γ / c * P| ≤ (n + 1) * |γ| * |s q.1.2| := fun γ c P hc hP => by
        rw [abs_mul, abs_div, abs_mul, div_eq_mul_inv]
        calc |s q.1.2| * |γ| * |c|⁻¹ * |P| ≤ |s q.1.2| * |γ| * (n + 1) * 1 := by
              gcongr
              exact hinv hc
          _ = (n + 1) * |γ| * |s q.1.2| := by ring
      have e1 := e α _ _ hq.1 (abs_legendre_cosine_le j q.2)
      have e2 := e β _ _ hq.2 (abs_legendre_cosine_le l q.2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
      ring
    · rw [indicator_of_notMem hq, norm_zero]
      positivity
  have hcover : ∀ᵐ q ∂((strip Lx Ly S).prod sphereProb), q.1 ∉ ⋃ n, A n → g q = 0 := by
    filter_upwards [Medium.ae_fst pj, Medium.ae_fst pl] with q h1 h2 hq
    refine absurd ?_ hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h1 h2)
    exact mem_iUnion.2 ⟨n, (lt_min_iff.1 hn).1.le, (lt_min_iff.1 hn).2.le⟩
  have h := M.dual_energy_of_collision_eq hKr hgL hrm hint A hAm hmono hAr hcover hf
  linarith

end Energy

/-! ### Membership in the transport space -/

/-- The test function `h(z) p(Ω₃)`. -/
def heightTest (h p : ℝ → ℝ) (x : SlabPos × E3) : ℝ := h x.1.2 * p (x.2 2)

section Membership

variable {Lx Ly : ℝ} {h p : ℝ → ℝ}

theorem contDiff_heightTest (hh : ContDiff ℝ 1 h) (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (heightTest h p) :=
  (hh.comp (contDiff_snd.comp contDiff_fst)).mul
    (hp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd))

theorem slabTest_heightTest (hh : ContDiff ℝ 1 h) (hp : ContDiff ℝ 1 p) :
    SlabTest Lx Ly (heightTest h p) :=
  ⟨contDiff_heightTest hh hp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem slabStream_heightTest (hh : ContDiff ℝ 1 h) (hp : ContDiff ℝ 1 p) (q : SlabPos × S2) :
    slabStream (heightTest h p) q = deriv h q.1.2 * mu q.2 * p (mu q.2) := by
  have h1 : HasDerivAt (fun s : ℝ => ((q.1, (q.2 : E3)) : SlabPos × E3)
      + s • ((slabDir (q.2 : E3), 0) : SlabPos × E3)) (slabDir (q.2 : E3), 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((slabDir (q.2 : E3), 0) : SlabPos × E3)).const_add ((q.1, (q.2 : E3)) : SlabPos × E3)
  have h2 : HasFDerivAt (heightTest h p) (fderiv ℝ (heightTest h p) (q.1, (q.2 : E3)))
      (((q.1, (q.2 : E3)) : SlabPos × E3) + (0 : ℝ) • ((slabDir (q.2 : E3), 0) : SlabPos × E3)) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_heightTest hh hp).differentiable one_ne_zero _).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun s : ℝ => h (q.1.2 + s * mu q.2) * p (mu q.2))
      (deriv h q.1.2 * mu q.2 * p (mu q.2)) 0 := by
    have h5 : HasDerivAt (fun s : ℝ => q.1.2 + s * mu q.2) (mu q.2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (mu q.2)).const_add q.1.2
    have h6 : HasDerivAt h (deriv h q.1.2) (q.1.2 + 0 * mu q.2) := by
      rw [zero_mul, add_zero]
      exact (hh.differentiable one_ne_zero _).hasDerivAt
    exact (h6.comp (0 : ℝ) h5).mul_const _
  refine h3.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp [heightTest, slabDir, mu]

theorem slabStream_mul_apply {v w : SlabPos × E3 → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (q : SlabPos × S2) :
    slabStream (v * w) q =
      v (q.1, (q.2 : E3)) * slabStream w q + slabStream v q * w (q.1, (q.2 : E3)) := by
  unfold slabStream
  rw [fderiv_mul (hv.differentiable one_ne_zero _) (hw.differentiable one_ne_zero _)]
  change v _ * fderiv ℝ w _ _ + w _ * fderiv ℝ v _ _ = _
  ring

/-- `h(z) p(μ)` lies in the transport space of the slab. -/
theorem slab_W (D : Slab) (hh : ContDiff ℝ 1 h) (hp : ContDiff ℝ 1 p) :
    D.data.W (fun q => h q.1.2 * p (mu q.2)) (fun q => deriv h q.1.2 * mu q.2 * p (mu q.2))
      (fun q => h 0 * p (mu q.2)) (fun q => h D.L * p (mu q.2)) :=
  D.valid.W_of_core ⟨heightTest h p, slabTest_heightTest hh hp, rfl,
    funext fun q => (slabStream_heightTest hh hp q).symm, rfl, rfl⟩

/-- `h(z) p(μ)` lies in the transport space of the half-space when `h` and `h'` are square
integrable. -/
theorem half_W (hx : 0 < Lx) (hy : 0 < Ly) (hh : ContDiff ℝ 1 h) (hp : ContDiff ℝ 1 p)
    (h1 : MemLp h 2 (volume.restrict (Ioi 0))) (h2 : MemLp (deriv h) 2 (volume.restrict (Ioi 0))) :
    (halfData Lx Ly).W (fun q => h q.1.2 * p (mu q.2))
      (fun q => deriv h q.1.2 * mu q.2 * p (mu q.2)) (fun q => h 0 * p (mu q.2)) (fun _ => 0) := by
  have hV := halfData_valid hx hy
  have : IsProbabilityMeasure (cellProb Lx Ly) := hV.prob_ν
  have hfin := hV.isFiniteMeasure_face
  have hpc : Continuous fun Ω : S2 => p (mu Ω) := hp.continuous.comp continuous_cosine
  obtain ⟨K, hK⟩ := exists_bound_dir hpc
  refine ⟨memLp_height_dir h1 hpc, ?_, ?_, MemLp.zero', ?_⟩
  · have h3 := memLp_height_dir (Lx := Lx) (Ly := Ly) h2
      (k := fun Ω => mu Ω * p (mu Ω)) (continuous_cosine.mul hpc)
    have h4 : (fun q : SlabPos × S2 => deriv h q.1.2 * mu q.2 * p (mu q.2)) =
        fun q => deriv h q.1.2 * (mu q.2 * p (mu q.2)) := funext fun q => mul_assoc _ _ _
    rw [h4]
    exact h3
  · refine MemLp.of_bound ((continuous_const.mul (hpc.comp continuous_snd)).aestronglyMeasurable)
      (|h 0| * K) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK q.2) (abs_nonneg _)
  · rintro v Dv v0 vL ⟨t, ht, ⟨R, hR⟩, rfl, rfl, rfl, rfl⟩
    have ht' := slabTest_heightTest (Lx := Lx) (Ly := Ly) hh hp
    have h3 : SlabTest Lx Ly (heightTest h p * t) := by
      refine ⟨ht'.1.mul ht.1, fun x y z Ω => ?_, fun x y z Ω => ?_⟩
      · rw [Pi.mul_apply, Pi.mul_apply, ht.2.1, ht'.2.1]
      · rw [Pi.mul_apply, Pi.mul_apply, ht.2.2, ht'.2.2]
    have h4 := hV.core_div ⟨heightTest h p * t, h3,
      ⟨R, fun y z Ω hz => by rw [Pi.mul_apply, hR y z Ω hz, mul_zero]⟩, rfl, rfl, rfl, rfl⟩
    refine Eq.trans ?_ (h4.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [slabStream_mul_apply ht'.1 ht.1, slabStream_heightTest hh hp]
      rfl
    · simp only [mul_zero, integral_zero, Pi.mul_apply]
      congr 2
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      change _ = mu q.2 * (h 0 * p (mu q.2)) * _
      rw [mul_assoc]
      rfl

end Membership

/-! ### Face integrals -/

section Face

variable {Lx Ly : ℝ}

/-- The half-range face integral of a function of the cosine. -/
theorem two_mul_integral_face [IsProbabilityMeasure (cellProb Lx Ly)] {h : ℝ → ℝ}
    (hh : Continuous h) :
    2 * ∫ q : (ℝ × ℝ) × S2, max (mu q.2) 0 * h (mu q.2) ∂((cellProb Lx Ly).prod sphereProb) =
      ∫ t in (0 : ℝ)..1, t * h t := by
  have h1 := integral_fun_snd (μ := cellProb Lx Ly) (ν := sphereProb)
    fun Ω : S2 => max (mu Ω) 0 * h (mu Ω)
  have hc : Continuous fun t : ℝ => max t 0 * h t := (continuous_id.max continuous_const).mul hh
  rw [h1, integral_cosine (f := fun t => max t 0 * h t) hc,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1)]
  have h2 : ∫ t in (-1 : ℝ)..0, max t 0 * h t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      simp [ht.2]
  have h3 : ∫ t in (0 : ℝ)..1, max t 0 * h t = ∫ t in (0 : ℝ)..1, t * h t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp [ht.1]
  rw [h2, h3]
  simp

theorem slab_half_cosine (D : Slab) {h : ℝ → ℝ} (hh : Continuous h) :
    D.data.half (fun q => h (mu q.2)) = ∫ t in (0 : ℝ)..1, t * h t := by
  have : IsProbabilityMeasure (cellProb D.Lx D.Ly) := D.valid.prob_ν
  exact two_mul_integral_face hh

theorem halfSpace_half_cosine (hx : 0 < Lx) (hy : 0 < Ly) {h : ℝ → ℝ} (hh : Continuous h) :
    (halfData Lx Ly).half (fun q => h (mu q.2)) = ∫ t in (0 : ℝ)..1, t * h t := by
  have : IsProbabilityMeasure (cellProb Lx Ly) := (halfData_valid hx hy).prob_ν
  exact two_mul_integral_face hh

end Face

/-! ### Depths -/

/-- A depth is the integral over the position measure. -/
theorem integral_eq_depth (D : Slab) {f : SlabPos → ℝ} (hm : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    Integrable f D.posMeasure ∧ ∫ x, f x ∂D.posMeasure = D.depth f := by
  have : IsProbabilityMeasure (cellProb D.Lx D.Ly) := D.valid.prob_ν
  have hfin : IsFiniteMeasure (strip D.Lx D.Ly (Ioo 0 D.L)) := inferInstance
  have hi : Integrable f (strip D.Lx D.Ly (Ioo 0 D.L)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  refine ⟨hi, ?_⟩
  change ∫ x, f x ∂strip D.Lx D.Ly (Ioo 0 D.L) = _
  rw [integral_prod_symm _ hi, Slab.depth, intervalIntegral.integral_of_le D.L_pos.le,
    integral_Ioc_eq_integral_Ioo]

theorem integral_orderCoeff (D : Slab) (M : Medium SlabPos) (l : ℕ) :
    Integrable (orderCoeff M l) D.posMeasure ∧
      ∫ x, orderCoeff M l x ∂D.posMeasure = D.depth (orderCoeff M l) := by
  obtain ⟨C, hC⟩ := exists_orderCoeff_bound M l
  exact integral_eq_depth D (measurable_orderCoeff M l) hC

end RadiativeBounds.LayerTrial
