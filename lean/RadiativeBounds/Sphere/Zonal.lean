-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Sphere.Kernel

/-!
# Zonal functions and the odd moments of a kernel

A lower bound for `⟨h, S h⟩` when `h` is an odd function of `n·Ω`, in terms of the odd Legendre
moments of the kernel. It is exact on finite Legendre sums and extends to bounded odd profiles by
density of the polynomials.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- The Legendre moment `½ ∫_{-1}^{1} k(t) P_ℓ(t) dt` of a kernel. -/
def kernelMoment (k : ℝ → ℝ) (l : ℕ) : ℝ :=
  (1 / 2) * ∫ t in (-1 : ℝ)..1, k t * (legendreP l).eval t

/-- The zonal Legendre function `Ω ↦ P_ℓ(n·Ω)`. -/
def zonalP (n : S2) (l : ℕ) (Ω : S2) : ℝ := (legendreP l).eval ⟪(n : E3), (Ω : E3)⟫

theorem continuous_zonalP (n : S2) (l : ℕ) : Continuous (zonalP n l) :=
  (legendreP l).continuous.comp (continuous_const.inner continuous_subtypeVal)

theorem memLp_of_continuous_sphere {f : S2 → ℝ} (hf : Continuous f) : MemLp f 2 sphereProb :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integrable_of_continuous_sphere {f : S2 → ℝ} (hf : Continuous f) :
    Integrable f sphereProb :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_zonalP_mul (n : S2) (j l : ℕ) :
    ∫ Ω, zonalP n j Ω * zonalP n l Ω ∂sphereProb =
      if j = l then 1 / (2 * (l : ℝ) + 1) else 0 := by
  rw [← integral_legendreP_mul j l]
  exact integral_inner_sphereProb n
    (f := fun t => (legendreP j).eval t * (legendreP l).eval t)
    (((legendreP j).continuous.mul (legendreP l).continuous).aestronglyMeasurable)

theorem IsPhase.conv_zonalP {k : ℝ → ℝ} (hk : IsPhase k) (n : S2) (l : ℕ) (Ω : S2) :
    sphereConv k (zonalP n l) Ω = kernelMoment k l * zonalP n l Ω := by
  have h := funkHecke_legendreP l Ω n hk.intervalIntegrable
  simp only [sphereConv, zonalP, kernelMoment]
  rw [real_inner_comm (Ω : E3) (n : E3), ← h]
  refine integral_congr_ae (ae_of_all _ fun Ω' => ?_)
  simp only
  rw [real_inner_comm (Ω' : E3) (n : E3)]

/-- Finite Legendre sums. -/
def zonalSum (n : S2) (N : ℕ) (b : ℕ → ℝ) (Ω : S2) : ℝ :=
  ∑ l ∈ Finset.range N, b l * zonalP n l Ω

theorem continuous_zonalSum (n : S2) (N : ℕ) (b : ℕ → ℝ) : Continuous (zonalSum n N b) :=
  continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_zonalP n l)

/-- Orthogonality for finite Legendre sums. -/
theorem integral_zonalSum_mul (n : S2) (N : ℕ) (b c : ℕ → ℝ) :
    ∫ Ω, zonalSum n N b Ω * zonalSum n N c Ω ∂sphereProb =
      ∑ l ∈ Finset.range N, b l * c l / (2 * (l : ℝ) + 1) := by
  have h1 : ∀ Ω, zonalSum n N b Ω * zonalSum n N c Ω =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (b j * c l) * (zonalP n j Ω * zonalP n l Ω) := by
    intro Ω
    simp only [zonalSum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hi : ∀ j l, Integrable (fun Ω => (b j * c l) * (zonalP n j Ω * zonalP n l Ω))
      sphereProb := fun j l =>
    integrable_of_continuous_sphere
      (continuous_const.mul ((continuous_zonalP n j).mul (continuous_zonalP n l)))
  simp only [h1]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi j l]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun l _ => hi j l]
  simp only [integral_const_mul, integral_zonalP_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range N) j, ite_eq_left hj]
  ring

theorem IsPhase.conv_zonalSum {k : ℝ → ℝ} (hk : IsPhase k) (n : S2) (N : ℕ) (b : ℕ → ℝ) (Ω : S2) :
    sphereConv k (zonalSum n N b) Ω = zonalSum n N (fun l => kernelMoment k l * b l) Ω := by
  have hi : ∀ l, Integrable (fun Ω' : S2 =>
      b l * (k ⟪(Ω : E3), (Ω' : E3)⟫ * zonalP n l Ω')) sphereProb := fun l => by
    refine Integrable.const_mul ?_ _
    refine (hk.integrable_inner Ω).mul_bdd (c := 1)
      (continuous_zonalP n l).aestronglyMeasurable ?_
    exact ae_of_all _ fun Ω' => abs_legendreP_le_one l (inner_sphere_mem_Icc n Ω')
  have h1 : ∀ Ω' : S2, k ⟪(Ω : E3), (Ω' : E3)⟫ * zonalSum n N b Ω' =
      ∑ l ∈ Finset.range N, b l * (k ⟪(Ω : E3), (Ω' : E3)⟫ * zonalP n l Ω') := by
    intro Ω'
    simp only [zonalSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∀ l, ∫ Ω' : S2, k ⟪(Ω : E3), (Ω' : E3)⟫ * zonalP n l Ω' ∂sphereProb =
      kernelMoment k l * zonalP n l Ω := fun l => hk.conv_zonalP n l Ω
  simp only [sphereConv, h1]
  rw [integral_finsetSum _ fun l _ => hi l]
  simp only [integral_const_mul, h2, zonalSum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The bound for finite sums of odd Legendre polynomials. -/
theorem IsPhase.zonalSum_ge {k : ℝ → ℝ} (hk : IsPhase k) (n : S2) {N : ℕ} (hN : 2 ≤ N)
    {b : ℕ → ℝ} (hb : ∀ l, Even l → b l = 0) {γ : ℝ}
    (hγ : ∀ j : ℕ, γ ≤ kernelMoment k (2 * j + 3)) :
    γ * (∫ Ω, zonalSum n N b Ω * zonalSum n N b Ω ∂sphereProb)
        + 3 * (kernelMoment k 1 - γ) *
          (∫ Ω, zonalP n 1 Ω * zonalSum n N b Ω ∂sphereProb) ^ 2 ≤
      ∫ Ω, zonalSum n N b Ω * sphereConv k (zonalSum n N b) Ω ∂sphereProb := by
  have h1 : ∀ Ω, zonalP n 1 Ω = zonalSum n N (fun l => if l = 1 then 1 else 0) Ω := by
    intro Ω
    have h1N : 1 ∈ Finset.range N := Finset.mem_range.2 (by omega)
    simp only [zonalSum, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range N) 1, ite_eq_left h1N]
  have h2 : ∫ Ω, zonalP n 1 Ω * zonalSum n N b Ω ∂sphereProb = b 1 / 3 := by
    have h1N : 1 ∈ Finset.range N := Finset.mem_range.2 (by omega)
    simp only [h1, integral_zonalSum_mul]
    simp only [ite_mul, one_mul, zero_mul, ite_div, zero_div]
    rw [Finset.sum_ite_eq' (Finset.range N) 1, ite_eq_left h1N]
    norm_num
  simp only [hk.conv_zonalSum, integral_zonalSum_mul, h2]
  have h3 : 3 * (kernelMoment k 1 - γ) * (b 1 / 3) ^ 2 =
      ∑ l ∈ Finset.range N,
        if l = 1 then (kernelMoment k 1 - γ) * (b 1 * b 1 / (2 * ((1 : ℕ) : ℝ) + 1)) else 0 := by
    have h1N : 1 ∈ Finset.range N := Finset.mem_range.2 (by omega)
    rw [Finset.sum_ite_eq' (Finset.range N) 1, ite_eq_left h1N]
    push_cast
    ring
  rw [h3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have hpos : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
  rcases Nat.even_or_odd l with he | ho
  · have hl : l ≠ 1 := by rintro rfl; exact absurd he (by decide)
    simp [hb l he, hl]
  · obtain ⟨j, rfl⟩ := ho
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [mul_zero, zero_add, ite_true]
      refine le_of_eq ?_
      ring
    · have hl : 2 * j + 1 ≠ 1 := by omega
      rw [ite_eq_right hl, add_zero]
      have h4 : γ ≤ kernelMoment k (2 * j + 1) := by
        have := hγ (j - 1)
        rwa [show 2 * (j - 1) + 3 = 2 * j + 1 by omega] at this
      have h5 : 0 ≤ b (2 * j + 1) * b (2 * j + 1) / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) :=
        div_nonneg (mul_self_nonneg _) hpos.le
      calc γ * (b (2 * j + 1) * b (2 * j + 1) / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1))
          ≤ kernelMoment k (2 * j + 1) *
            (b (2 * j + 1) * b (2 * j + 1) / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right h4 h5
        _ = _ := by ring

/-- Every polynomial is a finite Legendre sum. -/
theorem exists_legendreP_sum (N : ℕ) (q : Polynomial ℝ) (hq : ∀ i, N ≤ i → q.coeff i = 0) :
    ∃ a : ℕ → ℝ, ∀ t, q.eval t = ∑ l ∈ Finset.range N, a l * (legendreP l).eval t := by
  induction N generalizing q with
  | zero =>
    refine ⟨0, fun t => ?_⟩
    have : q = 0 := by
      ext i
      simpa using hq i (Nat.zero_le i)
    simp [this]
  | succ N ih =>
    have hlead : (legendreP N).coeff N ≠ 0 := by
      have h0 : legendreP N ≠ 0 := by
        intro h
        have := legendreP_eval_one N
        rw [h] at this
        simp at this
      have := Polynomial.leadingCoeff_ne_zero.2 h0
      rwa [Polynomial.leadingCoeff, natDegree_legendreP] at this
    obtain ⟨a, ha⟩ := ih (q - Polynomial.C (q.coeff N / (legendreP N).coeff N) * legendreP N)
      (fun i hi => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · field_simp
          ring
        · have h0 : (legendreP N).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [natDegree_legendreP]; exact hlt)
          rw [hq i hlt, h0]
          ring)
    refine ⟨fun l => if l = N then q.coeff N / (legendreP N).coeff N else a l, fun t => ?_⟩
    have h1 := ha t
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h1
    simp only [Finset.sum_range_succ, ite_true]
    have h2 : ∑ l ∈ Finset.range N,
        (if l = N then q.coeff N / (legendreP N).coeff N else a l) * (legendreP l).eval t =
        ∑ l ∈ Finset.range N, a l * (legendreP l).eval t :=
      Finset.sum_congr rfl fun l hl => by
        rw [ite_eq_right (Finset.mem_range.1 hl).ne]
    rw [h2, ← h1]
    ring

theorem memLp_profile (n : S2) {h : ℝ → ℝ} (hm : Measurable h) (hb : ∃ C, ∀ t, |h t| ≤ C) :
    MemLp (fun Ω : S2 => h ⟪(n : E3), (Ω : E3)⟫) 2 sphereProb := by
  obtain ⟨C, hC⟩ := hb
  exact MemLp.of_bound (hm.comp (measurable_inner_sphere n)).aestronglyMeasurable C
    (ae_of_all _ fun Ω => hC _)

/-- Bounded odd profiles are `L²` limits of finite sums of odd Legendre polynomials. -/
theorem exists_zonalSum_near (n : S2) {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∃ C, ∀ t, |h t| ≤ C) (hodd : ∀ t, h (-t) = -h t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, 2 ≤ N ∧ ∃ b : ℕ → ℝ, (∀ l, Even l → b l = 0) ∧
      eLpNorm (zonalSum n N b - fun Ω : S2 => h ⟪(n : E3), (Ω : E3)⟫) 2 sphereProb ≤
        ENNReal.ofReal ε := by
  have hφ := memLp_profile n hm hb
  have hin := measurable_inner_sphere n
  -- a continuous profile near `h`
  have hν : MemLp h 2 (sphereProb.map fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫) :=
    (memLp_map_measure_iff hm.aestronglyMeasurable hin.aemeasurable).2 hφ
  have : IsProbabilityMeasure (sphereProb.map fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫) :=
    (Measure.isProbabilityMeasure_map_iff hin.aemeasurable).2 inferInstance
  obtain ⟨c, hc, -⟩ := hν.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  rw [eLpNorm_map_measure (hm.aestronglyMeasurable.sub c.continuous.aestronglyMeasurable)
    hin.aemeasurable] at hc
  -- a polynomial near the continuous profile
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 c c.continuous.continuousOn
    (ε / 2) (by positivity)
  have hqc : Continuous fun Ω : S2 => q.eval ⟪(n : E3), (Ω : E3)⟫ :=
    q.continuous.comp (continuous_const.inner continuous_subtypeVal)
  have hcc : Continuous fun Ω : S2 => c ⟪(n : E3), (Ω : E3)⟫ :=
    c.continuous.comp (continuous_const.inner continuous_subtypeVal)
  have h2 : eLpNorm (fun Ω : S2 => c ⟪(n : E3), (Ω : E3)⟫ - q.eval ⟪(n : E3), (Ω : E3)⟫) 2
      sphereProb ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_le_of_ae_bound (hcc.sub hqc).aestronglyMeasurable (C := ε / 2)
      (ae_of_all _ fun Ω => ?_)).trans_eq ?_
    · simp only [Real.norm_eq_abs, Pi.sub_apply]
      rw [abs_sub_comm]
      exact (hq _ (inner_sphere_mem_Icc n Ω)).le
    · simp
  -- the difference and its odd part
  set d : S2 → ℝ := fun Ω => q.eval ⟪(n : E3), (Ω : E3)⟫ - h ⟪(n : E3), (Ω : E3)⟫ with hd
  have hdm : AEStronglyMeasurable d sphereProb :=
    hqc.aestronglyMeasurable.sub hφ.aestronglyMeasurable
  have h3 : eLpNorm d 2 sphereProb ≤ ENNReal.ofReal ε := by
    have e : d = -(((h - (c : ℝ → ℝ)) ∘ fun Ω : S2 => ⟪(n : E3), (Ω : E3)⟫) +
        fun Ω : S2 => c ⟪(n : E3), (Ω : E3)⟫ - q.eval ⟪(n : E3), (Ω : E3)⟫) := by
      funext Ω
      simp only [hd, Pi.neg_apply, Pi.add_apply, Function.comp, Pi.sub_apply]
      ring
    rw [e, eLpNorm_neg]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add hc h2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have h4 : eLpNorm (fun Ω => d (-Ω)) 2 sphereProb = eLpNorm d 2 sphereProb :=
    eLpNorm_comp_measurePreserving hdm measurePreserving_neg_sphereProb
  have hdm' : AEStronglyMeasurable (fun Ω => d (-Ω)) sphereProb :=
    hdm.comp_measurePreserving measurePreserving_neg_sphereProb
  obtain ⟨a, ha⟩ := exists_legendreP_sum (q.natDegree + 2) q
    (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  refine ⟨q.natDegree + 2, by omega, fun l => if Even l then 0 else a l,
    fun l hl => ite_eq_left hl, ?_⟩
  have e : (zonalSum n (q.natDegree + 2) (fun l => if Even l then 0 else a l) -
      fun Ω : S2 => h ⟪(n : E3), (Ω : E3)⟫) = (1 / 2 : ℝ) • (d - fun Ω => d (-Ω)) := by
    funext Ω
    have hneg : ⟪(n : E3), ((-Ω : S2) : E3)⟫ = -⟪(n : E3), (Ω : E3)⟫ := by
      rw [coe_neg_sphere, inner_neg_right]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd, hneg, hodd, ha, zonalSum, zonalP,
      legendreP_eval_neg]
    have h5 : ∑ l ∈ Finset.range (q.natDegree + 2),
        (if Even l then 0 else a l) * (legendreP l).eval ⟪(n : E3), (Ω : E3)⟫ =
        (1 / 2) * (∑ l ∈ Finset.range (q.natDegree + 2),
          a l * (legendreP l).eval ⟪(n : E3), (Ω : E3)⟫ -
          ∑ l ∈ Finset.range (q.natDegree + 2),
          a l * ((-1) ^ l * (legendreP l).eval ⟪(n : E3), (Ω : E3)⟫)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rw [hl.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.1 hl).neg_one_pow]; ring
    rw [h5]
    ring
  rw [e, eLpNorm_const_smul]
  have h6 : eLpNorm (d - fun Ω => d (-Ω)) 2 sphereProb ≤ ENNReal.ofReal (2 * ε) := by
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [h4, two_mul, ENNReal.ofReal_add hε.le hε.le]
    exact add_le_add h3 h3
  refine (mul_le_mul_right h6 _).trans_eq ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1
  ring

/-- `⟨h, S h⟩ ≥ γ ‖h‖² + 3 (g₁ - γ) (∫ (n·Ω) h)²` for a bounded odd profile `h(n·Ω)`, if `γ` is a
lower bound of the odd moments from the third on. -/
theorem IsPhase.zonal_ge {k : ℝ → ℝ} (hk : IsPhase k) (n : S2) {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∃ C, ∀ t, |h t| ≤ C) (hodd : ∀ t, h (-t) = -h t) {γ : ℝ}
    (hγ : ∀ j : ℕ, γ ≤ kernelMoment k (2 * j + 3)) :
    γ * (∫ Ω : S2, h ⟪(n : E3), (Ω : E3)⟫ ^ 2 ∂sphereProb)
        + 3 * (kernelMoment k 1 - γ) *
          (∫ Ω : S2, ⟪(n : E3), (Ω : E3)⟫ * h ⟪(n : E3), (Ω : E3)⟫ ∂sphereProb) ^ 2 ≤
      ∫ Ω : S2, h ⟪(n : E3), (Ω : E3)⟫ *
        sphereConv k (fun Ω' : S2 => h ⟪(n : E3), (Ω' : E3)⟫) Ω ∂sphereProb := by
  set φ : S2 → ℝ := fun Ω => h ⟪(n : E3), (Ω : E3)⟫ with hφdef
  have hφ : MemLp φ 2 sphereProb := memLp_profile n hm hb
  choose N hN b hbe hnear using fun j : ℕ =>
    exists_zonalSum_near n hm hb hodd (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  have hF : ∀ j, MemLp (zonalSum n (N j) (b j)) 2 sphereProb := fun j =>
    memLp_of_continuous_sphere (continuous_zonalSum n (N j) (b j))
  have t0 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have t1 : Tendsto (fun j => eLpNorm (zonalSum n (N j) (b j) - φ) 2 sphereProb) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t0 (fun _ => zero_le) hnear
  have t2 : Tendsto (fun j => eLpNorm (sphereConv k (zonalSum n (N j) (b j)) - sphereConv k φ) 2
      sphereProb) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t1 (fun _ => zero_le)
      fun j => ?_
    simp only
    rw [← eLpNorm_congr_ae (hk.conv_sub_ae (hF j) hφ)]
    exact hk.eLpNorm_conv_le ((hF j).sub hφ).aestronglyMeasurable
  have hZ : MemLp (zonalP n 1) 2 sphereProb :=
    memLp_of_continuous_sphere (continuous_zonalP n 1)
  have l1 := tendsto_integral_mul_of_L2 hF hφ hF hφ t1 t1
  have l2 := tendsto_integral_mul_of_L2 (fun _ : ℕ => hZ) hZ hF hφ (by simp) t1
  have l3 := tendsto_integral_mul_of_L2 hF hφ (fun j => hk.memLp_conv (hF j)) (hk.memLp_conv hφ)
    t1 t2
  have hlim := le_of_tendsto_of_tendsto'
    ((l1.const_mul γ).add ((l2.pow 2).const_mul (3 * (kernelMoment k 1 - γ)))) l3
    fun j => hk.zonalSum_ge n (hN j) (hbe j) hγ
  have e1 : ∀ Ω, zonalP n 1 Ω = ⟪(n : E3), (Ω : E3)⟫ := fun Ω => by
    simp [zonalP, legendreP]
  simpa only [e1, sq] using hlim

end RadiativeBounds
