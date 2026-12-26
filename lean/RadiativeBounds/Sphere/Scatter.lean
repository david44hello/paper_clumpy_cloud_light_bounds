-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Sphere.Facts
public import RadiativeBounds.Sphere.Zonal
public import RadiativeBounds.Transport.System

/-!
# The scattering and collision operators

The scattering operator is a self-adjoint contraction of `L²` that commutes with parity. It acts
on Legendre polynomials of the direction by the moments `g_ℓ`. The collision operator is
non-negative and bounded.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds.Medium

variable {X : Type*} [MeasurableSpace X] (M : Medium X)

/-- The phase function at a position is a normalized kernel. -/
theorem isPhase (x : X) : IsPhase (M.p x) :=
  ⟨M.measurable_p.of_uncurry_left, M.p_nonneg x, M.p_normalized x⟩

/-- The moments lie in `[-1, 1]`. -/
theorem g_mem (l : ℕ) (x : X) : M.g l x ∈ Icc (-1 : ℝ) 1 := by
  have h1 : ‖∫ t in (-1 : ℝ)..1, M.p x t * (legendreP l).eval t‖ ≤ ∫ t in (-1 : ℝ)..1, M.p x t := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun t ht => ?_)
      (M.isPhase x).intervalIntegrable
    have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self ht
    have h0 := M.p_nonneg x t ht'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (abs_legendreP_le_one l ht')
  have h2 := M.p_normalized x
  rw [Real.norm_eq_abs] at h1
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  constructor <;> simp only [g] <;> linarith

theorem g_zero (x : X) : M.g 0 x = 1 := by
  have h := M.p_normalized x
  simpa [g, legendreP] using h

theorem measurable_g (l : ℕ) : Measurable (M.g l) := by
  have h1 : StronglyMeasurable (fun z : X × ℝ => M.p z.1 z.2 * (legendreP l).eval z.2) :=
    (M.measurable_p.mul
      ((legendreP l).continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have h2 : StronglyMeasurable fun x => ∫ t in Ioc (-1 : ℝ) 1, M.p x t * (legendreP l).eval t :=
    h1.integral_prod_right' (ν := volume.restrict (Ioc (-1 : ℝ) 1))
  have h3 : M.g l = fun x => (1 / 2) * ∫ t in Ioc (-1 : ℝ) 1, M.p x t * (legendreP l).eval t := by
    funext x
    rw [g, intervalIntegral.integral_of_le (by norm_num)]
  rw [h3]
  exact h2.measurable.const_mul _

theorem measurable_gMinOdd3 : Measurable M.gMinOdd3 :=
  measurable_const.min (Measurable.iInf fun k => M.measurable_g (2 * k + 3))

theorem measurable_gMinOdd1 : Measurable M.gMinOdd1 :=
  measurable_const.min (Measurable.iInf fun k => M.measurable_g (2 * k + 1))

theorem gMinOdd3_le (j : ℕ) (x : X) : M.gMinOdd3 x ≤ M.g (2 * j + 3) x :=
  (min_le_right _ _).trans
    (ciInf_le ⟨-1, by rintro _ ⟨k, rfl⟩; exact (M.g_mem (2 * k + 3) x).1⟩ j)

theorem gMinOdd1_le (j : ℕ) (x : X) : M.gMinOdd1 x ≤ M.g (2 * j + 1) x :=
  (min_le_right _ _).trans
    (ciInf_le ⟨-1, by rintro _ ⟨k, rfl⟩; exact (M.g_mem (2 * k + 1) x).1⟩ j)

theorem χtr_nonneg (x : X) : 0 ≤ M.χtr x := by
  refine mul_nonneg (M.χ_nonneg x) ?_
  obtain ⟨h0, h1⟩ := M.ω₀_mem x
  have h2 := (M.g_mem 1 x).2
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

theorem χa_nonneg (x : X) : 0 ≤ M.χa x :=
  mul_nonneg (sub_nonneg.2 (M.ω₀_mem x).2) (M.χ_nonneg x)

/-- `p(x, n·)` integrates to one over the sphere. -/
theorem integral_p (x : X) (n : S2) :
    ∫ Ω : S2, M.p x ⟪(n : E3), (Ω : E3)⟫ ∂sphereProb = 1 :=
  (M.isPhase x).integral_inner n

/-- Scattering leaves functions of position alone unchanged. -/
theorem scatter_const (u : X → ℝ) (q : X × S2) : M.scatter (fun q => u q.1) q = u q.1 := by
  simp only [scatter]
  rw [integral_mul_const, M.integral_p, one_mul]

/-- Scattering acts on `v(x)·Ω` by the first moment. -/
theorem scatter_linear (v : X → E3) (q : X × S2) :
    M.scatter (fun q => ⟪v q.1, (q.2 : E3)⟫) q = M.g 1 q.1 * ⟪v q.1, (q.2 : E3)⟫ :=
  funkHecke_linear q.2 (v q.1) (M.isPhase q.1).intervalIntegrable

/-- Scattering acts on `s(x) P_ℓ(Ω·a(x))` by the moment `g_ℓ`. -/
theorem scatter_legendre (l : ℕ) (a : X → S2) (s : X → ℝ) (q : X × S2) :
    M.scatter (fun q => s q.1 * (legendreP l).eval ⟪(q.2 : E3), (a q.1 : E3)⟫) q =
      M.g l q.1 * (s q.1 * (legendreP l).eval ⟪(q.2 : E3), (a q.1 : E3)⟫) := by
  have h := funkHecke_legendreP l q.2 (a q.1) (M.isPhase q.1).intervalIntegrable
  simp only [scatter, g]
  rw [mul_left_comm, ← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Ω => ?_)
  simp only
  ring

/-- Scattering commutes with parity. -/
theorem scatter_parity (f : X × S2 → ℝ) (q : X × S2) :
    M.scatter (parity f) q = parity (M.scatter f) q := by
  have h := measurePreserving_neg_sphereProb.integral_comp
    (Homeomorph.neg S2).measurableEmbedding
    (fun Ω' : S2 => M.p q.1 ⟪((-q.2 : S2) : E3), (Ω' : E3)⟫ * f (q.1, Ω'))
  simp only [scatter, parity]
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun Ω => ?_)
  simp only
  rw [coe_neg_sphere, coe_neg_sphere, inner_neg_neg]

section L2

variable {m : Measure X} [SFinite m]

omit [SFinite m] in
theorem ae_fst {P : X → Prop} (h : ∀ᵐ x ∂m, P x) : ∀ᵐ q ∂(m.prod sphereProb), P q.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

omit [SFinite m] in
/-- Equality at almost every direction for almost every position. -/
theorem ae_eq_of_ae_ae {F G : X × S2 → ℝ} (hF : AEStronglyMeasurable F (m.prod sphereProb))
    (hG : AEStronglyMeasurable G (m.prod sphereProb))
    (h : ∀ᵐ x ∂m, ∀ᵐ Ω ∂sphereProb, F (x, Ω) = G (x, Ω)) : F =ᵐ[m.prod sphereProb] G := by
  have hm := (hF.sub hG).eNorm
  have h0 : ∫⁻ q, ‖(F - G) q‖ₑ ∂(m.prod sphereProb) = 0 := by
    rw [lintegral_prod _ hm, lintegral_eq_zero_iff' hm.lintegral_prod_right']
    filter_upwards [h] with x hx
    simp only [Pi.zero_apply]
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [hx] with Ω hΩ
    simp [hΩ]
  rw [lintegral_eq_zero_iff' hm] at h0
  filter_upwards [h0] with q hq
  simpa [sub_eq_zero] using hq

/-- An `L²` function is in `L²` of the directions at almost every position. -/
theorem memLp_slice {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    ∀ᵐ x ∂m, MemLp (fun Ω => f (x, Ω)) 2 sphereProb := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae] with x h1 h2
  exact (memLp_two_iff_integrable_sq h1).2 h2

theorem scatter_congr_ae {f h : X × S2 → ℝ} (hfh : f =ᵐ[m.prod sphereProb] h) :
    M.scatter f =ᵐ[m.prod sphereProb] M.scatter h := by
  have h1 := ae_fst (Measure.ae_ae_of_ae_prod hfh)
  filter_upwards [h1] with q hq
  refine integral_congr_ae ?_
  filter_upwards [hq] with Ω hΩ
  rw [hΩ]

theorem aestronglyMeasurable_scatter {f : X × S2 → ℝ}
    (hf : AEStronglyMeasurable f (m.prod sphereProb)) :
    AEStronglyMeasurable (M.scatter f) (m.prod sphereProb) := by
  have h1 : StronglyMeasurable (fun z : (X × S2) × S2 =>
      M.p z.1.1 ⟪(z.1.2 : E3), (z.2 : E3)⟫ * hf.mk f (z.1.1, z.2)) := by
    refine (Measurable.mul ?_ ?_).stronglyMeasurable
    · exact M.measurable_p.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_inner_sphere_prod.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    · exact hf.stronglyMeasurable_mk.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : StronglyMeasurable (M.scatter (hf.mk f)) :=
    h1.integral_prod_right' (ν := sphereProb)
  exact h2.aestronglyMeasurable.congr (M.scatter_congr_ae hf.ae_eq_mk).symm

theorem eLpNorm_scatter_le {f : X × S2 → ℝ}
    (hf : AEStronglyMeasurable f (m.prod sphereProb)) :
    eLpNorm (M.scatter f) 2 (m.prod sphereProb) ≤ eLpNorm f 2 (m.prod sphereProb) := by
  have hS := M.aestronglyMeasurable_scatter hf
  refine eLpNorm_two_le_of_lintegral_le hS hf ?_
  rw [lintegral_prod _ (hS.eNorm.pow_const 2), lintegral_prod _ (hf.eNorm.pow_const 2)]
  refine lintegral_mono_ae ?_
  filter_upwards [hf.prodMk_left] with x hx
  exact (M.isPhase x).lintegral_conv_sq_le hx

theorem memLp_scatter {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    MemLp (M.scatter f) 2 (m.prod sphereProb) :=
  memLp_two_iff_lt_top.2 ((M.eLpNorm_scatter_le hf.aestronglyMeasurable).trans_lt
    (memLp_two_iff_lt_top.1 hf))

theorem scatter_add_ae {f h : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb))
    (hh : MemLp h 2 (m.prod sphereProb)) :
    M.scatter (f + h) =ᵐ[m.prod sphereProb] M.scatter f + M.scatter h := by
  refine ae_eq_of_ae_ae (M.memLp_scatter (hf.add hh)).aestronglyMeasurable
    ((M.memLp_scatter hf).add (M.memLp_scatter hh)).aestronglyMeasurable ?_
  filter_upwards [memLp_slice hf, memLp_slice hh] with x h1 h2
  exact (M.isPhase x).conv_add_ae h1 h2

theorem scatter_smul (a : ℝ) (f : X × S2 → ℝ) : M.scatter (a • f) = a • M.scatter f := by
  funext q
  simp only [scatter, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Ω => ?_)
  simp only
  ring

/-- The scattering operator is self-adjoint. -/
theorem integral_scatter_mul_comm {f h : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb))
    (hh : MemLp h 2 (m.prod sphereProb)) :
    ∫ q, f q * M.scatter h q ∂(m.prod sphereProb) =
      ∫ q, M.scatter f q * h q ∂(m.prod sphereProb) := by
  have i1 : Integrable (fun q => f q * M.scatter h q) (m.prod sphereProb) :=
    hf.integrable_mul (M.memLp_scatter hh)
  have i2 : Integrable (fun q => M.scatter f q * h q) (m.prod sphereProb) :=
    (M.memLp_scatter hf).integrable_mul hh
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae ?_
  filter_upwards [memLp_slice hf, memLp_slice hh] with x h1 h2
  exact (M.isPhase x).integral_mul_conv_comm h1 h2

/-- The scattering operator is a contraction at almost every position. -/
theorem integral_scatter_sq_le {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    ∀ᵐ x ∂m, ∫ Ω, M.scatter f (x, Ω) ^ 2 ∂sphereProb ≤ ∫ Ω, f (x, Ω) ^ 2 ∂sphereProb := by
  filter_upwards [memLp_slice hf] with x h1
  exact (M.isPhase x).integral_conv_sq_le h1

omit [SFinite m] in
/-- Multiplication by a bounded function of the position. -/
theorem memLp_fst_mul {c : X → ℝ} (hc : Measurable c) {C : ℝ} (hC : ∀ x, |c x| ≤ C)
    {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    MemLp (fun q => c q.1 * f q) 2 (m.prod sphereProb) := by
  refine MemLp.of_le_mul (c := C) hf
    ((hc.comp measurable_fst).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun q => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC q.1) (norm_nonneg _)

theorem memLp_collision {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    MemLp (M.collision f) 2 (m.prod sphereProb) := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  have h1 : MemLp (fun q => M.ω₀ q.1 * M.scatter f q) 2 (m.prod sphereProb) :=
    memLp_fst_mul M.measurable_ω₀ (C := 1)
      (fun x => abs_le.2 ⟨by linarith [(M.ω₀_mem x).1], (M.ω₀_mem x).2⟩) (M.memLp_scatter hf)
  exact memLp_fst_mul M.measurable_χ (C := C)
    (fun x => by rw [abs_of_nonneg (M.χ_nonneg x)]; exact hC x) (hf.sub h1)

/-- The collision form at a fixed position. -/
theorem integral_mul_collision_slice (x : X) {φ : S2 → ℝ} {f : X × S2 → ℝ}
    (hφ : MemLp φ 2 sphereProb) (hf : MemLp (fun Ω => f (x, Ω)) 2 sphereProb) :
    ∫ Ω, φ Ω * M.collision f (x, Ω) ∂sphereProb =
      M.χ x * ((∫ Ω, φ Ω * f (x, Ω) ∂sphereProb)
        - M.ω₀ x * ∫ Ω, φ Ω * sphereConv (M.p x) (fun Ω => f (x, Ω)) Ω ∂sphereProb) := by
  have hS := (M.isPhase x).memLp_conv hf
  have i1 : Integrable (fun Ω => φ Ω * f (x, Ω)) sphereProb := hφ.integrable_mul hf
  have i2 : Integrable (fun Ω => φ Ω * sphereConv (M.p x) (fun Ω => f (x, Ω)) Ω) sphereProb :=
    hφ.integrable_mul hS
  rw [← integral_const_mul (M.ω₀ x), ← integral_sub i1 (i2.const_mul _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun Ω => ?_)
  simp only [collision, scatter, sphereConv]
  ring

theorem integral_collision_mul_comm {f h : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb))
    (hh : MemLp h 2 (m.prod sphereProb)) :
    ∫ q, f q * M.collision h q ∂(m.prod sphereProb) =
      ∫ q, M.collision f q * h q ∂(m.prod sphereProb) := by
  have i1 : Integrable (fun q => f q * M.collision h q) (m.prod sphereProb) :=
    hf.integrable_mul (M.memLp_collision hh)
  have i2 : Integrable (fun q => M.collision f q * h q) (m.prod sphereProb) :=
    (M.memLp_collision hf).integrable_mul hh
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae ?_
  filter_upwards [memLp_slice hf, memLp_slice hh] with x h1 h2
  have e1 := M.integral_mul_collision_slice x h1 h2
  have e2 := M.integral_mul_collision_slice x h2 h1
  have e3 := (M.isPhase x).integral_mul_conv_comm h1 h2
  rw [e1, e3]
  simp only [mul_comm (M.collision f _)]
  rw [e2]
  simp only [mul_comm (h (x, _))]

/-- `⟨⟨f, K f⟩⟩ ≥ ∫ χ_a f² ≥ 0`. -/
theorem integral_χa_sq_le_collision {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    ∫ q, M.χa q.1 * f q ^ 2 ∂(m.prod sphereProb) ≤
      ∫ q, f q * M.collision f q ∂(m.prod sphereProb) := by
  obtain ⟨C, hC⟩ := M.χ_bounded
  have hχam : Measurable M.χa := (measurable_const.sub M.measurable_ω₀).mul M.measurable_χ
  have hχa : MemLp (fun q => M.χa q.1 * f q) 2 (m.prod sphereProb) := by
    refine memLp_fst_mul hχam (C := C) (fun x => ?_) hf
    rw [abs_of_nonneg (M.χa_nonneg x), χa]
    obtain ⟨h1, h2⟩ := M.ω₀_mem x
    nlinarith [M.χ_nonneg x, hC x, mul_nonneg h1 (M.χ_nonneg x)]
  have i1 : Integrable (fun q => M.χa q.1 * f q ^ 2) (m.prod sphereProb) :=
    (hχa.integrable_mul hf).congr (ae_of_all _ fun q => by simp only [Pi.mul_apply]; ring)
  have i2 : Integrable (fun q => f q * M.collision f q) (m.prod sphereProb) :=
    hf.integrable_mul (M.memLp_collision hf)
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_mono_ae i1.integral_prod_left i2.integral_prod_left ?_
  filter_upwards [memLp_slice hf] with x h1
  rw [M.integral_mul_collision_slice x h1 h1, integral_const_mul]
  have h2 := (M.isPhase x).integral_mul_conv_le h1
  simp only [← sq, χa]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (M.χ_nonneg x) (M.ω₀_mem x).1)
  nlinarith

theorem collision_nonneg {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    0 ≤ ∫ q, f q * M.collision f q ∂(m.prod sphereProb) := by
  refine le_trans ?_ (M.integral_χa_sq_le_collision hf)
  exact integral_nonneg fun q : X × S2 => mul_nonneg (M.χa_nonneg q.1) (sq_nonneg _)

theorem collision_add_ae {f h : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb))
    (hh : MemLp h 2 (m.prod sphereProb)) :
    M.collision (f + h) =ᵐ[m.prod sphereProb] M.collision f + M.collision h := by
  filter_upwards [M.scatter_add_ae hf hh] with q hq
  simp only [collision, hq, Pi.add_apply]
  ring

end L2

/-- The collision operator acts at each position. -/
theorem collision_indicator (A : Set X) (r : X × S2 → ℝ) (q : X × S2) :
    M.collision (fun q => A.indicator (fun _ => r q) q.1) q =
      A.indicator (fun _ => M.collision r q) q.1 := by
  by_cases hq : q.1 ∈ A
  · simp [collision, scatter, hq]
  · simp [collision, scatter, hq]

/-- If `K r = g` pointwise and `∫ g r` is finite, then `∫ g r` bounds the dual energy of `g`.
The function `r` itself need not be square integrable: it is enough that the position space is
exhausted by sets on which it is. -/
theorem dual_energy_of_collision_eq {m : Measure X} [SFinite m] {r g : X × S2 → ℝ}
    (hKr : ∀ᵐ q ∂(m.prod sphereProb), M.collision r q = g q)
    (hg : MemLp g 2 (m.prod sphereProb))
    (hrm : AEStronglyMeasurable r (m.prod sphereProb))
    (hint : Integrable (fun q => g q * r q) (m.prod sphereProb))
    (A : ℕ → Set X) (hAm : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hAr : ∀ n, MemLp (fun q => (A n).indicator (fun _ => r q) q.1) 2 (m.prod sphereProb))
    (hcover : ∀ᵐ q ∂(m.prod sphereProb), q.1 ∉ ⋃ n, A n → g q = 0)
    {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    -2 * ∫ q, f q * g q ∂(m.prod sphereProb) ≤
      (∫ q, f q * M.collision f q ∂(m.prod sphereProb))
        + ∫ q, g q * r q ∂(m.prod sphereProb) := by
  set P := m.prod sphereProb with hP
  have hfg : Integrable (fun q => f q * g q) P := hf.integrable_mul hg
  let S : ℕ → Set (X × S2) := fun n => Prod.fst ⁻¹' A n
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurable_fst (hAm n)
  have hSmono : Monotone S := fun i j hij => preimage_mono (hmono hij)
  have hSU : ∀ q, q ∈ (⋃ n, S n) ↔ q.1 ∈ ⋃ n, A n := fun q => by simp [S]
  -- the inequality on each set of the exhaustion
  have key : ∀ n, 0 ≤ (∫ q, f q * M.collision f q ∂P) + 2 * (∫ q in S n, f q * g q ∂P)
      + ∫ q in S n, g q * r q ∂P := by
    intro n
    set rn : X × S2 → ℝ := fun q => (A n).indicator (fun _ => r q) q.1 with hrn
    have hr : MemLp rn 2 P := hAr n
    have hKf := M.memLp_collision hf
    have hKr' := M.memLp_collision hr
    have i1 : Integrable (fun q => f q * M.collision f q) P := hf.integrable_mul hKf
    have i2 : Integrable (fun q => f q * M.collision rn q) P := hf.integrable_mul hKr'
    have i3 : Integrable (fun q => rn q * M.collision f q) P := hr.integrable_mul hKf
    have i4 : Integrable (fun q => rn q * M.collision rn q) P := hr.integrable_mul hKr'
    have h0 := M.collision_nonneg (hf.add hr)
    have h1 : ∫ q, (f + rn) q * M.collision (f + rn) q ∂P =
        ∫ q, ((f q * M.collision f q + f q * M.collision rn q)
          + (rn q * M.collision f q + rn q * M.collision rn q)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [M.collision_add_ae hf hr] with q hq
      rw [hq]
      simp only [Pi.add_apply]
      ring
    have h2 : ∫ q, rn q * M.collision f q ∂P = ∫ q, f q * M.collision rn q ∂P := by
      rw [M.integral_collision_mul_comm hr hf]
      exact integral_congr_ae (ae_of_all _ fun q => mul_comm _ _)
    have h3 : ∫ q, f q * M.collision rn q ∂P = ∫ q in S n, f q * g q ∂P := by
      rw [← integral_indicator (hSm n)]
      refine integral_congr_ae ?_
      filter_upwards [hKr] with q hq
      simp only [hrn, M.collision_indicator (A n) r q]
      by_cases hqA : q.1 ∈ A n
      · rw [indicator_of_mem hqA, indicator_of_mem (show q ∈ S n from hqA), hq]
      · rw [indicator_of_notMem hqA, indicator_of_notMem (show q ∉ S n from hqA), mul_zero]
    have h4 : ∫ q, rn q * M.collision rn q ∂P = ∫ q in S n, g q * r q ∂P := by
      rw [← integral_indicator (hSm n)]
      refine integral_congr_ae ?_
      filter_upwards [hKr] with q hq
      simp only [hrn, M.collision_indicator (A n) r q]
      by_cases hqA : q.1 ∈ A n
      · rw [indicator_of_mem hqA, indicator_of_mem hqA, indicator_of_mem (show q ∈ S n from hqA),
          hq, mul_comm]
      · rw [indicator_of_notMem hqA, indicator_of_notMem (show q ∉ S n from hqA), zero_mul]
    have h5 := h0.trans_eq h1
    have i12 : Integrable (fun q => f q * M.collision f q + f q * M.collision rn q) P := i1.add i2
    have i34 : Integrable (fun q => rn q * M.collision f q + rn q * M.collision rn q) P :=
      i3.add i4
    rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, h2, h3, h4] at h5
    linarith
  -- the limit
  have t1 := tendsto_setIntegral_of_monotone hSm hSmono (f := fun q => f q * g q) (μ := P)
    hfg.integrableOn
  have t2 := tendsto_setIntegral_of_monotone hSm hSmono (f := fun q => g q * r q) (μ := P)
    hint.integrableOn
  have e1 : ∫ q in ⋃ n, S n, f q * g q ∂P = ∫ q, f q * g q ∂P := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hcover] with q hq hqS
    rw [hq (fun h => hqS ((hSU q).2 h)), mul_zero]
  have e2 : ∫ q in ⋃ n, S n, g q * r q ∂P = ∫ q, g q * r q ∂P := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hcover] with q hq hqS
    rw [hq (fun h => hqS ((hSU q).2 h)), zero_mul]
  rw [e1] at t1
  rw [e2] at t2
  have hlim := ge_of_tendsto' ((tendsto_const_nhds.add (t1.const_mul 2)).add t2) key
  linarith

/-- For an odd bounded profile `h` and any axis `n`, scattering of `h(n·Ω)` is bounded below by
the odd moments. -/
theorem zonal_scatter_ge_one (x : X) (n : S2) {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∃ C, ∀ t, |h t| ≤ C) (hodd : ∀ t, h (-t) = -h t) :
    M.gMinOdd1 x * ∫ Ω : S2, h ⟪(n : E3), (Ω : E3)⟫ ^ 2 ∂sphereProb ≤
      ∫ Ω : S2, h ⟪(n : E3), (Ω : E3)⟫ *
        (∫ Ω' : S2, M.p x ⟪(Ω : E3), (Ω' : E3)⟫ * h ⟪(n : E3), (Ω' : E3)⟫ ∂sphereProb)
          ∂sphereProb := by
  have h1 := (M.isPhase x).zonal_ge n hm hb hodd (γ := M.gMinOdd1 x)
    fun j => M.gMinOdd1_le (j + 1) x
  have h2 : 0 ≤ kernelMoment (M.p x) 1 - M.gMinOdd1 x := sub_nonneg.2 (M.gMinOdd1_le 0 x)
  refine le_trans (le_add_of_nonneg_right ?_) h1
  exact mul_nonneg (mul_nonneg (by norm_num) h2) (sq_nonneg _)

/-- The same with the first moment separated:
`⟨h, S h⟩ ≥ g_min ‖h‖² + 3 (g₁ - g_min) (∫ (n·Ω) h)²`, where `g_min` is taken over `ℓ ≥ 3` odd. -/
theorem zonal_scatter_ge_three (x : X) (n : S2) {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∃ C, ∀ t, |h t| ≤ C) (hodd : ∀ t, h (-t) = -h t) :
    M.gMinOdd3 x * (∫ Ω : S2, h ⟪(n : E3), (Ω : E3)⟫ ^ 2 ∂sphereProb)
        + 3 * (M.g 1 x - M.gMinOdd3 x) *
          (∫ Ω : S2, ⟪(n : E3), (Ω : E3)⟫ * h ⟪(n : E3), (Ω : E3)⟫ ∂sphereProb) ^ 2 ≤
      ∫ Ω : S2, h ⟪(n : E3), (Ω : E3)⟫ *
        (∫ Ω' : S2, M.p x ⟪(Ω : E3), (Ω' : E3)⟫ * h ⟪(n : E3), (Ω' : E3)⟫ ∂sphereProb)
          ∂sphereProb :=
  (M.isPhase x).zonal_ge n hm hb hodd (γ := M.gMinOdd3 x) fun j => M.gMinOdd3_le j x

end RadiativeBounds.Medium
