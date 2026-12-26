-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.System
public import RadiativeBounds.Transport.LpLimits

/-!
# Weak equals strong, Green's identity and the chain rule

In a valid transport system every element of the transport space is a limit of core functions.
Green's identity for products and the chain rule follow.

The proof of the density is the projection theorem in the Hilbert space of quadruples
`(u, Du, u0, uL)` with the weights `λ²`, `1`, `λ`, `λ`. If an element of the transport space is
orthogonal to the core, then `Du` lies in the transport space with derivative `λ² u`, and
`Du + λ u` solves `D f = λ f` with zero outgoing trace. By parity and uniqueness it vanishes, so
`D u = -λ u` with zero incoming trace, and `u` vanishes too.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds.TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : TransportData X Y}

/-! ### Signs, weights and square integrability -/

/-- The sign of `c`, with the value `-1` where `c = 0`. -/
def sgn (T : TransportData X Y) (q : Y × S2) : ℝ := if 0 < T.c q then 1 else -1

theorem abs_mul_sgn (T : TransportData X Y) (q : Y × S2) : |T.c q| * T.sgn q = T.c q := by
  unfold sgn
  split_ifs with h
  · rw [abs_of_pos h, mul_one]
  · rw [abs_of_nonpos (not_lt.1 h)]
    ring

theorem abs_sgn_le (T : TransportData X Y) (q : Y × S2) : |T.sgn q| ≤ 1 := by
  unfold sgn
  split_ifs <;> simp

theorem sgn_mul_sgn (T : TransportData X Y) (q : Y × S2) : T.sgn q * T.sgn q = 1 := by
  unfold sgn
  split_ifs <;> simp

theorem Valid.measurable_sgn (hT : T.Valid) : Measurable T.sgn :=
  Measurable.ite (measurableSet_lt measurable_const hT.measurable_c) measurable_const
    measurable_const

theorem Valid.memLp_sgn_mul (hT : T.Valid) {μ : Measure (Y × S2)} {a : Y × S2 → ℝ}
    (ha : MemLp a 2 μ) : MemLp (fun q => T.sgn q * a q) 2 μ := by
  simpa only [mul_comm] using memLp_two_mul_bdd ha hT.measurable_sgn.aestronglyMeasurable
    (Eventually.of_forall T.abs_sgn_le)

theorem Valid.isFiniteMeasure_F (hT : T.Valid) : IsFiniteMeasure T.F := by
  have := hT.prob_ν
  have := isFiniteMeasure_sphereProb
  unfold F
  infer_instance

theorem Valid.isFiniteMeasure_face (hT : T.Valid) : IsFiniteMeasure T.face := by
  have := hT.isFiniteMeasure_F
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ q, ENNReal.ofReal |T.c q| ∂T.F ≤ ∫⁻ _, 1 ∂T.F := by
        refine lintegral_mono fun q => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hT.c_abs_le q)
    _ < ∞ := by
        rw [lintegral_one]
        exact measure_lt_top _ _

theorem face_ac (T : TransportData X Y) : T.face ≪ T.F := withDensity_absolutelyContinuous _ _

theorem Valid.integral_weight (hT : T.Valid) {w : ℝ} (hw : 0 ≤ w) (h : Y × S2 → ℝ) :
    ∫ q, h q ∂(ENNReal.ofReal w • T.face) = w * ∫ q, |T.c q| * h q ∂T.F := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw, face,
    integral_withDensity_eq_integral_toReal_smul
      (hT.measurable_c.abs.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (abs_nonneg _)]

/-- A face integral with the factor `c` as an integral for the weighted face measure. -/
theorem Valid.flux_eq (hT : T.Valid) {w : ℝ} (hw : 0 ≤ w) (a b : Y × S2 → ℝ) :
    w * ∫ q, T.c q * a q * b q ∂T.F =
      ∫ q, a q * (T.sgn q * b q) ∂(ENNReal.ofReal w • T.face) := by
  rw [hT.integral_weight hw]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change T.c q * a q * b q = |T.c q| * (a q * (T.sgn q * b q))
  linear_combination (-(a q * b q)) * T.abs_mul_sgn q

theorem flux_comm {μ : Measure (Y × S2)} (a b : Y × S2 → ℝ) :
    ∫ q, a q * (T.sgn q * b q) ∂μ = ∫ q, b q * (T.sgn q * a q) ∂μ :=
  integral_congr_ae (Eventually.of_forall fun q => by ring)

/-- Core functions and their traces are square integrable. -/
theorem Valid.core_memLp (hT : T.Valid) {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ}
    (hv : T.Core v Dv v0 vL) :
    MemLp v 2 T.P ∧ MemLp Dv 2 T.P ∧ MemLp v0 2 T.face ∧ MemLp vL 2 T.face := by
  have := hT.isFiniteMeasure_face
  obtain ⟨K, hK, hK'⟩ := hT.core_bounded hv
  obtain ⟨h1, h2⟩ := hT.core_integrable hv
  obtain ⟨-, -, h3, h4⟩ := hT.core_measurable hv
  have hK'' : ∀ᵐ q ∂T.face, |v0 q| ≤ K ∧ |vL q| ≤ K := T.face_ac.ae_le hK'
  exact ⟨memLp_two_of_bdd_integrable h1 (hK.mono fun _ h => h.1),
    memLp_two_of_bdd_integrable h2 (hK.mono fun _ h => h.2),
    MemLp.of_bound (h3.mono_ac T.face_ac) K (hK''.mono fun _ h => h.1),
    MemLp.of_bound (h4.mono_ac T.face_ac) K (hK''.mono fun _ h => h.2)⟩

theorem memLp_weight {w : ℝ} {a : Y × S2 → ℝ} (ha : MemLp a 2 T.face) :
    MemLp a 2 (ENNReal.ofReal w • T.face) :=
  ha.smul_measure ENNReal.ofReal_ne_top

/-! ### The transport space in terms of the weighted face measures -/

theorem W.split {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hT : T.Valid)
    (hu : T.W u Du u0 uL) {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ} (hv : T.Core v Dv v0 vL) :
    ∫ q, u q * Dv q ∂T.P + ∫ q, Du q * v q ∂T.P =
      ∫ q, uL q * (T.sgn q * vL q) ∂(ENNReal.ofReal T.wL • T.face)
        - ∫ q, u0 q * (T.sgn q * v0 q) ∂(ENNReal.ofReal T.w0 • T.face) := by
  obtain ⟨h1, h2, -, -⟩ := hT.core_memLp hv
  rw [← integral_add (hu.memLp.integrable_mul_two h2) (hu.memLp_deriv.integrable_mul_two h1),
    hu.green v Dv v0 vL hv, hT.flux_eq hT.wL_nonneg, hT.flux_eq hT.w0_nonneg]

theorem W.of_split {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hT : T.Valid)
    (h1 : MemLp u 2 T.P) (h2 : MemLp Du 2 T.P) (h3 : MemLp u0 2 T.face) (h4 : MemLp uL 2 T.face)
    (h : ∀ v Dv v0 vL, T.Core v Dv v0 vL →
      ∫ q, u q * Dv q ∂T.P + ∫ q, Du q * v q ∂T.P =
        ∫ q, uL q * (T.sgn q * vL q) ∂(ENNReal.ofReal T.wL • T.face)
          - ∫ q, u0 q * (T.sgn q * v0 q) ∂(ENNReal.ofReal T.w0 • T.face)) :
    T.W u Du u0 uL := by
  refine ⟨h1, h2, h3, h4, fun v Dv v0 vL hv => ?_⟩
  obtain ⟨h5, h6, -, -⟩ := hT.core_memLp hv
  rw [integral_add (h1.integrable_mul_two h6) (h2.integrable_mul_two h5), h v Dv v0 vL hv,
    hT.flux_eq hT.wL_nonneg, hT.flux_eq hT.w0_nonneg]

/-- The transport space only sees functions up to null sets. A trace with weight `0` is free. -/
theorem W.congr {u Du u' Du' : X × S2 → ℝ} {u0 uL u0' uL' : Y × S2 → ℝ} (hT : T.Valid)
    (h : T.W u Du u0 uL) (hu : u =ᵐ[T.P] u') (hDu : Du =ᵐ[T.P] Du')
    (h0' : MemLp u0' 2 T.face) (hL' : MemLp uL' 2 T.face)
    (h0 : u0 =ᵐ[ENNReal.ofReal T.w0 • T.face] u0')
    (hL : uL =ᵐ[ENNReal.ofReal T.wL • T.face] uL') : T.W u' Du' u0' uL' := by
  refine W.of_split hT ((memLp_congr_ae hu).1 h.memLp) ((memLp_congr_ae hDu).1 h.memLp_deriv)
    h0' hL' fun v Dv v0 vL hv => ?_
  have e1 : ∫ q, u' q * Dv q ∂T.P = ∫ q, u q * Dv q ∂T.P :=
    integral_congr_ae (hu.mono fun q hq => by simp only [hq])
  have e2 : ∫ q, Du' q * v q ∂T.P = ∫ q, Du q * v q ∂T.P :=
    integral_congr_ae (hDu.mono fun q hq => by simp only [hq])
  have e3 : ∫ q, uL' q * (T.sgn q * vL q) ∂(ENNReal.ofReal T.wL • T.face) =
      ∫ q, uL q * (T.sgn q * vL q) ∂(ENNReal.ofReal T.wL • T.face) :=
    integral_congr_ae (hL.mono fun q hq => by simp only [hq])
  have e4 : ∫ q, u0' q * (T.sgn q * v0 q) ∂(ENNReal.ofReal T.w0 • T.face) =
      ∫ q, u0 q * (T.sgn q * v0 q) ∂(ENNReal.ofReal T.w0 • T.face) :=
    integral_congr_ae (h0.mono fun q hq => by simp only [hq])
  rw [e1, e2, e3, e4]
  exact h.split hT hv

/-- Core functions belong to the transport space. -/
theorem Valid.W_of_core (hT : T.Valid) {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ}
    (hv : T.Core v Dv v0 vL) : T.W v Dv v0 vL := by
  obtain ⟨h1, h2, h3, h4⟩ := hT.core_memLp hv
  refine ⟨h1, h2, h3, h4, fun w Dw w0 wL hw => ?_⟩
  rw [hT.core_div (hT.core_mul hv hw)]
  simp only [Pi.mul_apply, mul_assoc]

/-- Limits of core functions belong to the transport space. -/
theorem Valid.W_of_strong (hT : T.Valid) {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ}
    (h0 : MemLp u0 2 T.face) (hL : MemLp uL 2 T.face) (hu : T.Strong u Du u0 uL) :
    T.W u Du u0 uL := by
  obtain ⟨v, Dv, v0, vL, hc, h1, h2, h3, h4⟩ := hu
  have hm := fun n => hT.core_memLp (hc n)
  have hu := memLp_of_tendsto_eLpNorm (fun n => (hm n).1) h1
  have hDu := memLp_of_tendsto_eLpNorm (fun n => (hm n).2.1) h2
  refine W.of_split hT hu hDu h0 hL fun w Dw w0 wL hw => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hT.core_memLp hw
  have l1 := (tendsto_integral_mul_const hu g2 (fun n => (hm n).1) h1).add
    (tendsto_integral_mul_const hDu g1 (fun n => (hm n).2.1) h2)
  have l2 := (tendsto_integral_mul_const (memLp_weight hL) (hT.memLp_sgn_mul (memLp_weight g4))
    (fun n => memLp_weight (hm n).2.2.2) h4).sub
    (tendsto_integral_mul_const (memLp_weight h0) (hT.memLp_sgn_mul (memLp_weight g3))
      (fun n => memLp_weight (hm n).2.2.1) h3)
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  exact ((hT.W_of_core (hc n)).split hT hw).symm

theorem W.add {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ}
    (hT : T.Valid) (hu : T.W u Du u0 uL) (hv : T.W v Dv v0 vL) :
    T.W (u + v) (Du + Dv) (u0 + v0) (uL + vL) := by
  refine W.of_split hT (hu.memLp.add hv.memLp) (hu.memLp_deriv.add hv.memLp_deriv)
    (hu.memLp_trace0.add hv.memLp_trace0) (hu.memLp_traceL.add hv.memLp_traceL)
    fun w Dw w0 wL hw => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hT.core_memLp hw
  have h1 := hu.split hT hw
  have h2 := hv.split hT hw
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (hu.memLp.integrable_mul_two g2) (hv.memLp.integrable_mul_two g2),
    integral_add (hu.memLp_deriv.integrable_mul_two g1) (hv.memLp_deriv.integrable_mul_two g1),
    integral_add
      ((memLp_weight hu.memLp_traceL).integrable_mul_two (hT.memLp_sgn_mul (memLp_weight g4)))
      ((memLp_weight hv.memLp_traceL).integrable_mul_two (hT.memLp_sgn_mul (memLp_weight g4))),
    integral_add
      ((memLp_weight hu.memLp_trace0).integrable_mul_two (hT.memLp_sgn_mul (memLp_weight g3)))
      ((memLp_weight hv.memLp_trace0).integrable_mul_two (hT.memLp_sgn_mul (memLp_weight g3)))]
  linarith

theorem W.smul {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hT : T.Valid) (a : ℝ)
    (hu : T.W u Du u0 uL) : T.W (a • u) (a • Du) (a • u0) (a • uL) := by
  refine W.of_split hT (hu.memLp.const_smul a) (hu.memLp_deriv.const_smul a)
    (hu.memLp_trace0.const_smul a) (hu.memLp_traceL.const_smul a) fun w Dw w0 wL hw => ?_
  have h1 := hu.split hT hw
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  linear_combination a * h1

/-! ### Parity -/

theorem Valid.flip_P (hT : T.Valid) :
    MeasurePreserving (fun q : X × S2 => (q.1, -q.2)) T.P T.P := by
  have := hT.sFinite_m
  exact measurePreserving_flip T.m

theorem Valid.flip_F (hT : T.Valid) :
    MeasurePreserving (fun q : Y × S2 => (q.1, -q.2)) T.F T.F := by
  have := hT.prob_ν
  exact measurePreserving_flip T.ν

theorem Valid.flip_face (hT : T.Valid) :
    MeasurePreserving (fun q : Y × S2 => (q.1, -q.2)) T.face T.face := by
  have hF := hT.flip_F
  refine ⟨hF.measurable, ?_⟩
  ext s hs
  have hd : Measurable fun q => ENNReal.ofReal |T.c q| := hT.measurable_c.abs.ennreal_ofReal
  rw [Measure.map_apply hF.measurable hs, face, withDensity_apply _ hs,
    withDensity_apply _ (hF.measurable hs), ← hF.setLIntegral_comp_preimage hs hd]
  simp only [hT.c_neg, abs_neg]

theorem parity_parity {Z : Type*} (f : Z × S2 → ℝ) (q : Z × S2) :
    RadiativeBounds.parity f (q.1, -q.2) = f q := by
  simp [RadiativeBounds.parity]

theorem integral_parity_mul {Z : Type*} [MeasurableSpace Z] {μ : Measure (Z × S2)}
    (hμ : MeasurePreserving (fun q : Z × S2 => (q.1, -q.2)) μ μ) (f g : Z × S2 → ℝ) :
    ∫ q, RadiativeBounds.parity f q * g q ∂μ = ∫ q, f q * RadiativeBounds.parity g q ∂μ := by
  have hemb : MeasurableEmbedding (fun q : Z × S2 => (q.1, -q.2)) :=
    (MeasurableEquiv.mk (Equiv.mk (fun q : Z × S2 => (q.1, -q.2)) (fun q => (q.1, -q.2))
      (fun q => by simp) (fun q => by simp)) hμ.measurable hμ.measurable).measurableEmbedding
  rw [← hμ.integral_comp hemb]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp [RadiativeBounds.parity]

theorem W.parity {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hT : T.Valid)
    (hu : T.W u Du u0 uL) :
    T.W (parity u) (fun q => -RadiativeBounds.parity Du q) (RadiativeBounds.parity u0)
      (RadiativeBounds.parity uL) := by
  refine ⟨hu.memLp.comp_measurePreserving hT.flip_P,
    (hu.memLp_deriv.comp_measurePreserving hT.flip_P).neg,
    hu.memLp_trace0.comp_measurePreserving hT.flip_face,
    hu.memLp_traceL.comp_measurePreserving hT.flip_face, fun v Dv v0 vL hv => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hT.core_memLp hv
  have key := hu.green _ _ _ _ (hT.core_parity hv)
  have hc : ∀ a b : Y × S2 → ℝ, ∫ q, T.c q * RadiativeBounds.parity a q * b q ∂T.F =
      -∫ q, T.c q * a q * RadiativeBounds.parity b q ∂T.F := by
    intro a b
    have h := integral_parity_mul hT.flip_F a (fun q => T.c q * b q)
    rw [← integral_neg]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
      (h.trans (integral_congr_ae (Eventually.of_forall fun q => ?_)))
    · ring
    · simp only [RadiativeBounds.parity, hT.c_neg]
      ring
  have hP : ∫ q, (RadiativeBounds.parity u q * Dv q + -RadiativeBounds.parity Du q * v q) ∂T.P =
      -∫ q, (u q * -RadiativeBounds.parity Dv q + Du q * RadiativeBounds.parity v q) ∂T.P := by
    have h := hT.flip_P
    have h3 := integral_parity_mul h (fun _ => 1)
      (fun q => u (q.1, -q.2) * Dv q - Du (q.1, -q.2) * v q)
    rw [← integral_neg]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
      (h3.trans (integral_congr_ae (Eventually.of_forall fun q => ?_)))
    · simp only [RadiativeBounds.parity]
      ring
    · simp only [RadiativeBounds.parity, neg_neg]
      ring
  rw [hP, key, hc, hc]
  ring

/-! ### Elements orthogonal to the core -/

/-- An element of the transport space that is orthogonal to the core, with the weights
`λ²`, `1`, `λ`, `λ`, vanishes. -/
theorem Valid.eq_zero_of_orthogonal (hT : T.Valid) {lam : ℝ} (hlam : 0 < lam)
    (huniq : ∀ u u0 uL, T.W u (fun q => -lam * u q) u0 uL →
      (∀ᵐ q ∂T.F, 0 < T.c q → u0 q = 0) → (∀ᵐ q ∂T.F, T.c q < 0 → uL q = 0) → u =ᵐ[T.P] 0)
    {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hu : T.W u Du u0 uL)
    (horth : ∀ v Dv v0 vL, T.Core v Dv v0 vL →
      lam ^ 2 * ∫ q, u q * v q ∂T.P + ∫ q, Du q * Dv q ∂T.P
        + lam * ∫ q, u0 q * v0 q ∂(ENNReal.ofReal T.w0 • T.face)
        + lam * ∫ q, uL q * vL q ∂(ENNReal.ofReal T.wL • T.face) = 0) :
    u =ᵐ[T.P] 0 ∧ Du =ᵐ[T.P] 0 ∧ u0 =ᵐ[ENNReal.ofReal T.w0 • T.face] 0 ∧
      uL =ᵐ[ENNReal.ofReal T.wL • T.face] 0 := by
  -- `Du` lies in the transport space, with derivative `λ² u`
  have hD : T.W Du (fun q => lam ^ 2 * u q) (fun q => lam * (T.sgn q * u0 q))
      (fun q => -lam * (T.sgn q * uL q)) := by
    refine W.of_split hT hu.memLp_deriv (hu.memLp.const_mul _)
      ((hT.memLp_sgn_mul hu.memLp_trace0).const_mul _)
      ((hT.memLp_sgn_mul hu.memLp_traceL).const_mul _) fun v Dv v0 vL hv => ?_
    have hs : ∀ (k : ℝ) (a b : Y × S2 → ℝ) (μ : Measure (Y × S2)),
        ∫ q, k * (T.sgn q * a q) * (T.sgn q * b q) ∂μ = k * ∫ q, a q * b q ∂μ := by
      intro k a b μ
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      linear_combination (k * a q * b q) * T.sgn_mul_sgn q
    rw [hs, hs]
    simp only [mul_assoc, integral_const_mul]
    linear_combination horth v Dv v0 vL hv
  -- `f = Du + λ u` solves `D f = λ f` with zero outgoing trace
  have hF := hD.add hT (hu.smul hT lam)
  have hPF := hF.parity hT
  have hf0 : RadiativeBounds.parity (Du + lam • u) =ᵐ[T.P] 0 := by
    have hfun : (fun q => -RadiativeBounds.parity ((fun q => lam ^ 2 * u q) + lam • Du) q) =
        fun q => -lam * RadiativeBounds.parity (Du + lam • u) q := by
      funext q
      simp only [RadiativeBounds.parity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun] at hPF
    refine huniq _ _ _ hPF (Eventually.of_forall fun q hq => ?_)
      (Eventually.of_forall fun q hq => ?_)
    · have h1 : ¬ 0 < T.c (q.1, -q.2) := by
        rw [hT.c_neg]
        linarith
      simp only [RadiativeBounds.parity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sgn,
        ite_eq_right h1]
      ring
    · have h1 : 0 < T.c (q.1, -q.2) := by
        rw [hT.c_neg]
        linarith
      simp only [RadiativeBounds.parity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sgn,
        ite_eq_left h1]
      ring
  have hf : Du + lam • u =ᵐ[T.P] 0 := by
    filter_upwards [hT.flip_P.quasiMeasurePreserving.ae hf0] with q hq
    rw [parity_parity] at hq
    exact hq
  have hDu : Du =ᵐ[T.P] fun q => -lam * u q := by
    filter_upwards [hf] with q hq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
    linarith
  -- so its traces vanish, which means that the incoming traces of `u` vanish
  obtain ⟨ht0, htL⟩ := hT.trace_unique _ _ (hF.congr hT hf
    (by
      filter_upwards [hf] with q hq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq ⊢
      linear_combination lam * hq) hF.memLp_trace0 hF.memLp_traceL ae_eq_rfl ae_eq_rfl)
  have hs0 : MeasurableSet {q | T.c q ≤ 0} := measurableSet_le hT.measurable_c measurable_const
  have hsL : MeasurableSet {q | 0 ≤ T.c q} := measurableSet_le measurable_const hT.measurable_c
  have hW : T.W u (fun q => -lam * u q) ({q | T.c q ≤ 0}.indicator u0)
      ({q | 0 ≤ T.c q}.indicator uL) := by
    refine hu.congr hT ae_eq_rfl hDu (hu.memLp_trace0.indicator hs0.nullMeasurableSet)
      (hu.memLp_traceL.indicator hsL.nullMeasurableSet) ?_ ?_
    · filter_upwards [ht0] with q hq
      by_cases h : T.c q ≤ 0
      · rw [indicator_of_mem (show q ∈ {q | T.c q ≤ 0} from h)]
      · rw [indicator_of_notMem (show q ∉ {q | T.c q ≤ 0} from h)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sgn,
          ite_eq_left (not_le.1 h)] at hq
        have h2 : lam * u0 q = 0 := by linarith
        exact (mul_eq_zero.1 h2).resolve_left hlam.ne'
    · filter_upwards [htL] with q hq
      by_cases h : 0 ≤ T.c q
      · rw [indicator_of_mem (show q ∈ {q | 0 ≤ T.c q} from h)]
      · rw [indicator_of_notMem (show q ∉ {q | 0 ≤ T.c q} from h)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sgn,
          ite_eq_right (fun h' => h (le_of_lt h'))] at hq
        have h2 : lam * uL q = 0 := by linarith
        exact (mul_eq_zero.1 h2).resolve_left hlam.ne'
  have hu0 : u =ᵐ[T.P] 0 := huniq _ _ _ hW
    (Eventually.of_forall fun q hq => indicator_of_notMem (fun h => absurd hq (not_lt.2 h)) _)
    (Eventually.of_forall fun q hq => indicator_of_notMem (fun h => absurd hq (not_lt.2 h)) _)
  have hDu0 : Du =ᵐ[T.P] 0 := by
    filter_upwards [hDu, hu0] with q h1 h2
    rw [h1, h2]
    simp
  obtain ⟨h3, h4⟩ := hT.trace_unique _ _
    (hu.congr hT hu0 hDu0 hu.memLp_trace0 hu.memLp_traceL ae_eq_rfl ae_eq_rfl)
  exact ⟨hu0, hDu0, h3, h4⟩

/-! ### The projection theorem -/

/-- The Hilbert space of quadruples `(u, Du, u0, uL)`. -/
abbrev GraphSpace (T : TransportData X Y) : Type _ :=
  WithLp 2 (WithLp 2 (Lp ℝ 2 T.P × Lp ℝ 2 T.P) ×
    WithLp 2 (Lp ℝ 2 (ENNReal.ofReal T.w0 • T.face) × Lp ℝ 2 (ENNReal.ofReal T.wL • T.face)))

/-- `e` is the point `(a² u, Du, a u0, a uL)`. -/
structure IsRep (T : TransportData X Y) (a : ℝ) (e : T.GraphSpace) (u Du : X × S2 → ℝ)
    (u0 uL : Y × S2 → ℝ) : Prop where
  fst : e.fst.fst =ᵐ[T.P] fun q => a ^ 2 * u q
  deriv : e.fst.snd =ᵐ[T.P] fun q => 1 * Du q
  trace0 : e.snd.fst =ᵐ[ENNReal.ofReal T.w0 • T.face] fun q => a * u0 q
  traceL : e.snd.snd =ᵐ[ENNReal.ofReal T.wL • T.face] fun q => a * uL q

theorem exists_isRep (a : ℝ) {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (h1 : MemLp u 2 T.P)
    (h2 : MemLp Du 2 T.P) (h3 : MemLp u0 2 T.face) (h4 : MemLp uL 2 T.face) :
    ∃ e, T.IsRep a e u Du u0 uL :=
  ⟨WithLp.toLp 2 (WithLp.toLp 2 ((h1.const_mul (a ^ 2)).toLp _, (h2.const_mul 1).toLp _),
    WithLp.toLp 2 (((memLp_weight h3).const_mul a).toLp _,
      ((memLp_weight h4).const_mul a).toLp _)),
    (h1.const_mul (a ^ 2)).coeFn_toLp, (h2.const_mul 1).coeFn_toLp,
    ((memLp_weight h3).const_mul a).coeFn_toLp, ((memLp_weight h4).const_mul a).coeFn_toLp⟩

theorem IsRep.add {a : ℝ} {e e' : T.GraphSpace} {u Du v Dv : X × S2 → ℝ}
    {u0 uL v0 vL : Y × S2 → ℝ} (h : T.IsRep a e u Du u0 uL) (h' : T.IsRep a e' v Dv v0 vL) :
    T.IsRep a (e + e') (u + v) (Du + Dv) (u0 + v0) (uL + vL) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add e.fst.fst e'.fst.fst, h.fst, h'.fst] with q h1 h2 h3
    refine h1.trans ?_
    simp only [Pi.add_apply, h2, h3]
    ring
  · filter_upwards [Lp.coeFn_add e.fst.snd e'.fst.snd, h.deriv, h'.deriv] with q h1 h2 h3
    refine h1.trans ?_
    simp only [Pi.add_apply, h2, h3]
    ring
  · filter_upwards [Lp.coeFn_add e.snd.fst e'.snd.fst, h.trace0, h'.trace0] with q h1 h2 h3
    refine h1.trans ?_
    simp only [Pi.add_apply, h2, h3]
    ring
  · filter_upwards [Lp.coeFn_add e.snd.snd e'.snd.snd, h.traceL, h'.traceL] with q h1 h2 h3
    refine h1.trans ?_
    simp only [Pi.add_apply, h2, h3]
    ring

theorem IsRep.smul {a : ℝ} {e : T.GraphSpace} {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (b : ℝ)
    (h : T.IsRep a e u Du u0 uL) : T.IsRep a (b • e) (b • u) (b • Du) (b • u0) (b • uL) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul b e.fst.fst, h.fst] with q h1 h2
    refine h1.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, h2]
    ring
  · filter_upwards [Lp.coeFn_smul b e.fst.snd, h.deriv] with q h1 h2
    refine h1.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, h2]
    ring
  · filter_upwards [Lp.coeFn_smul b e.snd.fst, h.trace0] with q h1 h2
    refine h1.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, h2]
    ring
  · filter_upwards [Lp.coeFn_smul b e.snd.snd, h.traceL] with q h1 h2
    refine h1.trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, h2]
    ring

theorem inner_eq_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : Lp ℝ 2 μ}
    {f' g' : α → ℝ} {a b : ℝ} (hf : f =ᵐ[μ] fun x => a * f' x) (hg : g =ᵐ[μ] fun x => b * g' x) :
    ⟪f, g⟫ = a * b * ∫ x, f' x * g' x ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]
  simp
  ring

theorem IsRep.inner_eq {a : ℝ} {e e' : T.GraphSpace} {u Du v Dv : X × S2 → ℝ}
    {u0 uL v0 vL : Y × S2 → ℝ} (h : T.IsRep a e u Du u0 uL) (h' : T.IsRep a e' v Dv v0 vL) :
    ⟪e, e'⟫ = (a ^ 2) ^ 2 * ∫ q, u q * v q ∂T.P + ∫ q, Du q * Dv q ∂T.P
        + a ^ 2 * ∫ q, u0 q * v0 q ∂(ENNReal.ofReal T.w0 • T.face)
        + a ^ 2 * ∫ q, uL q * vL q ∂(ENNReal.ofReal T.wL • T.face) := by
  have h1 := inner_eq_of_ae h.fst h'.fst
  have h2 := inner_eq_of_ae h.deriv h'.deriv
  have h3 := inner_eq_of_ae h.trace0 h'.trace0
  have h4 := inner_eq_of_ae h.traceL h'.traceL
  have h5 : ⟪e, e'⟫ = (⟪e.fst.fst, e'.fst.fst⟫ + ⟪e.fst.snd, e'.fst.snd⟫) +
      (⟪e.snd.fst, e'.snd.fst⟫ + ⟪e.snd.snd, e'.snd.snd⟫) := rfl
  rw [h5, h1, h2, h3, h4]
  ring

/-- The core as a subspace of the Hilbert space of quadruples. -/
def coreGraph (hT : T.Valid) (a : ℝ) : Submodule ℝ T.GraphSpace where
  carrier := {e | ∃ v Dv v0 vL, T.Core v Dv v0 vL ∧ T.IsRep a e v Dv v0 vL}
  add_mem' := by
    rintro e e' ⟨v, Dv, v0, vL, hv, h⟩ ⟨w, Dw, w0, wL, hw, h'⟩
    exact ⟨_, _, _, _, hT.core_add hv hw, h.add h'⟩
  zero_mem' := by
    obtain ⟨h1, h2, h3, h4⟩ := hT.core_memLp hT.core_zero
    obtain ⟨e, he⟩ := exists_isRep a h1 h2 h3 h4
    have h5 := he.smul 0
    rw [zero_smul] at h5
    exact ⟨_, _, _, _, hT.core_smul 0 hT.core_zero, h5⟩
  smul_mem' := by
    rintro b e ⟨v, Dv, v0, vL, hv, h⟩
    exact ⟨_, _, _, _, hT.core_smul b hv, h.smul b⟩

theorem tendsto_of_scaled {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℝ} (hk : k ≠ 0)
    {F : ℕ → Lp ℝ 2 μ} {F' : Lp ℝ 2 μ} {f : ℕ → α → ℝ} {f' : α → ℝ}
    (h : Tendsto F atTop (𝓝 F')) (hF : ∀ n, F n =ᵐ[μ] fun x => k * f n x)
    (hF' : F' =ᵐ[μ] fun x => k * f' x) :
    Tendsto (fun n => eLpNorm (f n - f') 2 μ) atTop (𝓝 0) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h
  have h2 := ENNReal.Tendsto.const_mul (a := ‖k⁻¹‖ₑ) h1 (Or.inr eNorm_ne_top)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  rw [← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hF n, hF'] with x h3 h4
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h3, h4]
  field_simp

theorem Valid.strong_of_mem_closure (hT : T.Valid) {a : ℝ} (ha : 0 < a) {e : T.GraphSpace}
    (he : e ∈ (coreGraph hT a).topologicalClosure) {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ}
    (h : T.IsRep a e u Du u0 uL) : T.Strong u Du u0 uL := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at he
  obtain ⟨s, hs, hlim⟩ := he
  choose v Dv v0 vL hc hr using hs
  have l1 : Tendsto (fun n => (s n).fst) atTop (𝓝 e.fst) :=
    ((WithLp.continuous_fst _ _ _).tendsto e).comp hlim
  have l2 : Tendsto (fun n => (s n).snd) atTop (𝓝 e.snd) :=
    ((WithLp.continuous_snd _ _ _).tendsto e).comp hlim
  refine ⟨v, Dv, v0, vL, hc, ?_, ?_, ?_, ?_⟩
  · exact tendsto_of_scaled (pow_ne_zero 2 ha.ne')
      (((WithLp.continuous_fst _ _ _).tendsto e.fst).comp l1) (fun n => (hr n).fst) h.fst
  · exact tendsto_of_scaled one_ne_zero
      (((WithLp.continuous_snd _ _ _).tendsto e.fst).comp l1) (fun n => (hr n).deriv) h.deriv
  · exact tendsto_of_scaled ha.ne'
      (((WithLp.continuous_fst _ _ _).tendsto e.snd).comp l2) (fun n => (hr n).trace0) h.trace0
  · exact tendsto_of_scaled ha.ne'
      (((WithLp.continuous_snd _ _ _).tendsto e.snd).comp l2) (fun n => (hr n).traceL) h.traceL

theorem exists_face_rep {w : ℝ} {f : Y × S2 → ℝ} (hf : MemLp f 2 (ENNReal.ofReal w • T.face)) :
    ∃ g, MemLp g 2 T.face ∧ f =ᵐ[ENNReal.ofReal w • T.face] g := by
  by_cases h : ENNReal.ofReal w = 0
  · refine ⟨fun _ => 0, MemLp.zero', ?_⟩
    rw [h, zero_smul, EventuallyEq, ae_zero]
    exact eventually_bot
  · refine ⟨f, ?_, ae_eq_rfl⟩
    have h2 := hf.smul_measure (ENNReal.inv_ne_top.2 h)
    rwa [smul_smul, ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top, one_smul] at h2

theorem Valid.exists_W_of_mem_closure (hT : T.Valid) {a : ℝ} (ha : 0 < a) {e : T.GraphSpace}
    (he : e ∈ (coreGraph hT a).topologicalClosure) :
    ∃ u Du u0 uL, T.W u Du u0 uL ∧ T.IsRep a e u Du u0 uL := by
  obtain ⟨g0, h0, h0'⟩ := exists_face_rep (Lp.memLp e.snd.fst)
  obtain ⟨gL, hL, hL'⟩ := exists_face_rep (Lp.memLp e.snd.snd)
  have hr : T.IsRep a e (fun q => (a ^ 2)⁻¹ * e.fst.fst q) (fun q => e.fst.snd q)
      (fun q => a⁻¹ * g0 q) (fun q => a⁻¹ * gL q) := by
    refine ⟨Eventually.of_forall fun q => ?_, Eventually.of_forall fun q => ?_, ?_, ?_⟩
    · field_simp
    · simp
    · filter_upwards [h0'] with q hq
      rw [hq]
      field_simp
    · filter_upwards [hL'] with q hq
      rw [hq]
      field_simp
  exact ⟨_, _, _, _, hT.W_of_strong (h0.const_mul _) (hL.const_mul _)
    (hT.strong_of_mem_closure ha he hr), hr⟩

/-- Every element of the transport space is a limit of core functions. -/
theorem Valid.strong_of_W (hT : T.Valid) {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ}
    (hu : T.W u Du u0 uL) : T.Strong u Du u0 uL := by
  obtain ⟨lam, hlam, huniq⟩ := hT.unique
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = lam :=
    ⟨√lam, Real.sqrt_pos.2 hlam, Real.sq_sqrt hlam.le⟩
  obtain ⟨e, he⟩ := exists_isRep a hu.memLp hu.memLp_deriv hu.memLp_trace0 hu.memLp_traceL
  have : CompleteSpace (coreGraph hT a).topologicalClosure :=
    (coreGraph hT a).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨k, hk, d, hd, hkd⟩ :=
    (coreGraph hT a).topologicalClosure.exists_add_mem_mem_orthogonal e
  obtain ⟨w, Dw, w0, wL, hw, hwr⟩ := hT.exists_W_of_mem_closure ha hk
  have hdW := hu.add hT (hw.smul hT (-1))
  have hdr := he.add (hwr.smul (-1))
  have hd' : e + (-1 : ℝ) • k = d := by
    rw [hkd]
    module
  rw [hd'] at hdr
  obtain ⟨z1, z2, z3, z4⟩ := hT.eq_zero_of_orthogonal hlam huniq hdW fun v Dv v0 vL hv => by
    obtain ⟨g1, g2, g3, g4⟩ := hT.core_memLp hv
    obtain ⟨s, hs⟩ := exists_isRep a g1 g2 g3 g4
    rw [← hdr.inner_eq hs]
    exact Submodule.inner_left_of_mem_orthogonal
      ((coreGraph hT a).le_topologicalClosure ⟨v, Dv, v0, vL, hv, hs⟩) hd
  have hd0 : d = 0 := by
    have hz : ∀ {f : X × S2 → ℝ}, f =ᵐ[T.P] 0 → ∫ q, f q * f q ∂T.P = 0 := fun hf =>
      integral_eq_zero_of_ae (hf.mono fun q hq => by simp only [hq, Pi.zero_apply, mul_zero])
    have hz' : ∀ {μ : Measure (Y × S2)} {f : Y × S2 → ℝ}, f =ᵐ[μ] 0 →
        ∫ q, f q * f q ∂μ = 0 := fun hf =>
      integral_eq_zero_of_ae (hf.mono fun q hq => by simp only [hq, Pi.zero_apply, mul_zero])
    rw [← inner_self_eq_zero (𝕜 := ℝ), hdr.inner_eq hdr, hz z1, hz z2,
      hz' z3, hz' z4]
    simp
  rw [hd0, add_zero] at hkd
  rw [← hkd] at hk
  exact hT.strong_of_mem_closure ha hk he

/-! ### Green's identity and the chain rule -/

/-- Green's identity for two elements of the transport space. -/
theorem Valid.green (hT : T.Valid) {f Df : X × S2 → ℝ} {f0 fL : Y × S2 → ℝ}
    {g Dg : X × S2 → ℝ} {g0 gL : Y × S2 → ℝ} (hf : T.W f Df f0 fL) (hg : T.W g Dg g0 gL) :
    ∫ q, (f q * Dg q + Df q * g q) ∂T.P =
      T.wL * (∫ q, T.c q * fL q * gL q ∂T.F) - T.w0 * ∫ q, T.c q * f0 q * g0 q ∂T.F := by
  obtain ⟨v, Dv, v0, vL, hc, h1, h2, h3, h4⟩ := hT.strong_of_W hf
  have hm := fun n => hT.core_memLp (hc n)
  rw [integral_add (hf.memLp.integrable_mul_two hg.memLp_deriv)
    (hf.memLp_deriv.integrable_mul_two hg.memLp), hT.flux_eq hT.wL_nonneg, hT.flux_eq hT.w0_nonneg]
  have l1 := (tendsto_integral_mul_const hf.memLp hg.memLp_deriv (fun n => (hm n).1) h1).add
    (tendsto_integral_mul_const hf.memLp_deriv hg.memLp (fun n => (hm n).2.1) h2)
  have l2 := (tendsto_integral_mul_const (memLp_weight hf.memLp_traceL)
    (hT.memLp_sgn_mul (memLp_weight hg.memLp_traceL))
    (fun n => memLp_weight (hm n).2.2.2) h4).sub
    (tendsto_integral_mul_const (memLp_weight hf.memLp_trace0)
      (hT.memLp_sgn_mul (memLp_weight hg.memLp_trace0))
      (fun n => memLp_weight (hm n).2.2.1) h3)
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  rw [flux_comm (vL n), flux_comm (v0 n), ← hg.split hT (hc n), add_comm]
  congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun q => mul_comm _ _)

/-- The chain rule, tested against a core function: for `G ∈ C¹` with Lipschitz derivative,
`D (G ∘ u) = G'(u) Du`. -/
theorem Valid.renorm (hT : T.Valid) (hm : IsFiniteMeasure T.m) {u Du : X × S2 → ℝ}
    {u0 uL : Y × S2 → ℝ} (hu : T.W u Du u0 uL) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {C : NNReal} (hG' : LipschitzWith C (deriv G)) {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ}
    (hv : T.Core v Dv v0 vL) :
    ∫ q, (G (u q) * Dv q + deriv G (u q) * Du q * v q) ∂T.P =
      T.wL * (∫ q, T.c q * G (uL q) * vL q ∂T.F)
        - T.w0 * ∫ q, T.c q * G (u0 q) * v0 q ∂T.F := by
  have := isFiniteMeasure_sphereProb
  have hPfin : IsFiniteMeasure T.P := by
    unfold P
    infer_instance
  have hfin := hT.isFiniteMeasure_face
  have hw0fin : IsFiniteMeasure (ENNReal.ofReal T.w0 • T.face) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hwLfin : IsFiniteMeasure (ENNReal.ofReal T.wL • T.face) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  -- compositions of core functions with `G` are core functions
  have hcomp : ∀ {w Dw : X × S2 → ℝ} {w0 wL : Y × S2 → ℝ}, T.Core w Dw w0 wL →
      T.Core (fun q => G (w q)) (fun q => deriv G (w q) * Dw q) (fun q => G (w0 q))
        (fun q => G (wL q)) := by
    intro w Dw w0 wL hw
    have h1 := hT.core_add (hT.core_comp (fun x => G x - G 0) (hG.sub contDiff_const)
      (sub_self _) hw) (hT.core_smul (G 0) (hT.core_one hm))
    convert h1 using 1 <;> funext q <;> simp
  obtain ⟨w, Dw, w0, wL, hc, h1, h2, h3, h4⟩ := hT.strong_of_W hu
  have hmem := fun n => hT.core_memLp (hc n)
  obtain ⟨g1, g2, g3, g4⟩ := hT.core_memLp hv
  obtain ⟨K, hK, hK'⟩ := hT.core_bounded hv
  have hKf : ∀ᵐ q ∂T.face, |v0 q| ≤ K ∧ |vL q| ≤ K := T.face_ac.ae_le hK'
  have hsb : ∀ {q : Y × S2} {x : ℝ}, |x| ≤ K → |T.sgn q * x| ≤ K := by
    intro q x hx
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (T.abs_sgn_le q)).trans hx
  -- the products `Dw v` converge in `L²`
  have hDv : MemLp (fun q => Du q * v q) 2 T.P :=
    memLp_two_mul_bdd hu.memLp_deriv g1.aestronglyMeasurable (hK.mono fun _ h => h.1)
  have hDvn : ∀ n, MemLp (fun q => Dw n q * v q) 2 T.P := fun n =>
    memLp_two_mul_bdd (hmem n).2.1 g1.aestronglyMeasurable (hK.mono fun _ h => h.1)
  have hDlim : Tendsto (fun n => eLpNorm ((fun q => Dw n q * v q) - fun q => Du q * v q) 2 T.P)
      atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le_mul (Real.toNNReal K)
      (fun n => ((hDvn n).sub hDv).aestronglyMeasurable) (fun n => ?_) h2
    filter_upwards [hK] with q hq
    rw [Real.coe_toNNReal K ((abs_nonneg _).trans hq.1), Pi.sub_apply, ← sub_mul, abs_mul,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hq.1 (abs_nonneg _)
  have l1 := (tendsto_integral_comp_mul hG hG' hu.memLp (fun n => (hmem n).1) h1
    g2.aestronglyMeasurable (hK.mono fun _ h => h.2)).add
    (tendsto_integral_mul (memLp_deriv_comp hG' hu.memLp) hDv
      (fun n => memLp_deriv_comp hG' (hmem n).1) hDvn
      (tendsto_deriv_comp hG' hu.memLp (fun n => (hmem n).1) h1) hDlim)
  have l2 := (tendsto_integral_comp_mul hG hG' (memLp_weight hu.memLp_traceL)
    (fun n => memLp_weight (hmem n).2.2.2) h4
    (hT.memLp_sgn_mul (memLp_weight g4)).aestronglyMeasurable
    (Measure.ae_smul_measure (hKf.mono fun _ h => hsb h.2) _)).sub
    (tendsto_integral_comp_mul hG hG' (memLp_weight hu.memLp_trace0)
      (fun n => memLp_weight (hmem n).2.2.1) h3
      (hT.memLp_sgn_mul (memLp_weight g3)).aestronglyMeasurable
      (Measure.ae_smul_measure (hKf.mono fun _ h => hsb h.1) _))
  have hsplit : ∀ {f : X × S2 → ℝ} {g : X × S2 → ℝ}, MemLp f 2 T.P →
      MemLp (fun q => g q * v q) 2 T.P →
      ∫ q, (G (f q) * Dv q + deriv G (f q) * g q * v q) ∂T.P =
        ∫ q, G (f q) * Dv q ∂T.P + ∫ q, deriv G (f q) * (g q * v q) ∂T.P := by
    intro f g hf hg
    simp only [mul_assoc]
    exact integral_add ((integrable_comp hG hG' hf).mul_bdd (c := K) g2.aestronglyMeasurable
      (hK.mono fun _ h => h.2)) ((memLp_deriv_comp hG' hf).integrable_mul_two hg)
  rw [hsplit hu.memLp hDv, hT.flux_eq hT.wL_nonneg (fun q => G (uL q)),
    hT.flux_eq hT.w0_nonneg (fun q => G (u0 q))]
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  have h5 := (hT.W_of_core (hcomp (hc n))).green _ _ _ _ hv
  rw [hsplit (hmem n).1 (hDvn n), hT.flux_eq hT.wL_nonneg (fun q => G (wL n q)),
    hT.flux_eq hT.w0_nonneg (fun q => G (w0 n q))] at h5
  exact h5.symm

end RadiativeBounds.TransportData
