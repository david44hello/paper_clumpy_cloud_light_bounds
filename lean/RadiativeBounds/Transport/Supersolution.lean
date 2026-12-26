-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.PrimalDual

/-!
# Positivity for arbitrary non-negative incoming data and a non-negative source

If `D u + K u ≥ 0` and the incoming traces are non-negative, then the outgoing traces are
non-negative, and so is `u`, when absorption is bounded below or some core function increases
along almost every ray.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds.TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : TransportData X Y}

/-- The collision energy controls the `L²` norm, when the absorption is bounded below. -/
theorem Valid.absorbing_energy (hT : T.Valid) (M : Medium X) {κ : ℝ} (hM : ∀ x, κ ≤ M.χa x)
    {f : X × S2 → ℝ} (hf : MemLp f 2 T.P) : κ * ∫ q, f q ^ 2 ∂T.P ≤ T.energy M f := by
  have := hT.sFinite_m
  refine le_trans ?_ (M.integral_χa_sq_le_collision (m := T.m) hf)
  obtain ⟨C, hC⟩ := M.χ_bounded
  have hχam : Measurable M.χa := (measurable_const.sub M.measurable_ω₀).mul M.measurable_χ
  have h1 : MemLp (fun q => M.χa q.1 * f q) 2 T.P := by
    refine Medium.memLp_fst_mul hχam (C := C) (fun x => ?_) hf
    rw [abs_of_nonneg (M.χa_nonneg x)]
    exact (mul_le_of_le_one_left (M.χ_nonneg x) (by linarith [(M.ω₀_mem x).1])).trans (hC x)
  have h2 : Integrable (fun q => M.χa q.1 * f q ^ 2) T.P := by
    refine (h1.integrable_mul hf).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.mul_apply]
    ring
  rw [← integral_const_mul]
  exact integral_mono (hf.integrable_sq.const_mul κ) h2
    fun q => mul_le_mul_of_nonneg_right (hM q.1) (sq_nonneg _)

/-- The negative part of a supersolution has no collision energy and no outgoing trace, and
`D u = 0` almost everywhere on `{u < 0}`. -/
theorem W.negative_part (hT : T.Valid) (hm : IsFiniteMeasure T.m) (M : Medium X)
    {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hW : T.W u Du u0 uL)
    (hs : ∀ᵐ q ∂T.P, 0 ≤ Du q + M.collision u q)
    (h0 : ∀ᵐ q ∂T.F, 0 < T.c q → 0 ≤ u0 q) (hL : ∀ᵐ q ∂T.F, T.c q < 0 → 0 ≤ uL q) :
    T.w0 * ∫ q, max (-T.c q) 0 * negSq (u0 q) ∂T.F = 0 ∧
      T.wL * ∫ q, max (T.c q) 0 * negSq (uL q) ∂T.F = 0 ∧
      T.energy M (fun q => max (-u q) 0) = 0 ∧
      ∀ᵐ q ∂T.P, u q < 0 → Du q = 0 := by
  have := hT.sFinite_m
  have hLp := hW.memLp
  set N : X × S2 → ℝ := fun q => max (-u q) 0 with hN
  set J : X × S2 → ℝ := fun q => max (u q) 0 with hJ
  have mN : MemLp N 2 T.P := hLp.neg.pos_part
  have mJ : MemLp J 2 T.P := hLp.pos_part
  have nN : ∀ q, 0 ≤ N q := fun q => le_max_right _ _
  have hsplit : u = J + (-1 : ℝ) • N := by
    funext q
    simp only [hN, hJ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total (u q) 0 with h | h <;> simp [h]
  have hK : M.collision u =ᵐ[T.P] M.collision J + (-1 : ℝ) • M.collision N := by
    have h1 := M.collision_add_smul_ae (m := T.m) mJ mN (-1)
    rwa [← hsplit] at h1
  have hmix : ∀ q, N q * M.collision J q ≤ 0 := fun q => by
    have h1 : N q * J q = 0 := by
      simp only [hN, hJ]
      rcases le_total (u q) 0 with h | h <;> simp [h]
    have h2 : N q * M.collision J q = -(M.χs q.1 * (N q * M.scatter J q)) := by
      simp only [Medium.collision, Medium.χs]
      linear_combination M.χ q.1 * h1
    rw [h2, neg_nonpos]
    exact mul_nonneg (M.χs_nonneg _) (mul_nonneg (nN q)
      (M.scatter_nonneg (fun _ => le_max_right _ _) q))
  have iJ : Integrable (fun q => N q * M.collision J q) T.P :=
    mN.integrable_mul (M.memLp_collision (m := T.m) mJ)
  have iN : Integrable (fun q => N q * M.collision N q) T.P :=
    mN.integrable_mul (M.memLp_collision (m := T.m) mN)
  have iS : Integrable (fun q => N q * (Du q + M.collision u q)) T.P :=
    mN.integrable_mul (hW.memLp_deriv.add (M.memLp_collision (m := T.m) hLp))
  have h1 := hT.renorm hm hW contDiff_negSq lipschitz_deriv_negSq (hT.core_one hm)
  simp only [mul_zero, mul_one, zero_add, deriv_negSq] at h1
  have h2 : ∫ q, 2 * min (u q) 0 * Du q ∂T.P =
      2 * (∫ q, N q * M.collision J q ∂T.P) - 2 * T.energy M N
        - 2 * ∫ q, N q * (Du q + M.collision u q) ∂T.P := by
    unfold energy
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iJ.const_mul 2) (iN.const_mul 2)]
    have i3 : Integrable (fun q => 2 * (N q * M.collision J q) - 2 * (N q * M.collision N q))
        T.P := (iJ.const_mul 2).sub (iN.const_mul 2)
    rw [← integral_sub i3 (iS.const_mul 2)]
    refine integral_congr_ae ?_
    filter_upwards [hK] with q q2
    have h3 : min (u q) 0 = -N q := by
      simp only [hN]
      rcases le_total (u q) 0 with h | h <;> simp [h]
    rw [q2, h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have t0 := hT.integral_c (integrable_negSq hW.memLp_trace0)
  have tL := hT.integral_c (integrable_negSq hW.memLp_traceL)
  have z0 : ∫ q, max (T.c q) 0 * negSq (u0 q) ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with q hq
    rcases le_or_gt (T.c q) 0 with h | h
    · simp [h]
    · simp [negSq_of_nonneg (hq h)]
  have zL : ∫ q, max (-T.c q) 0 * negSq (uL q) ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hL] with q hq
    rcases le_or_gt 0 (T.c q) with h | h
    · simp [h]
    · simp [negSq_of_nonneg (hq h)]
  have p0 : 0 ≤ T.w0 * ∫ q, max (-T.c q) 0 * negSq (u0 q) ∂T.F :=
    mul_nonneg hT.w0_nonneg
      (integral_nonneg fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
  have pL : 0 ≤ T.wL * ∫ q, max (T.c q) 0 * negSq (uL q) ∂T.F :=
    mul_nonneg hT.wL_nonneg
      (integral_nonneg fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
  have pJ : ∫ q, N q * M.collision J q ∂T.P ≤ 0 := integral_nonpos hmix
  have pN := hT.energy_nonneg M mN
  have aS0 : 0 ≤ᵐ[T.P] fun q => N q * (Du q + M.collision u q) := by
    filter_upwards [hs] with q hq
    exact mul_nonneg (nN q) hq
  have pS : 0 ≤ ∫ q, N q * (Du q + M.collision u q) ∂T.P := integral_nonneg_of_ae aS0
  rw [h2, t0, tL, z0, zL] at h1
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hJ0 : ∫ q, -(N q * M.collision J q) ∂T.P = 0 := by
    rw [integral_neg]
    linarith
  have aJ := (integral_eq_zero_iff_of_nonneg (fun q => neg_nonneg.2 (hmix q)) iJ.neg).1 hJ0
  have aN := hT.collision_eq_zero M mN (by linarith)
  have aS := (integral_eq_zero_iff_of_nonneg_ae aS0 iS).1 (by linarith)
  filter_upwards [hK, aJ, aN, aS] with q q2 q3 q4 q5 hq
  have h3 : N q ≠ 0 := by
    simp only [hN]
    rw [max_eq_left (by linarith)]
    linarith
  have h4 : M.collision J q = 0 := by
    have h5 : N q * M.collision J q = 0 := by simpa using q3
    exact (mul_eq_zero.1 h5).resolve_left h3
  have h6 : N q * (Du q + M.collision u q) = 0 := q5
  have h7 := (mul_eq_zero.1 h6).resolve_left h3
  rw [q2, Pi.add_apply, Pi.smul_apply, h4, q4] at h7
  simpa using h7

/-- The outgoing traces of a supersolution are non-negative, wherever the direction is not tangent
to the face. -/
theorem W.outgoing_nonneg (hT : T.Valid) (hm : IsFiniteMeasure T.m) (M : Medium X)
    {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hW : T.W u Du u0 uL)
    (hs : ∀ᵐ q ∂T.P, 0 ≤ Du q + M.collision u q)
    (h0 : ∀ᵐ q ∂T.F, 0 < T.c q → 0 ≤ u0 q) (hL : ∀ᵐ q ∂T.F, T.c q < 0 → 0 ≤ uL q) :
    (0 < T.w0 → ∀ᵐ q ∂T.F, T.c q ≠ 0 → 0 ≤ u0 q) ∧
      (0 < T.wL → ∀ᵐ q ∂T.F, T.c q ≠ 0 → 0 ≤ uL q) := by
  obtain ⟨g0, gL, -, -⟩ := hW.negative_part hT hm M hs h0 hL
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have h2 := (mul_eq_zero.1 g0).resolve_left hw.ne'
    have h3 := (integral_eq_zero_iff_of_nonneg
      (fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
      (hT.integrable_max_neg (integrable_negSq hW.memLp_trace0))).1 h2
    filter_upwards [h3, h0] with q q1 q2 hc
    rcases lt_or_gt_of_ne hc with h | h
    · have h4 : max (-T.c q) 0 * negSq (u0 q) = 0 := q1
      refine nonneg_of_negSq_eq_zero ((mul_eq_zero.1 h4).resolve_left ?_)
      rw [max_eq_left (by linarith)]
      linarith
    · exact q2 h
  · have h2 := (mul_eq_zero.1 gL).resolve_left hw.ne'
    have h3 := (integral_eq_zero_iff_of_nonneg
      (fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
      (hT.integrable_max (integrable_negSq hW.memLp_traceL))).1 h2
    filter_upwards [h3, hL] with q q1 q2 hc
    rcases lt_or_gt_of_ne hc with h | h
    · exact q2 h
    · have h4 : max (T.c q) 0 * negSq (uL q) = 0 := q1
      refine nonneg_of_negSq_eq_zero ((mul_eq_zero.1 h4).resolve_left ?_)
      rw [max_eq_left h.le]
      exact h.ne'

/-- A supersolution is non-negative, when some core function increases along almost every ray. -/
theorem W.nonneg_of_escape (hT : T.Valid) (hm : IsFiniteMeasure T.m) (M : Medium X)
    (hw0 : 0 < T.w0) (hwL : 0 < T.wL)
    {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hW : T.W u Du u0 uL)
    (hs : ∀ᵐ q ∂T.P, 0 ≤ Du q + M.collision u q)
    (h0 : ∀ᵐ q ∂T.F, 0 < T.c q → 0 ≤ u0 q) (hL : ∀ᵐ q ∂T.F, T.c q < 0 → 0 ≤ uL q)
    (hesc : ∃ v Dv v0 vL, T.Core v Dv v0 vL ∧ ∀ᵐ q ∂T.P, 0 < Dv q) :
    ∀ᵐ q ∂T.P, 0 ≤ u q := by
  obtain ⟨v, Dv, v0, vL, hv, hpos⟩ := hesc
  obtain ⟨n0, nL⟩ := hW.outgoing_nonneg hT hm M hs h0 hL
  obtain ⟨-, -, -, hD⟩ := hW.negative_part hT hm M hs h0 hL
  have h1 := hT.renorm hm hW contDiff_negSq lipschitz_deriv_negSq hv
  have z0 : ∫ q, T.c q * negSq (u0 q) * v0 q ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [n0 hw0] with q hq
    by_cases hc : T.c q = 0
    · simp [hc]
    · simp [negSq_of_nonneg (hq hc)]
  have zL : ∫ q, T.c q * negSq (uL q) * vL q ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [nL hwL] with q hq
    by_cases hc : T.c q = 0
    · simp [hc]
    · simp [negSq_of_nonneg (hq hc)]
  have h2 : ∫ q, (negSq (u q) * Dv q + deriv negSq (u q) * Du q * v q) ∂T.P =
      ∫ q, negSq (u q) * Dv q ∂T.P := by
    refine integral_congr_ae ?_
    filter_upwards [hD] with q hq
    rw [deriv_negSq]
    rcases lt_or_ge (u q) 0 with h | h
    · simp [hq h]
    · simp [h]
  rw [h2, z0, zL, mul_zero, mul_zero, sub_zero] at h1
  obtain ⟨C, hC, -⟩ := hT.core_bounded hv
  have i1 : Integrable (fun q => negSq (u q) * Dv q) T.P := by
    refine (integrable_negSq hW.memLp).mul_bdd (c := C) (hT.core_measurable hv).2.1 ?_
    filter_upwards [hC] with q hq
    exact hq.2
  have h3 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [hpos] with q hq
    exact mul_nonneg (negSq_nonneg _) hq.le) i1).1 h1
  filter_upwards [h3, hpos] with q q1 q2
  have h4 : negSq (u q) * Dv q = 0 := q1
  exact nonneg_of_negSq_eq_zero ((mul_eq_zero.1 h4).resolve_right q2.ne')

/-- A supersolution is non-negative, when the absorption is bounded below by a positive number. -/
theorem W.nonneg_of_absorbing (hT : T.Valid) (hm : IsFiniteMeasure T.m) (M : Medium X)
    {κ : ℝ} (hκ : 0 < κ) (hM : ∀ x, κ ≤ M.χa x)
    {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hW : T.W u Du u0 uL)
    (hs : ∀ᵐ q ∂T.P, 0 ≤ Du q + M.collision u q)
    (h0 : ∀ᵐ q ∂T.F, 0 < T.c q → 0 ≤ u0 q) (hL : ∀ᵐ q ∂T.F, T.c q < 0 → 0 ≤ uL q) :
    ∀ᵐ q ∂T.P, 0 ≤ u q := by
  have := hT.sFinite_m
  obtain ⟨-, -, hE, -⟩ := hW.negative_part hT hm M hs h0 hL
  have mN : MemLp (fun q => max (-u q) 0) 2 T.P := hW.memLp.neg.pos_part
  have h1 := hT.absorbing_energy M hM mN
  rw [hE] at h1
  have h2 : ∫ q, max (-u q) 0 ^ 2 ∂T.P = 0 :=
    le_antisymm (by nlinarith) (integral_nonneg fun q => sq_nonneg _)
  have h3 := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) mN.integrable_sq).1 h2
  filter_upwards [h3] with q hq
  have h4 : max (-u q) 0 ^ 2 = 0 := hq
  have h5 := pow_eq_zero_iff (two_ne_zero) |>.1 h4
  have h6 := le_max_left (-u q) 0
  linarith

end RadiativeBounds.TransportData
