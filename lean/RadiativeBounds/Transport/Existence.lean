-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.Supersolution

/-!
# Existence of admissible solutions

Every valid transport system of finite measure has, for every bounded medium and all constant
incoming intensities, an admissible solution that stays between the bounds of the data. With
absorption bounded below the measure may be infinite.

With absorption the transport problem is a bounded functional on the range of the adjoint operator,
and Riesz' theorem gives the solution. Without absorption one adds the absorption `1/(n+1)`. The
solutions stay between fixed bounds, and a weak cluster point solves the problem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- A linear functional that is given as a relation on a subspace, and is bounded there, is the
inner product with some vector. -/
theorem exists_inner_eq_of_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Submodule ℝ (H × ℝ)) {A B : ℝ}
    (hS : ∀ p ∈ S, |p.2| ≤ A + B * ‖p.1‖ ^ 2) :
    ∃ g : H, ∀ p ∈ S, ⟪g, p.1⟫ = p.2 := by
  have hA : 0 ≤ A := by simpa using hS 0 S.zero_mem
  have h1 : ∀ p ∈ S, |p.2| ≤ (A + |B|) * ‖p.1‖ := fun p hp => by
    rcases (norm_nonneg p.1).eq_or_lt with h | h
    · rw [← h, mul_zero]
      by_contra hne
      push Not at hne
      have h2 := hS (((A + 1) / |p.2|) • p) (S.smul_mem _ hp)
      have h3 : ‖p.1‖ = 0 := h.symm
      have h4 : |((A + 1) / |p.2|) * p.2| ≤ A + B * ‖((A + 1) / |p.2|) • p.1‖ ^ 2 := h2
      rw [norm_smul, h3, abs_mul, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hne.ne'] at h4
      simp at h4
      linarith
    · have h2 := hS ((‖p.1‖⁻¹) • p) (S.smul_mem _ hp)
      have h4 : |‖p.1‖⁻¹ * p.2| ≤ A + B * ‖‖p.1‖⁻¹ • p.1‖ ^ 2 := h2
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne', abs_mul,
        abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h] at h4
      nlinarith [le_abs_self B]
  have h0 : ∀ p ∈ S, p.1 = 0 → p.2 = 0 := fun p hp h => by
    have h2 := h1 p hp
    rw [h, norm_zero, mul_zero] at h2
    exact abs_nonpos_iff.1 h2
  set F := S.toLinearPMap with hFdef
  have hF : F.graph = S := Submodule.toLinearPMap_graph_eq S h0
  have hb : ∀ x : F.domain, ‖F.toFun x‖ ≤ (A + |B|) * ‖x‖ := fun x => by
    have h2 : ((x : H), F x) ∈ S := by
      rw [← hF]
      exact F.mem_graph x
    exact h1 _ h2
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq F.domain (F.toFun.mkContinuous _ hb)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, fun p hp => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have hp' : p ∈ F.graph := by rwa [hF]
  obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff F).1 hp'
  rw [← hx1, hg x]
  exact hx2

namespace Medium

variable {X : Type*} [MeasurableSpace X]

/-- The medium with the constant absorption `δ` added. -/
def addAbsorption (M : Medium X) {δ : ℝ} (hδ : 0 < δ) : Medium X where
  χ := fun x => M.χ x + δ
  ω₀ := fun x => M.ω₀ x * M.χ x / (M.χ x + δ)
  p := M.p
  measurable_χ := M.measurable_χ.add_const δ
  measurable_ω₀ := (M.measurable_ω₀.mul M.measurable_χ).div (M.measurable_χ.add_const δ)
  measurable_p := M.measurable_p
  χ_nonneg := fun x => add_nonneg (M.χ_nonneg x) hδ.le
  χ_bounded := by
    obtain ⟨C, hC⟩ := M.χ_bounded
    exact ⟨C + δ, fun x => by linarith [hC x]⟩
  ω₀_mem := fun x => by
    have h1 := M.χ_nonneg x
    have h2 := M.ω₀_mem x
    refine ⟨div_nonneg (mul_nonneg h2.1 h1) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    nlinarith [h2.2]
  p_nonneg := M.p_nonneg
  p_normalized := M.p_normalized

theorem addAbsorption_collision (M : Medium X) {δ : ℝ} (hδ : 0 < δ) (f : X × S2 → ℝ)
    (q : X × S2) : (M.addAbsorption hδ).collision f q = M.collision f q + δ * f q := by
  have h1 : M.χ q.1 + δ ≠ 0 := by linarith [M.χ_nonneg q.1]
  have h2 : (M.addAbsorption hδ).scatter f q = M.scatter f q := rfl
  simp only [collision, h2]
  simp only [addAbsorption]
  field_simp
  ring

theorem le_addAbsorption_χa (M : Medium X) {δ : ℝ} (hδ : 0 < δ) (x : X) :
    δ ≤ (M.addAbsorption hδ).χa x := by
  have h1 : 0 < M.χ x + δ := by linarith [M.χ_nonneg x]
  have h2 : (M.addAbsorption hδ).χa x = M.χa x + δ := by
    simp only [χa, addAbsorption]
    field_simp
    ring
  linarith [M.χa_nonneg x]

end Medium

namespace TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : TransportData X Y}

/-- The part of a trace on the directions that leave through the first face. -/
def leave0 (T : TransportData X Y) (h : Y × S2 → ℝ) (q : Y × S2) : ℝ :=
  if T.c q < 0 then h q else 0

/-- The part of a trace on the directions that leave through the last face. -/
def leaveL (T : TransportData X Y) (h : Y × S2 → ℝ) (q : Y × S2) : ℝ :=
  if 0 < T.c q then h q else 0

/-- The incoming boundary functional `w₀ ∫ c₊ a v₀ + w_L ∫ c₋ b v_L`. -/
def incoming (T : TransportData X Y) (a b : ℝ) (v0 vL : Y × S2 → ℝ) : ℝ :=
  T.w0 * ∫ q, max (T.c q) 0 * (a * v0 q) ∂T.F + T.wL * ∫ q, max (-T.c q) 0 * (b * vL q) ∂T.F

/-- The outgoing boundary pairing `w₀ ∫ c₋ u₀ v₀ + w_L ∫ c₊ u_L v_L`. -/
def leaving (T : TransportData X Y) (u0 uL v0 vL : Y × S2 → ℝ) : ℝ :=
  T.w0 * ∫ q, max (-T.c q) 0 * (u0 q * v0 q) ∂T.F +
    T.wL * ∫ q, max (T.c q) 0 * (uL q * vL q) ∂T.F

theorem Valid.memLp_leave0 (hT : T.Valid) {h : Y × S2 → ℝ} (hh : MemLp h 2 T.face) :
    MemLp (T.leave0 h) 2 T.face := by
  have h1 : T.leave0 h = {q | T.c q < 0}.indicator h := by
    funext q
    simp [leave0, Set.indicator_apply]
  rw [h1]
  exact hh.indicator (measurableSet_lt hT.measurable_c measurable_const).nullMeasurableSet

theorem Valid.memLp_leaveL (hT : T.Valid) {h : Y × S2 → ℝ} (hh : MemLp h 2 T.face) :
    MemLp (T.leaveL h) 2 T.face := by
  have h1 : T.leaveL h = {q | 0 < T.c q}.indicator h := by
    funext q
    simp [leaveL, Set.indicator_apply]
  rw [h1]
  exact hh.indicator (measurableSet_lt measurable_const hT.measurable_c).nullMeasurableSet

theorem leave0_add (h k : Y × S2 → ℝ) : T.leave0 (h + k) = T.leave0 h + T.leave0 k := by
  funext q
  simp only [leave0, Pi.add_apply]
  split_ifs <;> simp

theorem leaveL_add (h k : Y × S2 → ℝ) : T.leaveL (h + k) = T.leaveL h + T.leaveL k := by
  funext q
  simp only [leaveL, Pi.add_apply]
  split_ifs <;> simp

theorem leave0_smul (r : ℝ) (h : Y × S2 → ℝ) : T.leave0 (r • h) = r • T.leave0 h := by
  funext q
  simp only [leave0, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem leaveL_smul (r : ℝ) (h : Y × S2 → ℝ) : T.leaveL (r • h) = r • T.leaveL h := by
  funext q
  simp only [leaveL, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem IsRep.congr {a : ℝ} {e : T.GraphSpace} {u Du u' Du' : X × S2 → ℝ}
    {u0 uL : Y × S2 → ℝ} (h : T.IsRep a e u Du u0 uL) (hu : u =ᵐ[T.P] u')
    (hDu : Du =ᵐ[T.P] Du') : T.IsRep a e u' Du' u0 uL :=
  ⟨by filter_upwards [h.fst, hu] with q h1 h2 using by rw [h1, h2],
    by filter_upwards [h.deriv, hDu] with q h1 h2 using by rw [h1, h2], h.trace0, h.traceL⟩

/-- The inner product with a point of the graph space that has no first component and only
outgoing traces. -/
theorem inner_eq_leaving (hT : T.Valid) {e e' : T.GraphSpace} {w u g : X × S2 → ℝ}
    {u0 uL v0 vL : Y × S2 → ℝ} (h : T.IsRep 1 e w u u0 uL)
    (h' : T.IsRep 1 e' 0 g (T.leave0 v0) (T.leaveL vL)) :
    ⟪e, e'⟫ = ∫ q, u q * g q ∂T.P + T.leaving u0 uL v0 vL := by
  rw [h.inner_eq h', hT.integral_weight hT.w0_nonneg, hT.integral_weight hT.wL_nonneg]
  have h1 : ∀ q, |T.c q| * (u0 q * T.leave0 v0 q) =
      max (-T.c q) 0 * (u0 q * v0 q) := fun q => by
    simp only [leave0]
    split_ifs with hc
    · rw [abs_of_neg hc, max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]
      ring
  have h2 : ∀ q, |T.c q| * (uL q * T.leaveL vL q) =
      max (T.c q) 0 * (uL q * vL q) := fun q => by
    simp only [leaveL]
    split_ifs with hc
    · rw [abs_of_pos hc, max_eq_left hc.le]
    · rw [max_eq_right (by linarith)]
      ring
  simp only [h1, h2, leaving, Pi.zero_apply]
  simp
  ring

/-- Testing against the core: the identity that characterizes a solution. -/
theorem Valid.W_of_pairing (hT : T.Valid) (M : Medium X) {a b : ℝ} {u : X × S2 → ℝ}
    {u0 uL : Y × S2 → ℝ} (hu : MemLp u 2 T.P) (h0 : MemLp u0 2 T.face)
    (hL : MemLp uL 2 T.face) (hin0 : ∀ q, 0 < T.c q → u0 q = a)
    (hinL : ∀ q, T.c q < 0 → uL q = b)
    (h : ∀ v Dv v0 vL, T.Core v Dv v0 vL →
      ∫ q, u q * (M.collision v q - Dv q) ∂T.P + T.leaving u0 uL v0 vL = T.incoming a b v0 vL) :
    T.W u (fun q => -M.collision u q) u0 uL := by
  have := hT.sFinite_m
  refine ⟨hu, (M.memLp_collision (m := T.m) hu).neg, h0, hL, fun v Dv v0 vL hv => ?_⟩
  obtain ⟨mv, mD, m0, mL⟩ := hT.core_memLp hv
  have i1 : Integrable (fun q => u q * (M.collision v q - Dv q)) T.P :=
    hu.integrable_mul ((M.memLp_collision (m := T.m) mv).sub mD)
  have i2 : Integrable (fun q => u q * M.collision v q) T.P :=
    hu.integrable_mul (M.memLp_collision (m := T.m) mv)
  have i3 : Integrable (fun q => M.collision u q * v q) T.P :=
    (M.memLp_collision (m := T.m) hu).integrable_mul mv
  have i4 : Integrable (fun q => u q * Dv q) T.P := hu.integrable_mul mD
  have h1 : ∫ q, (u q * Dv q + -M.collision u q * v q) ∂T.P =
      -∫ q, u q * (M.collision v q - Dv q) ∂T.P := by
    have h2 : ∫ q, u q * M.collision v q ∂T.P = ∫ q, M.collision u q * v q ∂T.P :=
      M.integral_collision_mul_comm (m := T.m) hu mv
    have h3 : ∫ q, (u q * Dv q + -M.collision u q * v q) ∂T.P =
        ∫ q, u q * Dv q ∂T.P - ∫ q, M.collision u q * v q ∂T.P := by
      rw [← integral_sub i4 i3]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    have h4 : ∫ q, u q * (M.collision v q - Dv q) ∂T.P =
        ∫ q, u q * M.collision v q ∂T.P - ∫ q, u q * Dv q ∂T.P := by
      rw [← integral_sub i2 i4]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    rw [h3, h4, h2]
    ring
  have t0 := hT.integral_c (h := fun q => u0 q * v0 q) (h0.integrable_mul m0)
  have tL := hT.integral_c (h := fun q => uL q * vL q) (hL.integrable_mul mL)
  have z0 : ∀ q, max (T.c q) 0 * (u0 q * v0 q) = max (T.c q) 0 * (a * v0 q) := fun q => by
    rcases le_or_gt (T.c q) 0 with hc | hc
    · simp [hc]
    · rw [hin0 q hc]
  have zL : ∀ q, max (-T.c q) 0 * (uL q * vL q) = max (-T.c q) 0 * (b * vL q) := fun q => by
    rcases le_or_gt 0 (T.c q) with hc | hc
    · simp [hc]
    · rw [hinL q hc]
  have e0 : ∫ q, T.c q * u0 q * v0 q ∂T.F = ∫ q, T.c q * (u0 q * v0 q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  have eL : ∫ q, T.c q * uL q * vL q ∂T.F = ∫ q, T.c q * (uL q * vL q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  simp only [z0] at t0
  simp only [zL] at tL
  have h5 := h v Dv v0 vL hv
  simp only [leaving, incoming] at h5
  rw [h1, e0, eL, t0, tL]
  linarith

/-- The same identity for a solution, read backwards. -/
theorem Solution.pairing (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) {v Dv : X × S2 → ℝ}
    {v0 vL : Y × S2 → ℝ} (hv : T.Core v Dv v0 vL) :
    ∫ q, I q * (M.collision v q - Dv q) ∂T.P + T.leaving I0 IL v0 vL =
      T.incoming a b v0 vL := by
  have := hT.sFinite_m
  have hu := hI.mem_W.memLp
  obtain ⟨mv, mD, m0, mL⟩ := hT.core_memLp hv
  have i2 : Integrable (fun q => I q * M.collision v q) T.P :=
    hu.integrable_mul (M.memLp_collision (m := T.m) mv)
  have i3 : Integrable (fun q => M.collision I q * v q) T.P :=
    (M.memLp_collision (m := T.m) hu).integrable_mul mv
  have i4 : Integrable (fun q => I q * Dv q) T.P := hu.integrable_mul mD
  have h0 := hI.mem_W.green v Dv v0 vL hv
  have h1 : ∫ q, (I q * Dv q + DI q * v q) ∂T.P =
      ∫ q, I q * Dv q ∂T.P - ∫ q, M.collision I q * v q ∂T.P := by
    rw [← integral_sub i4 i3]
    refine integral_congr_ae ?_
    filter_upwards [hI.deriv_eq] with q hq
    rw [hq, Pi.neg_apply]
    ring
  have h2 : ∫ q, I q * M.collision v q ∂T.P = ∫ q, M.collision I q * v q ∂T.P :=
    M.integral_collision_mul_comm (m := T.m) hu mv
  have h4 : ∫ q, I q * (M.collision v q - Dv q) ∂T.P =
      ∫ q, I q * M.collision v q ∂T.P - ∫ q, I q * Dv q ∂T.P := by
    rw [← integral_sub i2 i4]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have t0 := hT.integral_c (h := fun q => I0 q * v0 q)
    (hI.mem_W.memLp_trace0.integrable_mul m0)
  have tL := hT.integral_c (h := fun q => IL q * vL q)
    (hI.mem_W.memLp_traceL.integrable_mul mL)
  have z0 : ∫ q, max (T.c q) 0 * (I0 q * v0 q) ∂T.F =
      ∫ q, max (T.c q) 0 * (a * v0 q) ∂T.F := by
    refine integral_congr_ae ?_
    filter_upwards [hI.incoming0] with q hq
    rcases le_or_gt (T.c q) 0 with hc | hc
    · simp [hc]
    · rw [hq hc]
  have zL : ∫ q, max (-T.c q) 0 * (IL q * vL q) ∂T.F =
      ∫ q, max (-T.c q) 0 * (b * vL q) ∂T.F := by
    refine integral_congr_ae ?_
    filter_upwards [hI.incomingL] with q hq
    rcases le_or_gt 0 (T.c q) with hc | hc
    · simp [hc]
    · rw [hq hc]
  have e0 : ∫ q, T.c q * I0 q * v0 q ∂T.F = ∫ q, T.c q * (I0 q * v0 q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  have eL : ∫ q, T.c q * IL q * vL q ∂T.F = ∫ q, T.c q * (IL q * vL q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  rw [z0] at t0
  rw [zL] at tL
  rw [h1, e0, eL, t0, tL] at h0
  simp only [leaving, incoming]
  rw [h4, h2]
  linarith

/-- The collision energy of a core function, by Green's identity. -/
theorem Valid.core_energy (hT : T.Valid) (M : Medium X) {v Dv : X × S2 → ℝ}
    {v0 vL : Y × S2 → ℝ} (hv : T.Core v Dv v0 vL) :
    ∫ q, v q * (M.collision v q - Dv q) ∂T.P + 1 / 2 * T.leaving v0 vL v0 vL =
      T.energy M v + 1 / 2 * (T.w0 * ∫ q, max (T.c q) 0 * (v0 q * v0 q) ∂T.F +
        T.wL * ∫ q, max (-T.c q) 0 * (vL q * vL q) ∂T.F) := by
  have := hT.sFinite_m
  obtain ⟨mv, mD, m0, mL⟩ := hT.core_memLp hv
  have i2 : Integrable (fun q => v q * M.collision v q) T.P :=
    mv.integrable_mul (M.memLp_collision (m := T.m) mv)
  have i4 : Integrable (fun q => v q * Dv q) T.P := mv.integrable_mul mD
  have h0 := hT.green (hT.W_of_core hv) (hT.W_of_core hv)
  have h1 : ∫ q, (v q * Dv q + Dv q * v q) ∂T.P = 2 * ∫ q, v q * Dv q ∂T.P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have h4 : ∫ q, v q * (M.collision v q - Dv q) ∂T.P =
      T.energy M v - ∫ q, v q * Dv q ∂T.P := by
    rw [energy, ← integral_sub i2 i4]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have t0 := hT.integral_c (h := fun q => v0 q * v0 q) (m0.integrable_mul m0)
  have tL := hT.integral_c (h := fun q => vL q * vL q) (mL.integrable_mul mL)
  have e0 : ∫ q, T.c q * v0 q * v0 q ∂T.F = ∫ q, T.c q * (v0 q * v0 q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  have eL : ∫ q, T.c q * vL q * vL q ∂T.F = ∫ q, T.c q * (vL q * vL q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  rw [h1, e0, eL, t0, tL] at h0
  rw [h4]
  simp only [leaving]
  linarith

theorem Valid.abs_integral_max_le (hT : T.Valid) {w : ℝ} (hw : 0 ≤ w) (a : ℝ)
    {v : Y × S2 → ℝ} (hv : MemLp v 2 T.face) :
    |w * ∫ q, max (T.c q) 0 * (a * v q) ∂T.F| ≤
      w * a ^ 2 / 8 + 1 / 2 * (w * ∫ q, max (T.c q) 0 * (v q * v q) ∂T.F) := by
  have := hT.isFiniteMeasure_F
  have i1 := hT.integrable_max (h := fun q => a * v q) ((hT.integrable_trace hv).const_mul a)
  have i2 := hT.integrable_max (h := fun q => v q * v q) (hv.integrable_mul hv)
  have := hT.isFiniteMeasure_face
  have i3 : Integrable (fun q => max (T.c q) 0 * a ^ 2) T.F :=
    hT.integrable_max (h := fun _ => a ^ 2) (integrable_const _)
  have h1 : |∫ q, max (T.c q) 0 * (a * v q) ∂T.F| ≤
      ∫ q, (1 / 2 * (max (T.c q) 0 * a ^ 2) + 1 / 2 * (max (T.c q) 0 * (v q * v q))) ∂T.F := by
    refine (abs_integral_le_integral_abs).trans (integral_mono i1.abs
      ((i3.const_mul _).add (i2.const_mul _)) fun q => ?_)
    have h2 : 0 ≤ max (T.c q) 0 := le_max_right _ _
    have h3 : |a * v q| ≤ 1 / 2 * a ^ 2 + 1 / 2 * (v q * v q) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a + v q), sq_nonneg (a - v q)]
    simp only [abs_mul, abs_of_nonneg h2] at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h3 h2]
  rw [integral_add (i3.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_mul_const, hT.integral_max_c] at h1
  rw [abs_mul, abs_of_nonneg hw]
  nlinarith [mul_le_mul_of_nonneg_left h1 hw]

theorem Valid.abs_integral_max_neg_le (hT : T.Valid) {w : ℝ} (hw : 0 ≤ w) (a : ℝ)
    {v : Y × S2 → ℝ} (hv : MemLp v 2 T.face) :
    |w * ∫ q, max (-T.c q) 0 * (a * v q) ∂T.F| ≤
      w * a ^ 2 / 8 + 1 / 2 * (w * ∫ q, max (-T.c q) 0 * (v q * v q) ∂T.F) := by
  have h1 := hT.abs_integral_max_le hw a (v := parity v)
    (hv.comp_measurePreserving hT.flip_face)
  rw [hT.integral_max_neg, hT.integral_max_neg]
  exact h1

/-- The incoming functional is bounded on the range of the adjoint operator, when the absorption is
bounded below. -/
theorem Valid.abs_incoming_le (hT : T.Valid) (M : Medium X) {κ : ℝ} (hκ : 0 < κ)
    (hM : ∀ x, κ ≤ M.χa x) (a b : ℝ) {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ}
    (hv : T.Core v Dv v0 vL) {e : T.GraphSpace}
    (he : T.IsRep 1 e 0 (fun q => M.collision v q - Dv q) (T.leave0 v0) (T.leaveL vL)) :
    |T.incoming a b v0 vL| ≤
      (T.w0 * a ^ 2 + T.wL * b ^ 2) / 8 + (1 / 2 + 1 / (2 * κ)) * ‖e‖ ^ 2 := by
  have := hT.sFinite_m
  obtain ⟨mv, mD, m0, mL⟩ := hT.core_memLp hv
  have mg : MemLp (fun q => M.collision v q - Dv q) 2 T.P :=
    (M.memLp_collision (m := T.m) mv).sub mD
  have h1 := hT.core_energy M hv
  have h2 := hT.absorbing_energy M hM mv
  have h3 : ‖e‖ ^ 2 = ∫ q, (M.collision v q - Dv q) * (M.collision v q - Dv q) ∂T.P +
      T.leaving v0 vL v0 vL := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_leaving hT he he]
    congr 1
    simp only [leaving]
    congr 2
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [leave0]
      split_ifs with hc
      · rfl
      · simp [max_eq_right (show -T.c q ≤ 0 by linarith)]
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [leaveL]
      split_ifs with hc
      · rfl
      · simp [max_eq_right (show T.c q ≤ 0 by linarith)]
  have h4 : ∫ q, v q * (M.collision v q - Dv q) ∂T.P ≤ κ * (∫ q, v q ^ 2 ∂T.P) +
      1 / (2 * κ) * ∫ q, (M.collision v q - Dv q) * (M.collision v q - Dv q) ∂T.P := by
    have j1 : Integrable (fun q => κ * v q ^ 2) T.P := mv.integrable_sq.const_mul _
    have j2 : Integrable (fun q => 1 / (2 * κ) *
        ((M.collision v q - Dv q) * (M.collision v q - Dv q))) T.P :=
      (mg.integrable_mul_two mg).const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2]
    refine integral_mono (mv.integrable_mul_two mg) (j1.add j2) fun q => ?_
    simp only
    generalize M.collision v q - Dv q = y
    have h5 : κ * v q ^ 2 + 1 / (2 * κ) * (y * y) - v q * y =
        κ * (v q - y / (2 * κ)) ^ 2 + 1 / (4 * κ) * y ^ 2 := by
      field_simp
      ring
    have h6 : 0 ≤ κ * (v q - y / (2 * κ)) ^ 2 + 1 / (4 * κ) * y ^ 2 := by positivity
    linarith
  have h5 : 0 ≤ T.leaving v0 vL v0 vL := by
    refine add_nonneg (mul_nonneg hT.w0_nonneg (integral_nonneg fun q => ?_))
      (mul_nonneg hT.wL_nonneg (integral_nonneg fun q => ?_))
    · exact mul_nonneg (le_max_right _ _) (mul_self_nonneg _)
    · exact mul_nonneg (le_max_right _ _) (mul_self_nonneg _)
  have h6 := hT.abs_integral_max_le hT.w0_nonneg a m0
  have h7 := hT.abs_integral_max_neg_le hT.wL_nonneg b mL
  have h8 : 0 ≤ ∫ q, (M.collision v q - Dv q) * (M.collision v q - Dv q) ∂T.P :=
    integral_nonneg fun q => mul_self_nonneg _
  have h9 : 0 < 1 / (2 * κ) := by positivity
  have h10 : |T.incoming a b v0 vL| ≤ _ := abs_add_le _ _
  rw [h3]
  nlinarith [mul_nonneg h9.le h5]

/-- A point of the graph space that pairs with the adjoint operator like the incoming data is an
admissible solution. -/
theorem Valid.solution_of_rep (hT : T.Valid) (M : Medium X) {a b : ℝ} {g : T.GraphSpace}
    (hg : ∀ v Dv v0 vL e, T.Core v Dv v0 vL →
      T.IsRep 1 e 0 (fun q => M.collision v q - Dv q) (T.leave0 v0) (T.leaveL vL) →
      ⟪g, e⟫ = T.incoming a b v0 vL) :
    ∃ I0 IL, T.Solution M a b g.fst.snd (fun q => -M.collision g.fst.snd q) I0 IL := by
  have := hT.sFinite_m
  have := hT.isFiniteMeasure_face
  have mu : MemLp g.fst.snd 2 T.P := Lp.memLp _
  obtain ⟨γ0, m0, h0⟩ := exists_face_rep (Lp.memLp g.snd.fst)
  obtain ⟨γL, mL, hL⟩ := exists_face_rep (Lp.memLp g.snd.snd)
  have hrep : T.IsRep 1 g g.fst.fst g.fst.snd γ0 γL :=
    ⟨Eventually.of_forall fun q => by simp, Eventually.of_forall fun q => by simp,
      by filter_upwards [h0] with q hq using by rw [hq, one_mul],
      by filter_upwards [hL] with q hq using by rw [hq, one_mul]⟩
  set u0 : Y × S2 → ℝ := fun q => if 0 < T.c q then a else γ0 q with hu0
  set uL : Y × S2 → ℝ := fun q => if T.c q < 0 then b else γL q with huL
  have s0 : MeasurableSet {q | 0 < T.c q} := measurableSet_lt measurable_const hT.measurable_c
  have sL : MeasurableSet {q | T.c q < 0} := measurableSet_lt hT.measurable_c measurable_const
  have mu0 : MemLp u0 2 T.face := by
    have h1 : u0 = {q | 0 < T.c q}.indicator (fun _ => a) + {q | 0 < T.c q}ᶜ.indicator γ0 := by
      funext q
      by_cases hc : 0 < T.c q <;> simp [hu0, hc]
    rw [h1]
    exact ((memLp_const a).indicator s0.nullMeasurableSet).add
      (m0.indicator s0.compl.nullMeasurableSet)
  have muL : MemLp uL 2 T.face := by
    have h1 : uL = {q | T.c q < 0}.indicator (fun _ => b) + {q | T.c q < 0}ᶜ.indicator γL := by
      funext q
      by_cases hc : T.c q < 0 <;> simp [huL, hc]
    rw [h1]
    exact ((memLp_const b).indicator sL.nullMeasurableSet).add
      (mL.indicator sL.compl.nullMeasurableSet)
  have i0 : ∀ q, 0 < T.c q → u0 q = a := fun q hq => by simp [hu0, hq]
  have iL : ∀ q, T.c q < 0 → uL q = b := fun q hq => by simp [huL, hq]
  refine ⟨u0, uL, ?_, ?_, Eventually.of_forall i0, Eventually.of_forall iL⟩
  · refine hT.W_of_pairing M mu mu0 muL i0 iL fun v Dv v0 vL hv => ?_
    obtain ⟨mv, mD, n0, nL⟩ := hT.core_memLp hv
    obtain ⟨e, he⟩ := exists_isRep (T := T) 1 (u := 0) MemLp.zero
      ((M.memLp_collision (m := T.m) mv).sub mD) (hT.memLp_leave0 n0) (hT.memLp_leaveL nL)
    have h1 := hg v Dv v0 vL e hv he
    rw [inner_eq_leaving hT hrep he] at h1
    rw [← h1]
    simp only [leaving, Pi.sub_apply]
    congr 3
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [hu0]
      rcases lt_or_ge 0 (T.c q) with hc | hc
      · simp [max_eq_right (show -T.c q ≤ 0 by linarith)]
      · rw [ite_eq_right hc.not_gt]
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [huL]
      rcases lt_or_ge (T.c q) 0 with hc | hc
      · simp [max_eq_right hc.le]
      · rw [ite_eq_right hc.not_gt]
  · refine Eventually.of_forall fun q => ?_
    simp only [Medium.collision, Medium.χs]
    ring

/-- **Existence with absorption.** If `χ_a ≥ κ > 0`, there is an admissible solution for all
constant incoming intensities. The position measure may be infinite. -/
theorem Valid.exists_solution_of_absorbing (hT : T.Valid) (M : Medium X) {κ : ℝ} (hκ : 0 < κ)
    (hM : ∀ x, κ ≤ M.χa x) (a b : ℝ) : ∃ I DI I0 IL, T.Solution M a b I DI I0 IL := by
  have := hT.sFinite_m
  let S : Submodule ℝ (T.GraphSpace × ℝ) :=
    { carrier := {p | ∃ v Dv v0 vL, T.Core v Dv v0 vL ∧
        T.IsRep 1 p.1 0 (fun q => M.collision v q - Dv q) (T.leave0 v0) (T.leaveL vL) ∧
        p.2 = T.incoming a b v0 vL}
      add_mem' := by
        rintro p p' ⟨v, Dv, v0, vL, hv, hr, hp⟩ ⟨w, Dw, w0, wL, hw, hr', hp'⟩
        obtain ⟨mv, -, m0, mL⟩ := hT.core_memLp hv
        obtain ⟨mw, -, n0, nL⟩ := hT.core_memLp hw
        refine ⟨_, _, _, _, hT.core_add hv hw, ?_, ?_⟩
        · rw [leave0_add, leaveL_add]
          refine (hr.add hr').congr (by simp) ?_
          filter_upwards [M.collision_add_ae (m := T.m) mv mw] with q hq
          rw [hq]
          simp only [Pi.add_apply]
          ring
        · have := hT.isFiniteMeasure_face
          have j1 := hT.integrable_max (h := fun q => a * v0 q)
            ((hT.integrable_trace m0).const_mul a)
          have j2 := hT.integrable_max (h := fun q => a * w0 q)
            ((hT.integrable_trace n0).const_mul a)
          have j3 := hT.integrable_max_neg (h := fun q => b * vL q)
            ((hT.integrable_trace mL).const_mul b)
          have j4 := hT.integrable_max_neg (h := fun q => b * wL q)
            ((hT.integrable_trace nL).const_mul b)
          rw [Prod.snd_add, hp, hp']
          simp only [incoming, Pi.add_apply, mul_add]
          rw [integral_add j1 j2, integral_add j3 j4]
          ring
      zero_mem' := by
        refine ⟨0, 0, 0, 0, hT.core_zero, ?_, by simp [incoming]⟩
        obtain ⟨e, he⟩ := exists_isRep (T := T) 1 (u := 0) (Du := 0) (u0 := 0) (uL := 0)
          MemLp.zero MemLp.zero MemLp.zero MemLp.zero
        have h1 := he.smul 0
        rw [zero_smul] at h1
        have h2 : T.leave0 0 = (0 : ℝ) • (0 : Y × S2 → ℝ) := by
          funext q
          simp [leave0]
        have h3 : T.leaveL 0 = (0 : ℝ) • (0 : Y × S2 → ℝ) := by
          funext q
          simp [leaveL]
        rw [h2, h3]
        refine h1.congr (by simp) (Eventually.of_forall fun q => ?_)
        simp [Medium.collision, Medium.scatter]
      smul_mem' := by
        rintro r p ⟨v, Dv, v0, vL, hv, hr, hp⟩
        refine ⟨_, _, _, _, hT.core_smul r hv, ?_, ?_⟩
        · rw [leave0_smul, leaveL_smul]
          refine (hr.smul r).congr (by simp) (Eventually.of_forall fun q => ?_)
          simp only [Medium.collision, M.scatter_smul, Pi.smul_apply, smul_eq_mul]
          ring
        · rw [Prod.smul_snd, hp]
          simp only [incoming, Pi.smul_apply, smul_eq_mul]
          have k1 : ∀ q, max (T.c q) 0 * (a * (r * v0 q)) =
              r * (max (T.c q) 0 * (a * v0 q)) := fun q => by ring
          have k2 : ∀ q, max (-T.c q) 0 * (b * (r * vL q)) =
              r * (max (-T.c q) 0 * (b * vL q)) := fun q => by ring
          simp only [k1, k2, integral_const_mul]
          ring }
  obtain ⟨g, hg⟩ := exists_inner_eq_of_bound S
    (A := (T.w0 * a ^ 2 + T.wL * b ^ 2) / 8) (B := 1 / 2 + 1 / (2 * κ)) (by
      rintro p ⟨v, Dv, v0, vL, hv, hr, hp⟩
      rw [hp]
      exact hT.abs_incoming_le M hκ hM a b hv hr)
  obtain ⟨I0, IL, hI⟩ := hT.solution_of_rep M (a := a) (b := b) (g := g)
    fun v Dv v0 vL e hv he => hg (e, _) ⟨v, Dv, v0, vL, hv, he, rfl⟩
  exact ⟨_, _, _, _, hI⟩

/-- **The maximum principle,** when supersolutions are non-negative: a solution stays between
every `lo ≤ 0` and `hi ≥ 0` that enclose the incoming intensities. -/
theorem Solution.mem_Icc (hT : T.Valid) (hm : IsFiniteMeasure T.m) {M : Medium X}
    (hpos : ∀ u Du u0 uL, T.W u Du u0 uL → (∀ᵐ q ∂T.P, 0 ≤ Du q + M.collision u q) →
      (∀ᵐ q ∂T.F, 0 < T.c q → 0 ≤ u0 q) → (∀ᵐ q ∂T.F, T.c q < 0 → 0 ≤ uL q) →
      ∀ᵐ q ∂T.P, 0 ≤ u q)
    {a b lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi)
    {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    ∀ᵐ q ∂T.P, I q ∈ Icc lo hi := by
  have := hT.sFinite_m
  have hone := hT.core_one hm
  have m1 := (hT.core_memLp hone).1
  have key : ∀ r s : ℝ, 0 ≤ r → 0 ≤ r + s * a → 0 ≤ r + s * b →
      ∀ᵐ q ∂T.P, 0 ≤ r + s * I q := fun r s hr hra hrb => by
    have hW := ((hI.mem_W.smul hT s).add hT ((hT.W_of_core hone).smul hT r))
    have h1 := hpos _ _ _ _ hW ?_ ?_ ?_
    · filter_upwards [h1] with q hq
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hq
      linarith
    · filter_upwards [M.collision_add_smul_ae (m := T.m) (hI.mem_W.memLp.const_smul s) m1 r,
        hI.deriv_eq] with q q1 q2
      rw [q1]
      have h2 : M.collision (fun _ => 1) q = M.χa q.1 := by
        simp only [Medium.collision, Medium.χa, M.scatter_const (fun _ => 1)]
        ring
      have h3 : M.collision (s • I) q = s * M.collision I q := by
        simp only [Medium.collision, M.scatter_smul, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h3, q2, Pi.neg_apply]
      nlinarith [mul_nonneg hr (M.χa_nonneg q.1)]
    · filter_upwards [hI.incoming0] with q hq hc
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hq hc]
      linarith
    · filter_upwards [hI.incomingL] with q hq hc
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hq hc]
      linarith
  filter_upwards [key (-lo) 1 (by linarith) (by linarith [ha.1]) (by linarith [hb.1]),
    key hi (-1) hhi (by linarith [ha.2]) (by linarith [hb.2])] with q h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The outgoing traces of a solution are bounded by the incoming intensities. -/
theorem Solution.leaving_le (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    T.w0 * ∫ q, |T.c q| * (I0 q * I0 q) ∂T.F + T.wL * ∫ q, |T.c q| * (IL q * IL q) ∂T.F ≤
      (T.w0 * a ^ 2 + T.wL * b ^ 2) / 2 := by
  have := hT.sFinite_m
  have m0 := hI.mem_W.memLp_trace0
  have mL := hI.mem_W.memLp_traceL
  have h0 := hT.green hI.mem_W hI.mem_W
  have h1 : ∫ q, (I q * DI q + DI q * I q) ∂T.P = -2 * T.energy M I := by
    rw [energy, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hI.deriv_eq] with q hq
    rw [hq, Pi.neg_apply]
    ring
  have hE := hT.energy_nonneg M hI.mem_W.memLp
  have i0 : Integrable (fun q => I0 q * I0 q) T.face := m0.integrable_mul m0
  have iL : Integrable (fun q => IL q * IL q) T.face := mL.integrable_mul mL
  have t0 := hT.integral_c i0
  have tL := hT.integral_c iL
  have habs : ∀ (h : Y × S2 → ℝ), Integrable h T.face → ∫ q, |T.c q| * h q ∂T.F =
      ∫ q, max (T.c q) 0 * h q ∂T.F + ∫ q, max (-T.c q) 0 * h q ∂T.F := fun h hh => by
    rw [← integral_add (hT.integrable_max hh) (hT.integrable_max_neg hh)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    rcases le_total (T.c q) 0 with hc | hc
    · rw [abs_of_nonpos hc, max_eq_right hc, max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg hc, max_eq_left hc, max_eq_right (by linarith)]
      ring
  have z0 : ∫ q, max (T.c q) 0 * (I0 q * I0 q) ∂T.F = a ^ 2 / 4 := by
    have h2 : ∫ q, max (T.c q) 0 * (I0 q * I0 q) ∂T.F = ∫ q, max (T.c q) 0 * a ^ 2 ∂T.F := by
      refine integral_congr_ae ?_
      filter_upwards [hI.incoming0] with q hq
      rcases le_or_gt (T.c q) 0 with hc | hc
      · simp [hc]
      · rw [hq hc]
        ring
    rw [h2, integral_mul_const, hT.integral_max_c]
    ring
  have zL : ∫ q, max (-T.c q) 0 * (IL q * IL q) ∂T.F = b ^ 2 / 4 := by
    have h2 : ∫ q, max (-T.c q) 0 * (IL q * IL q) ∂T.F = ∫ q, max (-T.c q) 0 * b ^ 2 ∂T.F := by
      refine integral_congr_ae ?_
      filter_upwards [hI.incomingL] with q hq
      rcases le_or_gt 0 (T.c q) with hc | hc
      · simp [hc]
      · rw [hq hc]
        ring
    rw [h2, hT.integral_max_neg (fun _ => b ^ 2)]
    have h3 : parity (fun _ : Y × S2 => b ^ 2) = fun _ => b ^ 2 := rfl
    rw [h3, integral_mul_const, hT.integral_max_c]
    ring
  have e0 : ∫ q, T.c q * I0 q * I0 q ∂T.F = ∫ q, T.c q * (I0 q * I0 q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  have eL : ∫ q, T.c q * IL q * IL q ∂T.F = ∫ q, T.c q * (IL q * IL q) ∂T.F :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  rw [h1, e0, eL, t0, tL, z0, zL] at h0
  rw [habs _ i0, habs _ iL, z0, zL]
  linarith

/-- **Existence for every bounded medium.** A valid transport system of finite measure has an
admissible solution for all constant incoming intensities, whatever the medium: vacuum voids,
conservative regions and trapped rays are allowed. The solution stays between every `lo ≤ 0` and
`hi ≥ 0` that enclose the incoming intensities. -/
theorem Valid.exists_solution (hT : T.Valid) (hm : IsFiniteMeasure T.m) (M : Medium X)
    {a b lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) :
    ∃ I DI I0 IL, T.Solution M a b I DI I0 IL ∧ ∀ᵐ q ∂T.P, I q ∈ Icc lo hi := by
  have := hT.sFinite_m
  have hfin : IsFiniteMeasure T.P := by
    have := hT.prob_ν
    exact inferInstanceAs (IsFiniteMeasure (T.m.prod sphereProb))
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  choose I DI I0 IL hI using fun n : ℕ => hT.exists_solution_of_absorbing
    (M.addAbsorption (hδ n)) (hδ n) (M.le_addAbsorption_χa (hδ n)) a b
  have hbd : ∀ n, ∀ᵐ q ∂T.P, I n q ∈ Icc lo hi := fun n =>
    (hI n).mem_Icc hT hm (fun u Du u0 uL hW h1 h2 h3 =>
      hW.nonneg_of_absorbing hT hm _ (hδ n) (M.le_addAbsorption_χa (hδ n)) h1 h2 h3) hlo hhi ha hb
  have hlohi : ∀ s ∈ Icc lo hi, |s| ≤ hi - lo := fun s hs => by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  choose h hrep using fun n => exists_isRep (T := T) 1 (u := 0) MemLp.zero (hI n).mem_W.memLp
    (hI n).mem_W.memLp_trace0 (hI n).mem_W.memLp_traceL
  -- the approximate solutions are bounded
  set R2 : ℝ := (hi - lo) ^ 2 * T.P.real univ + (T.w0 * a ^ 2 + T.wL * b ^ 2) / 2 with hR2
  have hnorm : ∀ n, ‖h n‖ ≤ √R2 := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, (hrep n).inner_eq (hrep n), hT.integral_weight hT.w0_nonneg,
      hT.integral_weight hT.wL_nonneg]
    have h1 : ∫ q, I n q * I n q ∂T.P ≤ (hi - lo) ^ 2 * T.P.real univ := by
      have h2 : ∫ q, I n q * I n q ∂T.P ≤ ∫ _, (hi - lo) ^ 2 ∂T.P := by
        refine integral_mono_ae ((hI n).mem_W.memLp.integrable_mul (hI n).mem_W.memLp)
          (integrable_const _) ?_
        filter_upwards [hbd n] with q hq
        have h3 := hlohi _ hq
        have h4 := abs_nonneg (I n q)
        calc I n q * I n q = |I n q| ^ 2 := by rw [sq_abs]; ring
          _ ≤ (hi - lo) ^ 2 := by gcongr
      rwa [integral_const, smul_eq_mul, mul_comm] at h2
    have h5 := (hI n).leaving_le hT
    simp only [Pi.zero_apply, mul_zero, integral_zero, one_pow, one_mul, zero_add]
    linarith
  -- a weak cluster point
  let Φ : ℕ → WeakDual ℝ T.GraphSpace := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ T.GraphSpace (h n))
  obtain ⟨φ, -, hφ⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ)
    (0 : StrongDual ℝ T.GraphSpace) (√R2)).exists_mapClusterPt (f := atTop) (u := Φ) (by
      rw [le_principal_iff, mem_map]
      refine Eventually.of_forall fun n => ?_
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
      refine le_trans (le_of_eq ?_) (hnorm n)
      exact (InnerProductSpace.toDual ℝ T.GraphSpace).norm_map (h n))
  set g : T.GraphSpace :=
    (InnerProductSpace.toDual ℝ T.GraphSpace).symm (WeakDual.toStrongDual φ) with hg
  have hcl : ∀ (e : T.GraphSpace) (s : Set ℝ), IsClosed s → (∀ᶠ n in atTop, ⟪h n, e⟫ ∈ s) →
      ⟪g, e⟫ ∈ s := fun e s hs hev => by
    have h1 : MapClusterPt (φ e) atTop fun n => ⟪h n, e⟫ :=
      hφ.continuousAt_comp (WeakDual.continuous_eval continuous_id e).continuousAt
    have h2 : ⟪g, e⟫ = φ e := by
      rw [hg, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [h2]
    exact hs.mem_of_mapClusterPt h1 hev
  -- it solves the problem
  have hsol : ∀ v Dv v0 vL e, T.Core v Dv v0 vL →
      T.IsRep 1 e 0 (fun q => M.collision v q - Dv q) (T.leave0 v0) (T.leaveL vL) →
      ⟪g, e⟫ = T.incoming a b v0 vL := fun v Dv v0 vL e hv he => by
    obtain ⟨mv, mD, -, -⟩ := hT.core_memLp hv
    have iv : Integrable v T.P := (hT.core_integrable hv).1
    have mg : MemLp (fun q => M.collision v q - Dv q) 2 T.P :=
      (M.memLp_collision (m := T.m) mv).sub mD
    have h1 : ∀ n : ℕ, ⟪h n, e⟫ - T.incoming a b v0 vL =
        -(1 / ((n : ℝ) + 1) * ∫ q, I n q * v q ∂T.P) := fun n => by
      have mI := (hI n).mem_W.memLp
      rw [inner_eq_leaving hT (hrep n) he, ← (hI n).pairing hT hv, ← integral_const_mul]
      have h2 : ∫ q, I n q * ((M.addAbsorption (hδ n)).collision v q - Dv q) ∂T.P =
          ∫ q, I n q * (M.collision v q - Dv q) ∂T.P +
            ∫ q, 1 / ((n : ℝ) + 1) * (I n q * v q) ∂T.P := by
        rw [← integral_add (mI.integrable_mul_two mg) ((mI.integrable_mul_two mv).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [M.addAbsorption_collision]
        ring
      rw [h2]
      ring
    have h3 : ∀ n : ℕ, |∫ q, I n q * v q ∂T.P| ≤ (hi - lo) * ∫ q, |v q| ∂T.P := fun n => by
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae
        ((hI n).mem_W.memLp.integrable_mul_two mv).abs (iv.abs.const_mul _) ?_)
      filter_upwards [hbd n] with q hq
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hlohi _ hq) (abs_nonneg _)
    have h4 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ((hi - lo) * ∫ q, |v q| ∂T.P)) atTop
        (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        ((hi - lo) * ∫ q, |v q| ∂T.P)
    have h5 : ∀ ε : ℝ, 0 < ε → |⟪g, e⟫ - T.incoming a b v0 vL| ≤ ε := fun ε hε => by
      refine hcl e {s | |s - T.incoming a b v0 vL| ≤ ε}
        (isClosed_le (continuous_id.sub continuous_const).abs continuous_const) ?_
      filter_upwards [h4.eventually (gt_mem_nhds hε)] with n hn
      change |⟪h n, e⟫ - T.incoming a b v0 vL| ≤ ε
      rw [h1 n, abs_neg, abs_mul, abs_of_pos (hδ n)]
      exact (mul_le_mul_of_nonneg_left (h3 n) (hδ n).le).trans hn.le
    have h6 := le_of_forall_pos_le_add (a := |⟪g, e⟫ - T.incoming a b v0 vL|) (b := 0)
      fun ε hε => by simpa using h5 ε hε
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h6)
  obtain ⟨J0, JL, hJ⟩ := hT.solution_of_rep M hsol
  refine ⟨_, _, J0, JL, hJ, ?_⟩
  -- it stays between the bounds
  have mg : MemLp g.fst.snd 2 T.P := Lp.memLp _
  have ig : Integrable g.fst.snd T.P := mg.integrable (by norm_num)
  have hset : ∀ s : Set (X × S2), MeasurableSet s →
      ∫ q in s, g.fst.snd q ∂T.P ∈ Icc (∫ _ in s, lo ∂T.P) (∫ _ in s, hi ∂T.P) := fun s hs => by
    have ms : MemLp (s.indicator fun _ => (1 : ℝ)) 2 T.P :=
      (memLp_const 1).indicator hs.nullMeasurableSet
    obtain ⟨e, he⟩ := exists_isRep (T := T) 1 (u := 0) (u0 := 0) (uL := 0) MemLp.zero ms
      MemLp.zero MemLp.zero
    obtain ⟨γ0, -, h0⟩ := exists_face_rep (Lp.memLp g.snd.fst)
    obtain ⟨γL, -, hL⟩ := exists_face_rep (Lp.memLp g.snd.snd)
    have hrg : T.IsRep 1 g g.fst.fst g.fst.snd γ0 γL :=
      ⟨Eventually.of_forall fun q => by simp, Eventually.of_forall fun q => by simp,
        by filter_upwards [h0] with q hq using by rw [hq, one_mul],
        by filter_upwards [hL] with q hq using by rw [hq, one_mul]⟩
    have hint : ∀ (e' : T.GraphSpace) (w u : X × S2 → ℝ) (u0 uL : Y × S2 → ℝ),
        T.IsRep 1 e' w u u0 uL → ⟪e', e⟫ = ∫ q in s, u q ∂T.P := fun e' w u u0 uL h' => by
      rw [h'.inner_eq he, ← integral_indicator hs]
      simp only [Pi.zero_apply, mul_zero, integral_zero, add_zero, zero_add]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ s <;> simp [hq]
    rw [← hint g _ _ _ _ hrg]
    refine hcl e _ isClosed_Icc (Eventually.of_forall fun n => ?_)
    rw [hint _ _ _ _ _ (hrep n)]
    have iI : Integrable (I n) T.P := (hI n).mem_W.memLp.integrable (by norm_num)
    constructor
    · refine setIntegral_mono_ae (integrable_const _).integrableOn iI.integrableOn ?_
      filter_upwards [hbd n] with q hq using hq.1
    · refine setIntegral_mono_ae iI.integrableOn (integrable_const _).integrableOn ?_
      filter_upwards [hbd n] with q hq using hq.2
  have hle := ae_le_of_forall_setIntegral_le (integrable_const lo) ig
    fun s hs _ => (hset s hs).1
  have hge := ae_le_of_forall_setIntegral_le ig (integrable_const hi)
    fun s hs _ => (hset s hs).2
  filter_upwards [hle, hge] with q h1 h2
  exact ⟨h1, h2⟩

/-- The difference of two solutions with the same incoming intensities solves the problem without
incoming light. -/
theorem Solution.sub (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI J DJ : X × S2 → ℝ}
    {I0 IL J0 JL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL)
    (hJ : T.Solution M a b J DJ J0 JL) :
    T.Solution M 0 0 (I + (-1 : ℝ) • J) (DI + (-1 : ℝ) • DJ) (I0 + (-1 : ℝ) • J0)
      (IL + (-1 : ℝ) • JL) := by
  have := hT.sFinite_m
  refine ⟨hI.mem_W.add hT (hJ.mem_W.smul hT (-1)), ?_, ?_, ?_⟩
  · filter_upwards [hI.deriv_eq, hJ.deriv_eq, M.collision_add_smul_ae (m := T.m)
      hI.mem_W.memLp hJ.mem_W.memLp (-1)] with q q1 q2 q3
    have h1 : (DI + (-1 : ℝ) • DJ) q = -M.collision (I + (-1 : ℝ) • J) q := by
      rw [q3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q1, q2, Pi.neg_apply]
      ring
    rw [h1]
    simp only [Medium.collision, Medium.χs]
    ring
  · filter_upwards [hI.incoming0, hJ.incoming0] with q q1 q2 hc
    simp [q1 hc, q2 hc]
  · filter_upwards [hI.incomingL, hJ.incomingL] with q q1 q2 hc
    simp [q1 hc, q2 hc]

/-- **The traces are unique in every geometry,** trapped rays or not. -/
theorem Solution.trace_unique (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI J DJ : X × S2 → ℝ}
    {I0 IL J0 JL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL)
    (hJ : T.Solution M a b J DJ J0 JL) :
    (0 < T.w0 → ∀ᵐ q ∂T.F, T.c q * I0 q = T.c q * J0 q) ∧
      (0 < T.wL → ∀ᵐ q ∂T.F, T.c q * IL q = T.c q * JL q) := by
  have hd := hI.sub hT hJ
  have h1 := hd.leaving_le hT
  have m0 := hd.mem_W.memLp_trace0
  have mL := hd.mem_W.memLp_traceL
  have hw0 := hT.w0_nonneg
  have hwL := hT.wL_nonneg
  have key : ∀ (w : ℝ) (h : Y × S2 → ℝ), 0 < w → MemLp h 2 T.face →
      w * ∫ q, |T.c q| * (h q * h q) ∂T.F ≤ 0 → ∀ᵐ q ∂T.F, T.c q * h q = 0 :=
    fun w h hw mh hle => by
      have nn : ∀ q, 0 ≤ |T.c q| * (h q * h q) := fun q =>
        mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
      have i1 : Integrable (fun q => |T.c q| * (h q * h q)) T.F :=
        hT.integrable_weight (h := fun q => h q * h q) (mh.integrable_mul mh)
          hT.measurable_c.abs fun q => (abs_abs _).le
      have h2 : ∫ q, |T.c q| * (h q * h q) ∂T.F = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle hw) (integral_nonneg nn)
      filter_upwards [(integral_eq_zero_iff_of_nonneg nn i1).1 h2] with q hq
      have h3 : |T.c q| * (h q * h q) = 0 := hq
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [abs_eq_zero.1 h4, zero_mul]
      · rw [mul_self_eq_zero.1 h4, mul_zero]
  have nn : ∀ h : Y × S2 → ℝ, 0 ≤ ∫ q, |T.c q| * (h q * h q) ∂T.F := fun h =>
    integral_nonneg fun q => mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
  have p0 := mul_nonneg hw0 (nn (I0 + (-1 : ℝ) • J0))
  have pL := mul_nonneg hwL (nn (IL + (-1 : ℝ) • JL))
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · filter_upwards [key _ _ h0 m0 (by linarith)] with q hq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq
    linarith
  · filter_upwards [key _ _ h0 mL (by linarith)] with q hq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq
    linarith

/-- **Uniqueness,** when supersolutions are non-negative. -/
theorem Solution.ae_unique (hT : T.Valid) (hm : IsFiniteMeasure T.m) {M : Medium X}
    (hpos : ∀ u Du u0 uL, T.W u Du u0 uL → (∀ᵐ q ∂T.P, 0 ≤ Du q + M.collision u q) →
      (∀ᵐ q ∂T.F, 0 < T.c q → 0 ≤ u0 q) → (∀ᵐ q ∂T.F, T.c q < 0 → 0 ≤ uL q) →
      ∀ᵐ q ∂T.P, 0 ≤ u q)
    {a b : ℝ} {I DI J DJ : X × S2 → ℝ} {I0 IL J0 JL : Y × S2 → ℝ}
    (hI : T.Solution M a b I DI I0 IL) (hJ : T.Solution M a b J DJ J0 JL) : I =ᵐ[T.P] J := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  filter_upwards [(hI.sub hT hJ).mem_Icc hT hm hpos le_rfl le_rfl h0 h0] with q hq
  have h1 : I q + -1 * J q = 0 := le_antisymm hq.2 hq.1
  linarith

end TransportData

end RadiativeBounds
