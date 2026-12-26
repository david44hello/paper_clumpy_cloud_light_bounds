-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.PrimalDual

/-!
# Absorption in a transport system

Superposition of solutions, reciprocity of the transmitted fluxes, the exponential ceiling of the
absorbed flux, the flux emitted by an isothermal medium, and the sign of the outgoing trace when the
position measure is infinite.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal

namespace RadiativeBounds.TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : TransportData X Y}

/-! ### Superposition -/

/-- Solutions superpose. -/
theorem Solution.add_smul (hT : T.Valid) {M : Medium X} {a b a' b' : ℝ}
    {I DI J DJ : X × S2 → ℝ} {I0 IL J0 JL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL)
    (hJ : T.Solution M a' b' J DJ J0 JL) (s : ℝ) :
    T.Solution M (a + s * a') (b + s * b') (I + s • J) (DI + s • DJ) (I0 + s • J0)
      (IL + s • JL) := by
  have := hT.sFinite_m
  refine ⟨hI.mem_W.add hT (hJ.mem_W.smul hT s), ?_, ?_, ?_⟩
  · filter_upwards [hI.transfer, hJ.transfer,
      M.scatter_add_ae (m := T.m) hI.mem_W.memLp (hJ.mem_W.memLp.const_smul s)] with q h1 h2 h3
    simp only [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M.scatter_smul]
    linear_combination h1 + s * h2
  · filter_upwards [hI.incoming0, hJ.incoming0] with q h1 h2 hq
    simp [h1 hq, h2 hq]
  · filter_upwards [hI.incomingL, hJ.incomingL] with q h1 h2 hq
    simp [h1 hq, h2 hq]

theorem Valid.out0_add_smul (hT : T.Valid) {h k : Y × S2 → ℝ} (hh : MemLp h 2 T.face)
    (hk : MemLp k 2 T.face) (s : ℝ) : T.out0 (h + s • k) = T.out0 h + s * T.out0 k := by
  have i1 := hT.integrable_max_neg (hT.integrable_trace hh)
  have i2 := hT.integrable_max_neg (hT.integrable_trace hk)
  have h1 : ∀ q, max (-T.c q) 0 * (h + s • k) q =
      max (-T.c q) 0 * h q + s * (max (-T.c q) 0 * k q) := fun q => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [out0, h1]
  rw [integral_add i1 (i2.const_mul s), integral_const_mul]
  ring

theorem Valid.outL_add_smul (hT : T.Valid) {h k : Y × S2 → ℝ} (hh : MemLp h 2 T.face)
    (hk : MemLp k 2 T.face) (s : ℝ) : T.outL (h + s • k) = T.outL h + s * T.outL k := by
  have i1 := hT.integrable_max (hT.integrable_trace hh)
  have i2 := hT.integrable_max (hT.integrable_trace hk)
  have h1 : ∀ q, max (T.c q) 0 * (h + s • k) q =
      max (T.c q) 0 * h q + s * (max (T.c q) 0 * k q) := fun q => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [outL, h1]
  rw [integral_add i1 (i2.const_mul s), integral_const_mul]
  ring

/-- The face integral of `c h (P k)` when `k` and `h` are constant on the incoming directions of
the first face. -/
theorem Valid.integral_c_mul_parity0 (hT : T.Valid) {h k : Y × S2 → ℝ} {a b : ℝ}
    (hh : MemLp h 2 T.face) (hk : MemLp k 2 T.face)
    (h1 : ∀ᵐ q ∂T.F, 0 < T.c q → h q = a) (h2 : ∀ᵐ q ∂T.F, 0 < T.c q → k q = b) :
    ∫ q, T.c q * h q * parity k q ∂T.F = a * (T.out0 k / 4) - b * (T.out0 h / 4) := by
  have := hT.prob_ν
  have hp : MemLp (parity k) 2 T.face := hk.comp_measurePreserving hT.flip_face
  have i1 : Integrable (fun q => h q * parity k q) T.face := hh.integrable_mul hp
  have h3 := hT.integral_c i1
  have h4 : ∀ᵐ q ∂T.F, 0 < T.c (q.1, -q.2) → k (q.1, -q.2) = b := ae_reflect h2
  have e1 : ∫ q, max (T.c q) 0 * (h q * parity k q) ∂T.F = a * (T.out0 k / 4) := by
    rw [out0, hT.integral_max_neg, mul_div_cancel_left₀ _ (by norm_num), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1] with q hq
    rcases le_or_gt (T.c q) 0 with h0 | h0
    · simp [h0]
    · simp only [hq h0]
      ring
  have e2 : ∫ q, max (-T.c q) 0 * (h q * parity k q) ∂T.F = b * (T.out0 h / 4) := by
    rw [out0, mul_div_cancel_left₀ _ (by norm_num), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h4] with q hq
    rcases le_or_gt 0 (T.c q) with h0 | h0
    · simp [h0]
    · have h5 : parity k q = b := hq (by rw [hT.c_neg]; exact neg_pos.2 h0)
      simp only [h5]
      ring
  rw [e1, e2] at h3
  rw [← h3]
  exact integral_congr_ae (Eventually.of_forall fun q => mul_assoc _ _ _)

/-- The face integral of `c h (P k)` when `k` and `h` are constant on the incoming directions of
the last face. -/
theorem Valid.integral_c_mul_parityL (hT : T.Valid) {h k : Y × S2 → ℝ} {a b : ℝ}
    (hh : MemLp h 2 T.face) (hk : MemLp k 2 T.face)
    (h1 : ∀ᵐ q ∂T.F, T.c q < 0 → h q = a) (h2 : ∀ᵐ q ∂T.F, T.c q < 0 → k q = b) :
    ∫ q, T.c q * h q * parity k q ∂T.F = b * (T.outL h / 4) - a * (T.outL k / 4) := by
  have := hT.prob_ν
  have hp : MemLp (parity k) 2 T.face := hk.comp_measurePreserving hT.flip_face
  have i1 : Integrable (fun q => h q * parity k q) T.face := hh.integrable_mul hp
  have h3 := hT.integral_c i1
  have h4 : ∀ᵐ q ∂T.F, T.c (q.1, -q.2) < 0 → k (q.1, -q.2) = b := ae_reflect h2
  have e1 : ∫ q, max (T.c q) 0 * (h q * parity k q) ∂T.F = b * (T.outL h / 4) := by
    rw [outL, mul_div_cancel_left₀ _ (by norm_num), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h4] with q hq
    rcases le_or_gt (T.c q) 0 with h0 | h0
    · simp [h0]
    · have h5 : parity k q = b := hq (by rw [hT.c_neg]; exact neg_neg_iff_pos.2 h0)
      simp only [h5]
      ring
  have e2 : ∫ q, max (-T.c q) 0 * (h q * parity k q) ∂T.F = a * (T.outL k / 4) := by
    have h6 := hT.integral_max_neg (parity k)
    have h7 : parity (parity k) = k := funext fun q => by simp [RadiativeBounds.parity]
    rw [h7] at h6
    rw [outL, mul_div_cancel_left₀ _ (by norm_num), ← h6, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1] with q hq
    rcases le_or_gt 0 (T.c q) with h0 | h0
    · simp [h0]
    · simp only [hq h0]
      ring
  rw [e1, e2] at h3
  rw [← h3]
  exact integral_congr_ae (Eventually.of_forall fun q => mul_assoc _ _ _)

/-- **Reciprocity.** For two solutions in the same medium, the collision terms of `I` and `P J`
cancel. -/
theorem Solution.reciprocity (hT : T.Valid) {M : Medium X} {a b a' b' : ℝ}
    {I DI J DJ : X × S2 → ℝ} {I0 IL J0 JL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL)
    (hJ : T.Solution M a' b' J DJ J0 JL) :
    T.wL * (b' * (T.outL IL / 4) - b * (T.outL JL / 4)) =
      T.w0 * (a * (T.out0 J0 / 4) - a' * (T.out0 I0 / 4)) := by
  have := hT.sFinite_m
  have h1 := hT.green hI.mem_W (hJ.mem_W.parity hT)
  rw [hT.integral_c_mul_parity0 hI.mem_W.memLp_trace0 hJ.mem_W.memLp_trace0 hI.incoming0
    hJ.incoming0, hT.integral_c_mul_parityL hI.mem_W.memLp_traceL hJ.mem_W.memLp_traceL
    hI.incomingL hJ.incomingL] at h1
  have hp : MemLp (parity J) 2 T.P := memLp_parity hJ.mem_W.memLp
  have h2 := M.integral_collision_mul_comm (m := T.m) hI.mem_W.memLp hp
  have i1 : Integrable (fun q => I q * M.collision (parity J) q) T.P :=
    hI.mem_W.memLp.integrable_mul (M.memLp_collision (m := T.m) hp)
  have i2 : Integrable (fun q => M.collision I q * parity J q) T.P :=
    (M.memLp_collision (m := T.m) hI.mem_W.memLp).integrable_mul hp
  have h3 : ∫ q, (I q * -parity DJ q + DI q * parity J q) ∂T.P = 0 := by
    have h4 : ∫ q, (I q * -parity DJ q + DI q * parity J q) ∂T.P =
        ∫ q, (I q * M.collision (parity J) q - M.collision I q * parity J q) ∂T.P := by
      refine integral_congr_ae ?_
      have h5 : ∀ᵐ q ∂T.P, DJ (q.1, -q.2) = (-M.collision J) (q.1, -q.2) :=
        ae_reflect hJ.deriv_eq
      filter_upwards [hI.deriv_eq, h5] with q q1 q2
      have q3 : parity DJ q = -M.collision (parity J) q := by
        rw [M.collision_parity]
        exact q2
      rw [q1, q3, Pi.neg_apply]
      ring
    rw [h4, integral_sub i1 i2]
    exact sub_eq_zero.2 h2
  rw [h3] at h1
  linarith

/-! ### The exponential ceiling -/

/-- The logarithm `ln (s + ε)`, continued linearly for `s < 0`. -/
def logExt (ε s : ℝ) : ℝ := Real.log (max s 0 + ε) + min s 0 / ε

section LogExt

variable {ε : ℝ}

theorem logExt_of_nonneg {s : ℝ} (hs : 0 ≤ s) : logExt ε s = Real.log (s + ε) := by
  simp [logExt, hs]

theorem logExt_of_nonpos {s : ℝ} (hs : s ≤ 0) : logExt ε s = Real.log ε + s / ε := by
  simp [logExt, hs]

theorem hasDerivAt_logExt (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (logExt ε) (1 / (max s 0 + ε)) s := by
  have hp : ∀ {s : ℝ}, 0 ≤ s → HasDerivAt (fun s : ℝ => Real.log (s + ε)) (1 / (s + ε)) s :=
    fun {s} hs => by
      have := ((hasDerivAt_id s).add_const ε).log (by simp only [id]; positivity)
      simpa using this
  have hn : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.log ε + s / ε) (1 / ε) s := fun s =>
    ((hasDerivAt_id s).div_const ε).const_add _
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_right h.le, zero_add]
    refine (hn s).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx using logExt_of_nonpos (le_of_lt hx)
  · subst h
    have h1 : HasDerivWithinAt (logExt ε) (1 / (max (0 : ℝ) 0 + ε)) (Iic 0) 0 := by
      rw [max_self, zero_add]
      exact (hn 0).hasDerivWithinAt.congr (fun x hx => logExt_of_nonpos hx)
        (logExt_of_nonpos le_rfl)
    have h2 : HasDerivWithinAt (logExt ε) (1 / (max (0 : ℝ) 0 + ε)) (Ici 0) 0 := by
      rw [max_self]
      exact (hp le_rfl).hasDerivWithinAt.congr (fun x hx => logExt_of_nonneg hx)
        (logExt_of_nonneg le_rfl)
    simpa [Iic_union_Ici] using h1.union h2
  · rw [max_eq_left h.le]
    refine (hp h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx using logExt_of_nonneg (le_of_lt hx)

theorem deriv_logExt (hε : 0 < ε) : deriv (logExt ε) = fun s => 1 / (max s 0 + ε) :=
  funext fun s => (hasDerivAt_logExt hε s).deriv

theorem contDiff_logExt (hε : 0 < ε) : ContDiff ℝ 1 (logExt ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_logExt hε s).differentiableAt, ?_⟩
  rw [deriv_logExt hε]
  refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
  have := le_max_right s 0
  positivity

theorem lipschitz_deriv_logExt (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / ε ^ 2)) (deriv (logExt ε)) := by
  rw [deriv_logExt hε]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hx := le_max_right x 0
  have hy := le_max_right y 0
  have h1 : |max y 0 - max x 0| ≤ |x - y| := by
    rw [abs_sub_comm x y]
    simpa using abs_max_sub_max_le_max y 0 x 0
  have h2 : 1 / (max x 0 + ε) - 1 / (max y 0 + ε) =
      (max y 0 - max x 0) * (1 / ((max x 0 + ε) * (max y 0 + ε))) := by
    have : max x 0 + ε ≠ 0 := by positivity
    have : max y 0 + ε ≠ 0 := by positivity
    field_simp
    ring
  have h3 : 1 / ((max x 0 + ε) * (max y 0 + ε)) ≤ 1 / ε ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hε.le (by positivity)
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((max x 0 + ε) * (max y 0 + ε))), mul_comm]
  exact mul_le_mul h3 h1 (abs_nonneg _) (by positivity)

/-- The graph of the concave function lies below its tangents. -/
theorem logExt_le_tangent (hε : 0 < ε) (s t : ℝ) :
    logExt ε t ≤ logExt ε s + 1 / (max s 0 + ε) * (t - s) := by
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → Real.log y ≤ Real.log x + 1 / x * (y - x) := by
    intro x y hx hy
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h1
    have h2 : 1 / x * (y - x) = y / x - 1 := by
      field_simp
    linarith
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, logExt_of_nonneg hs]
    have hsε : 0 < s + ε := by positivity
    rcases le_total 0 t with ht | ht
    · rw [logExt_of_nonneg ht]
      have h1 := key hsε (by positivity : 0 < t + ε)
      rwa [add_sub_add_right_eq_sub] at h1
    · rw [logExt_of_nonpos ht]
      have h1 := key hsε hε
      have h2 : t / ε ≤ t / (s + ε) := by
        rw [div_le_div_iff₀ hε hsε]
        nlinarith [mul_nonneg hs (neg_nonneg.2 ht)]
      have h3 : 1 / (s + ε) * (t - s) = 1 / (s + ε) * (ε - (s + ε)) + t / (s + ε) := by ring
      linarith
  · rw [max_eq_right hs, zero_add, logExt_of_nonpos hs]
    rcases le_total 0 t with ht | ht
    · rw [logExt_of_nonneg ht]
      have h1 := key hε (by positivity : 0 < t + ε)
      have h2 : s / ε + 1 / ε * (t - s) = 1 / ε * (t + ε - ε) := by ring
      linarith
    · rw [logExt_of_nonpos ht]
      refine le_of_eq ?_
      ring

theorem memLp_logExt {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (hε : 0 < ε) {f : Z → ℝ} (hf : MemLp f 2 μ) : MemLp (fun q => logExt ε (f q)) 2 μ := by
  have h1 : MemLp (fun q => |Real.log ε| + 1 / ε * |f q|) 2 μ :=
    (memLp_const _).add (hf.norm.const_mul _)
  refine h1.mono' ((contDiff_logExt hε).continuous.comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  have h2 := logExt_le_tangent hε 0 (f q)
  have h3 := logExt_le_tangent hε (f q) 0
  rw [logExt_of_nonneg le_rfl, max_self, zero_add, sub_zero] at h2
  rw [logExt_of_nonneg le_rfl, zero_add] at h3
  have h4 : |1 / (max (f q) 0 + ε) * (0 - f q)| ≤ 1 / ε * |f q| := by
    have h0 := le_max_right (f q) 0
    rw [abs_mul, zero_sub, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hε (by linarith)) (abs_nonneg _)
  have h5 : 1 / ε * f q ≤ 1 / ε * |f q| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  rw [Real.norm_eq_abs, abs_le]
  rw [abs_le] at h4
  constructor
  · linarith [neg_abs_le (Real.log ε), h4.2]
  · linarith [le_abs_self (Real.log ε)]

end LogExt

/-- Scattering of the logarithm: Jensen's inequality for the phase function. -/
theorem scatter_logExt_le (M : Medium X) {m : Measure X} [SFinite m] {ε : ℝ} (hε : 0 < ε)
    {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    ∀ᵐ q ∂(m.prod sphereProb), M.scatter (fun q => logExt ε (f q)) q ≤
      logExt ε (f q) + 1 / (max (f q) 0 + ε) * (M.scatter f q - f q) := by
  have hSf := M.aestronglyMeasurable_scatter hf.aestronglyMeasurable
  have hG : AEStronglyMeasurable (fun q => logExt ε (f q)) (m.prod sphereProb) :=
    (contDiff_logExt hε).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hSG := M.aestronglyMeasurable_scatter hG
  -- the exceptional set is measurable, up to null sets
  set d : X × S2 → ℝ := fun q => logExt ε (f q) + 1 / (max (f q) 0 + ε) * (M.scatter f q - f q)
    - M.scatter (fun q => logExt ε (f q)) q with hd
  have hdm : AEStronglyMeasurable d (m.prod sphereProb) := by
    refine (hG.add (AEStronglyMeasurable.mul ?_ (hSf.sub hf.aestronglyMeasurable))).sub hSG
    have hc : Continuous fun s : ℝ => 1 / (max s 0 + ε) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
      have := le_max_right s 0
      positivity
    exact hc.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hdm' : AEStronglyMeasurable (fun q => max (d q) 0) (m.prod sphereProb) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hdm
  suffices h : d =ᵐ[m.prod sphereProb] fun q => max (d q) 0 by
    filter_upwards [h] with q hq
    have : 0 ≤ d q := hq ▸ le_max_right _ _
    simp only [hd] at this
    linarith
  refine Medium.ae_eq_of_ae_ae hdm hdm' ?_
  filter_upwards [Medium.memLp_slice hf] with x hx
  have hx' : MemLp (fun Ω => logExt ε (f (x, Ω))) 2 sphereProb := memLp_logExt hε hx
  filter_upwards [(M.isPhase x).ae_integrable (hx.integrable one_le_two),
    (M.isPhase x).ae_integrable (hx'.integrable one_le_two)] with Ω h1 h2
  rw [eq_comm, max_eq_left_iff]
  have h3 : ∫ Ω' : S2, M.p x ⟪(Ω : E3), (Ω' : E3)⟫ *
      (logExt ε (f (x, Ω)) + 1 / (max (f (x, Ω)) 0 + ε) * (f (x, Ω') - f (x, Ω))) ∂sphereProb =
      logExt ε (f (x, Ω)) + 1 / (max (f (x, Ω)) 0 + ε) * (M.scatter f (x, Ω) - f (x, Ω)) := by
    set A := logExt ε (f (x, Ω))
    set B := 1 / (max (f (x, Ω)) 0 + ε)
    have h4 : ∀ Ω' : S2, M.p x ⟪(Ω : E3), (Ω' : E3)⟫ * (A + B * (f (x, Ω') - f (x, Ω))) =
        (A - B * f (x, Ω)) * M.p x ⟪(Ω : E3), (Ω' : E3)⟫
          + B * (M.p x ⟪(Ω : E3), (Ω' : E3)⟫ * f (x, Ω')) := fun Ω' => by ring
    simp only [h4]
    rw [integral_add (((M.isPhase x).integrable_inner Ω).const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul, M.integral_p]
    simp only [Medium.scatter]
    ring
  have h5 : M.scatter (fun q => logExt ε (f q)) (x, Ω) ≤
      logExt ε (f (x, Ω)) + 1 / (max (f (x, Ω)) 0 + ε) * (M.scatter f (x, Ω) - f (x, Ω)) := by
    rw [← h3]
    refine integral_mono h2 ?_ fun Ω' => ?_
    · refine ((((M.isPhase x).integrable_inner Ω).const_mul (logExt ε (f (x, Ω))
        - 1 / (max (f (x, Ω)) 0 + ε) * f (x, Ω))).add
          (h1.const_mul (1 / (max (f (x, Ω)) 0 + ε)))).congr (Eventually.of_forall fun Ω' => ?_)
      simp only [Pi.add_apply]
      ring
    · exact mul_le_mul_of_nonneg_left (logExt_le_tangent hε _ _)
        ((M.isPhase x).nonneg_inner Ω Ω')
  simp only [hd]
  linarith

/-- The logarithm along the rays loses at most the absorption depth. -/
theorem Solution.log_balance (hT : T.Valid) (hm : IsFiniteMeasure T.m) {M : Medium X} {a b : ℝ}
    {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) {ε : ℝ}
    (hε : 0 < ε) :
    -(∫ q, M.χa q.1 ∂T.P) ≤ T.wL * (∫ q, T.c q * logExt ε (IL q) ∂T.F)
        - T.w0 * ∫ q, T.c q * logExt ε (I0 q) ∂T.F := by
  have := hT.sFinite_m
  have hfin : IsFiniteMeasure T.P := by
    unfold P
    infer_instance
  have h1 := hT.renorm hm hI.mem_W (contDiff_logExt hε) (lipschitz_deriv_logExt hε)
    (hT.core_one hm)
  simp only [mul_zero, mul_one, zero_add, deriv_logExt hε] at h1
  rw [← h1]
  have hG : MemLp (fun q => logExt ε (I q)) 2 T.P := memLp_logExt hε hI.mem_W.memLp
  obtain ⟨i1, i2, h2⟩ := integral_χs_scatter hT hm M hG
  obtain ⟨C, hC⟩ := M.χ_bounded
  have hχa : Integrable (fun q : X × S2 => M.χa q.1) T.P := by
    refine Integrable.of_bound ((((measurable_const.sub M.measurable_ω₀).mul
      M.measurable_χ).comp measurable_fst).aestronglyMeasurable) C (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (M.χa_nonneg _)]
    refine (mul_le_of_le_one_left (M.χ_nonneg _) ?_).trans (hC _)
    linarith [(M.ω₀_mem q.1).1]
  have h3 : -(∫ q, M.χa q.1 ∂T.P) = ∫ q, (-M.χa q.1 +
      (M.χs q.1 * M.scatter (fun q => logExt ε (I q)) q - M.χs q.1 * logExt ε (I q))) ∂T.P := by
    have i3 : Integrable (fun q => -M.χa q.1) T.P := hχa.neg
    have i4 : Integrable (fun q => M.χs q.1 * M.scatter (fun q => logExt ε (I q)) q
      - M.χs q.1 * logExt ε (I q)) T.P := i1.sub i2
    rw [integral_add i3 i4, integral_neg, integral_sub i1 i2, h2, sub_self, add_zero]
  rw [h3]
  have hGc : Continuous fun s : ℝ => 1 / (max s 0 + ε) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
    have := le_max_right s 0
    positivity
  have hb : ∀ s : ℝ, |1 / (max s 0 + ε)| ≤ 1 / ε := fun s => by
    have h0 := le_max_right s 0
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hε (by linarith)
  refine integral_mono_ae (hχa.neg.add (i1.sub i2)) ?_ ?_
  · have h4 : Integrable DI T.P := hI.mem_W.memLp_deriv.integrable one_le_two
    exact h4.bdd_mul (c := 1 / ε) (hGc.comp_aestronglyMeasurable
      hI.mem_W.memLp.aestronglyMeasurable) (Eventually.of_forall fun q => hb _)
  · filter_upwards [hI.deriv_eq, scatter_logExt_le M (m := T.m) hε hI.mem_W.memLp] with q q1 q2
    have h0 := le_max_right (I q) 0
    set B := 1 / (max (I q) 0 + ε) with hB
    have hB0 : 0 < B := by positivity
    have h5 : B * I q ≤ 1 := by
      rw [hB, one_div, inv_mul_le_iff₀ (by positivity)]
      linarith [le_max_left (I q) 0]
    have h6 := mul_le_mul_of_nonneg_left q2 (M.χs_nonneg q.1)
    have h7 := mul_le_mul_of_nonneg_left h5 (M.χa_nonneg q.1)
    change -M.χa q.1 + (_ - _) ≤ B * DI q
    rw [q1, Pi.neg_apply]
    have h8 : B * -M.collision I q =
        -(M.χa q.1 * (B * I q)) + M.χs q.1 * (B * (M.scatter I q - I q)) := by
      simp only [Medium.collision, Medium.χa, Medium.χs]
      ring
    rw [h8]
    linarith

/-- **The exponential ceiling.** With unit incoming intensity on both faces the mean outgoing flux
is at least `exp (-2 τ_a)`. -/
theorem Solution.exp_le_mean_out (hT : T.Valid) (hm : IsFiniteMeasure T.m) (hw0 : T.w0 = 1)
    (hwL : T.wL = 1) {M : Medium X} {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ}
    (hI : T.Solution M 1 1 I DI I0 IL) :
    Real.exp (-2 * ∫ q, M.χa q.1 ∂T.P) ≤ (T.out0 I0 + T.outL IL) / 2 := by
  have hfin := hT.isFiniteMeasure_face
  have := hT.prob_ν
  set τ := ∫ q, M.χa q.1 ∂T.P with hτ
  set r := (T.out0 I0 + T.outL IL) / 2 with hr
  -- Jensen's inequality for the outgoing flux
  have key : ∀ ε : ℝ, 0 < ε → Real.log (1 + ε) - 2 * τ ≤ logExt ε r := by
    intro ε hε
    have h1 := hI.log_balance hT hm hε
    rw [hw0, hwL, one_mul, one_mul] at h1
    have g0 := hT.integrable_trace (memLp_logExt hε hI.mem_W.memLp_trace0)
    have gL := hT.integrable_trace (memLp_logExt hε hI.mem_W.memLp_traceL)
    have m0 := hT.integrable_trace hI.mem_W.memLp_trace0
    have mL := hT.integrable_trace hI.mem_W.memLp_traceL
    rw [hT.integral_c g0, hT.integral_c gL] at h1
    have hG1 : logExt ε 1 = Real.log (1 + ε) := logExt_of_nonneg zero_le_one
    have e0 : ∫ q, max (T.c q) 0 * logExt ε (I0 q) ∂T.F = Real.log (1 + ε) / 4 := by
      have h2 : ∫ q, max (T.c q) 0 * logExt ε (I0 q) ∂T.F =
          ∫ q, max (T.c q) 0 * Real.log (1 + ε) ∂T.F := by
        refine integral_congr_ae ?_
        filter_upwards [hI.incoming0] with q hq
        rcases le_or_gt (T.c q) 0 with h | h
        · simp [h]
        · rw [hq h, hG1]
      rw [h2, integral_mul_const, hT.integral_max_c]
      ring
    have eL : ∫ q, max (-T.c q) 0 * logExt ε (IL q) ∂T.F = Real.log (1 + ε) / 4 := by
      have h2 : ∫ q, max (-T.c q) 0 * logExt ε (IL q) ∂T.F =
          ∫ q, max (-T.c q) 0 * Real.log (1 + ε) ∂T.F := by
        refine integral_congr_ae ?_
        filter_upwards [hI.incomingL] with q hq
        rcases le_or_gt 0 (T.c q) with h | h
        · simp [h]
        · rw [hq h, hG1]
      have h3 := hT.integral_max_neg fun _ => Real.log (1 + ε)
      rw [h2, h3]
      simp only [RadiativeBounds.parity]
      rw [integral_mul_const, hT.integral_max_c]
      ring
    set B := 1 / (max r 0 + ε) with hB
    have hmc : ∫ q, max (-T.c q) 0 ∂T.F = 1 / 4 := by
      have h3 := hT.integral_max_neg fun _ => (1 : ℝ)
      simp only [RadiativeBounds.parity, mul_one] at h3
      rw [h3, hT.integral_max_c]
    have hlin : ∀ x, logExt ε x ≤ (logExt ε r - B * r) + B * x := fun x => by
      have := logExt_le_tangent hε r x
      linarith
    have ic : Integrable (fun q => max (T.c q) 0) T.F := by
      simpa using hT.integrable_max (integrable_const (1 : ℝ))
    have ic' : Integrable (fun q => max (-T.c q) 0) T.F := by
      simpa using hT.integrable_max_neg (integrable_const (1 : ℝ))
    have b0 : ∫ q, max (-T.c q) 0 * logExt ε (I0 q) ∂T.F ≤
        (logExt ε r - B * r) * (1 / 4) + B * (T.out0 I0 / 4) := by
      have h4 : (logExt ε r - B * r) * (1 / 4) + B * (T.out0 I0 / 4) =
          ∫ q, ((logExt ε r - B * r) * max (-T.c q) 0
            + B * (max (-T.c q) 0 * I0 q)) ∂T.F := by
        rw [integral_add (ic'.const_mul _) ((hT.integrable_max_neg m0).const_mul _),
          integral_const_mul, integral_const_mul, hmc, out0, mul_div_cancel_left₀ _ (by norm_num)]
      rw [h4]
      refine integral_mono (hT.integrable_max_neg g0)
        ((ic'.const_mul _).add ((hT.integrable_max_neg m0).const_mul _)) fun q => ?_
      have h5 := mul_le_mul_of_nonneg_left (hlin (I0 q)) (le_max_right (-T.c q) 0)
      simp only
      linarith
    have bL : ∫ q, max (T.c q) 0 * logExt ε (IL q) ∂T.F ≤
        (logExt ε r - B * r) * (1 / 4) + B * (T.outL IL / 4) := by
      have h4 : (logExt ε r - B * r) * (1 / 4) + B * (T.outL IL / 4) =
          ∫ q, ((logExt ε r - B * r) * max (T.c q) 0
            + B * (max (T.c q) 0 * IL q)) ∂T.F := by
        rw [integral_add (ic.const_mul _) ((hT.integrable_max mL).const_mul _),
          integral_const_mul, integral_const_mul, hT.integral_max_c, outL,
          mul_div_cancel_left₀ _ (by norm_num)]
      rw [h4]
      refine integral_mono (hT.integrable_max gL)
        ((ic.const_mul _).add ((hT.integrable_max mL).const_mul _)) fun q => ?_
      have h5 := mul_le_mul_of_nonneg_left (hlin (IL q)) (le_max_right (T.c q) 0)
      simp only
      linarith
    rw [e0, eL] at h1
    have h6 : B * (T.out0 I0 / 4) + B * (T.outL IL / 4) = B * r / 2 := by
      rw [hr]
      ring
    linarith
  -- the limit `ε → 0`
  have key2 : ∀ ε : ℝ, 0 < ε → Real.exp (-2 * τ) ≤ max r 0 + ε := by
    intro ε hε
    have h1 := key ε hε
    have h2 : logExt ε r ≤ Real.log (max r 0 + ε) := by
      have : min r 0 / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) hε.le
      rw [logExt]
      linarith
    have h3 : -2 * τ ≤ Real.log (max r 0 + ε) := by
      have := Real.log_nonneg (by linarith : 1 ≤ 1 + ε)
      linarith
    have h0 := le_max_right r 0
    exact (Real.le_log_iff_exp_le (by positivity)).1 h3
  have h4 : Real.exp (-2 * τ) ≤ max r 0 := le_of_forall_pos_le_add key2
  rcases le_max_iff.1 h4 with h | h
  · exact h
  · exact absurd h (not_le.2 (Real.exp_pos _))

/-! ### Emission -/

/-- The flux that leaves an isothermal medium, from the solution with unit incoming intensity on
both faces: Green's identity for the emission and the reflected solution. -/
theorem emission_flux (hT : T.Valid) {M : Medium X} {B : ℝ}
    {I DI E DE : X × S2 → ℝ} {I0 IL E0 EL : Y × S2 → ℝ} (hI : T.Solution M 1 1 I DI I0 IL)
    (hE : T.W E DE E0 EL)
    (htr : ∀ᵐ q ∂T.P, DE q + M.χ q.1 * E q = M.χs q.1 * M.scatter E q + M.χa q.1 * B)
    (h0 : ∀ᵐ q ∂T.F, 0 < T.c q → E0 q = 0) (hL : ∀ᵐ q ∂T.F, T.c q < 0 → EL q = 0)
    (hm : IsFiniteMeasure T.m) :
    T.wL * T.outL EL + T.w0 * T.out0 E0 =
      B * (T.w0 * (1 - T.out0 I0) + T.wL * (1 - T.outL IL)) := by
  have := hT.sFinite_m
  have hfin : IsFiniteMeasure T.P := by
    unfold P
    infer_instance
  have h1 := hT.green hE (hI.mem_W.parity hT)
  rw [hT.integral_c_mul_parity0 hE.memLp_trace0 hI.mem_W.memLp_trace0 h0 hI.incoming0,
    hT.integral_c_mul_parityL hE.memLp_traceL hI.mem_W.memLp_traceL hL hI.incomingL] at h1
  have hp : MemLp (parity I) 2 T.P := memLp_parity hI.mem_W.memLp
  have h2 := M.integral_collision_mul_comm (m := T.m) hE.memLp hp
  have i1 : Integrable (fun q => E q * M.collision (parity I) q) T.P :=
    hE.memLp.integrable_mul (M.memLp_collision (m := T.m) hp)
  have i2 : Integrable (fun q => M.collision E q * parity I q) T.P :=
    (M.memLp_collision (m := T.m) hE.memLp).integrable_mul hp
  have i3 : Integrable (fun q => M.χa q.1 * parity I q) T.P := by
    obtain ⟨C, hC⟩ := M.χ_bounded
    refine (hp.integrable one_le_two).bdd_mul (c := C) (((measurable_const.sub
      M.measurable_ω₀).mul M.measurable_χ).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
    change |M.χa q.1| ≤ C
    rw [abs_of_nonneg (M.χa_nonneg _)]
    refine (mul_le_of_le_one_left (M.χ_nonneg _) ?_).trans (hC _)
    linarith [(M.ω₀_mem q.1).1]
  have h3 : ∫ q, (E q * -parity DI q + DE q * parity I q) ∂T.P =
      B * ∫ q, M.χa q.1 * I q ∂T.P := by
    have h4 : ∫ q, (E q * -parity DI q + DE q * parity I q) ∂T.P =
        ∫ q, ((E q * M.collision (parity I) q - M.collision E q * parity I q)
          + B * (M.χa q.1 * parity I q)) ∂T.P := by
      refine integral_congr_ae ?_
      have h5 : ∀ᵐ q ∂T.P, DI (q.1, -q.2) = (-M.collision I) (q.1, -q.2) :=
        ae_reflect hI.deriv_eq
      filter_upwards [htr, h5] with q q1 q2
      have q3 : parity DI q = -M.collision (parity I) q := by
        rw [M.collision_parity]
        exact q2
      have q4 : DE q = -M.collision E q + M.χa q.1 * B := by
        simp only [Medium.collision, Medium.χs] at q1 ⊢
        linear_combination q1
      rw [q3, q4]
      ring
    have h6 : ∫ q, M.χa q.1 * parity I q ∂T.P = ∫ q, M.χa q.1 * I q ∂T.P := by
      rw [P, ← integral_parity T.m fun q => M.χa q.1 * I q]
      rfl
    have i12 : Integrable (fun q => E q * M.collision (parity I) q
      - M.collision E q * parity I q) T.P := i1.sub i2
    rw [h4, integral_add i12 (i3.const_mul B), integral_sub i1 i2, integral_const_mul, h6]
    have h7 : ∫ q, E q * M.collision (parity I) q ∂T.P =
      ∫ q, M.collision E q * parity I q ∂T.P := h2
    rw [h7]
    ring
  have h8 := hI.flux_balance hT hm
  rw [h3, ← h8] at h1
  linarith

/-! ### The sign of the outgoing trace for an infinite position measure -/

theorem abs_negSq_sub_le (x y : ℝ) : |negSq x - negSq y| ≤ |x - y| * (|x| + |y|) := by
  have h1 : |min x 0 - min y 0| ≤ |x - y| := by
    simpa using abs_min_sub_min_le_max x 0 y 0
  have h2 : ∀ z : ℝ, |min z 0| ≤ |z| := fun z => by
    rcases le_total z 0 with h | h <;> simp [h]
  have h3 : negSq x - negSq y = (min x 0 - min y 0) * (min x 0 + min y 0) := by
    simp only [negSq]
    ring
  rw [h3, abs_mul]
  exact mul_le_mul h1 ((abs_add_le _ _).trans (add_le_add (h2 x) (h2 y))) (abs_nonneg _)
    (abs_nonneg _)

theorem abs_deriv_negSq_sub_le (x y : ℝ) : |deriv negSq x - deriv negSq y| ≤ 2 * |x - y| := by
  have h := lipschitz_deriv_negSq.dist_le_mul x y
  simpa [Real.dist_eq] using h

theorem abs_deriv_negSq_le (x : ℝ) : |deriv negSq x| ≤ 2 * |x| := by
  have h := abs_deriv_negSq_sub_le x 0
  have h0 : deriv negSq 0 = 0 := by simp [deriv_negSq]
  simpa [h0] using h

theorem memLp_deriv_negSq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f : Z → ℝ}
    (hf : MemLp f 2 μ) : MemLp (fun q => deriv negSq (f q)) 2 μ := by
  refine hf.of_le_mul (c := 2)
    (lipschitz_deriv_negSq.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun q => ?_)
  exact abs_deriv_negSq_le _

/-- `∫ N(fₙ) w → ∫ N(f) w` for the renormalization `N(s) = min(s, 0)²`, without a finite
measure. -/
theorem tendsto_integral_negSq_mul {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f : Z → ℝ}
    {fn : ℕ → Z → ℝ} (hf : MemLp f 2 μ) (hfn : ∀ n, MemLp (fn n) 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0))
    {w : Z → ℝ} (hw : AEStronglyMeasurable w μ) {K : ℝ} (hK : ∀ᵐ x ∂μ, |w x| ≤ K) :
    Tendsto (fun n => ∫ x, negSq (fn n x) * w x ∂μ) atTop (𝓝 (∫ x, negSq (f x) * w x ∂μ)) := by
  have hint : ∀ {h : Z → ℝ}, MemLp h 2 μ → Integrable (fun x => negSq (h x) * w x) μ :=
    fun hh => (integrable_negSq hh).mul_bdd (c := K) hw hK
  have habs : ∀ n, MemLp (fun x => |fn n x - f x|) 2 μ := fun n => ((hfn n).sub hf).norm
  have hb : MemLp (fun x => 2 * |f x|) 2 μ := hf.norm.const_mul _
  have hbn : ∀ n, MemLp (fun x => 2 * |f x| + |fn n x - f x|) 2 μ := fun n => hb.add (habs n)
  have hlim : Tendsto (fun n => K * ∫ x, |fn n x - f x| * (2 * |f x| + |fn n x - f x|) ∂μ)
      atTop (𝓝 0) := by
    have h2 := tendsto_integral_mul (μ := μ) (f := fun _ => (0 : ℝ)) (MemLp.zero') hb habs hbn
      (tendsto_eLpNorm_of_le_mul 1 (fun n => ((habs n).sub MemLp.zero').aestronglyMeasurable)
        (fun n => by filter_upwards with x; simp) h1)
      (tendsto_eLpNorm_of_le_mul 1 (fun n => ((hbn n).sub hb).aestronglyMeasurable)
        (fun n => by filter_upwards with x; simp) h1)
    simpa using h2.const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [← integral_sub (hint (hfn n)) (hint hf), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((habs n).integrable_mul (hbn n)).const_mul K) ?_
  filter_upwards [hK] with x hx
  have h3 := abs_negSq_sub_le (fn n x) (f x)
  have h4 : |fn n x| + |f x| ≤ 2 * |f x| + |fn n x - f x| := by
    have := abs_sub_abs_le_abs_sub (fn n x) (f x)
    linarith
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul hx (h3.trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))) (abs_nonneg _)
    ((abs_nonneg _).trans hx)

/-- The chain rule for `N(s) = min(s, 0)²`, tested against a core function, for an arbitrary
position measure. -/
theorem Valid.renorm_negSq (hT : T.Valid) {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ}
    (hu : T.W u Du u0 uL) {v Dv : X × S2 → ℝ} {v0 vL : Y × S2 → ℝ} (hv : T.Core v Dv v0 vL) :
    ∫ q, negSq (u q) * Dv q ∂T.P + ∫ q, deriv negSq (u q) * (Du q * v q) ∂T.P =
      T.wL * (∫ q, T.c q * negSq (uL q) * vL q ∂T.F)
        - T.w0 * ∫ q, T.c q * negSq (u0 q) * v0 q ∂T.F := by
  obtain ⟨w, Dw, w0, wL, hc, h1, h2, h3, h4⟩ := hT.strong_of_W hu
  have hmem := fun n => hT.core_memLp (hc n)
  obtain ⟨g1, g2, g3, g4⟩ := hT.core_memLp hv
  obtain ⟨K, hK, hK'⟩ := hT.core_bounded hv
  have hKf : ∀ᵐ q ∂T.face, |v0 q| ≤ K ∧ |vL q| ≤ K := T.face_ac.ae_le hK'
  have hsb : ∀ {q : Y × S2} {x : ℝ}, |x| ≤ K → |T.sgn q * x| ≤ K := by
    intro q x hx
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (T.abs_sgn_le q)).trans hx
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
  have hGlim : Tendsto (fun n => eLpNorm ((fun q => deriv negSq (w n q)) -
      fun q => deriv negSq (u q)) 2 T.P) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_le_mul 2 (fun n => ((memLp_deriv_negSq (hmem n).1).sub
      (memLp_deriv_negSq hu.memLp)).aestronglyMeasurable) (fun n => ?_) h1
    filter_upwards with q
    simpa using abs_deriv_negSq_sub_le (w n q) (u q)
  have l1 := (tendsto_integral_negSq_mul hu.memLp (fun n => (hmem n).1) h1
    g2.aestronglyMeasurable (hK.mono fun _ h => h.2)).add
    (tendsto_integral_mul (memLp_deriv_negSq hu.memLp) hDv
      (fun n => memLp_deriv_negSq (hmem n).1) hDvn hGlim hDlim)
  have l2 := (tendsto_integral_negSq_mul (memLp_weight hu.memLp_traceL)
    (fun n => memLp_weight (hmem n).2.2.2) h4
    (hT.memLp_sgn_mul (memLp_weight g4)).aestronglyMeasurable
    (Measure.ae_smul_measure (hKf.mono fun _ h => hsb h.2) _)).sub
    (tendsto_integral_negSq_mul (memLp_weight hu.memLp_trace0)
      (fun n => memLp_weight (hmem n).2.2.1) h3
      (hT.memLp_sgn_mul (memLp_weight g3)).aestronglyMeasurable
      (Measure.ae_smul_measure (hKf.mono fun _ h => hsb h.1) _))
  rw [hT.flux_eq hT.wL_nonneg (fun q => negSq (uL q)),
    hT.flux_eq hT.w0_nonneg (fun q => negSq (u0 q))]
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  have h0 : negSq 0 = 0 := negSq_of_nonneg le_rfl
  have h5 := (hT.W_of_core (hT.core_comp negSq contDiff_negSq h0 (hc n))).green _ _ _ _ hv
  have i1 : Integrable (fun q => negSq (w n q) * Dv q) T.P :=
    (integrable_negSq (hmem n).1).mul_bdd (c := K) g2.aestronglyMeasurable
      (hK.mono fun _ h => h.2)
  have i2 : Integrable (fun q => deriv negSq (w n q) * (Dw n q * v q)) T.P :=
    (memLp_deriv_negSq (hmem n).1).integrable_mul_two (hDvn n)
  have h6 : ∫ q, ((negSq ∘ w n) q * Dv q + deriv negSq (w n q) * Dw n q * v q) ∂T.P =
      ∫ q, negSq (w n q) * Dv q ∂T.P + ∫ q, deriv negSq (w n q) * (Dw n q * v q) ∂T.P := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply]
    ring
  rw [h6, hT.flux_eq hT.wL_nonneg, hT.flux_eq hT.w0_nonneg] at h5
  exact h5.symm

/-- The outgoing flux through the first face is non-negative, when cut-off functions exhaust the
position space. -/
theorem Solution.out0_nonneg_of_cutoff (hT : T.Valid) (hw0 : T.w0 = 1) (hwL : T.wL = 0)
    {M : Medium X} {a b : ℝ} (ha : 0 ≤ a) {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ}
    (hI : T.Solution M a b I DI I0 IL)
    {v Dv : ℕ → X × S2 → ℝ} {v0 vL : ℕ → Y × S2 → ℝ} {K : ℝ} {d : ℕ → ℝ}
    (hv : ∀ n, T.Core (v n) (Dv n) (v0 n) (vL n)) (hvK : ∀ n, ∀ᵐ q ∂T.P, |v n q| ≤ K)
    (hv1 : ∀ q, Tendsto (fun n => v n q) atTop (𝓝 1)) (hv0 : ∀ n q, v0 n q = 1)
    (hDv : ∀ n, ∀ᵐ q ∂T.P, |Dv n q| ≤ d n) (hd : Tendsto d atTop (𝓝 0)) :
    0 ≤ T.out0 I0 := by
  have := hT.sFinite_m
  have hLp := hI.mem_W.memLp
  have hN := integrable_negSq hLp
  have hDG : Integrable (fun q => deriv negSq (I q) * DI q) T.P :=
    (memLp_deriv_negSq hLp).integrable_mul_two hI.mem_W.memLp_deriv
  -- the limit of the chain rule
  have l1 : Tendsto (fun n => ∫ q, negSq (I q) * Dv n q ∂T.P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => d n * ∫ q, negSq (I q) ∂T.P) atTop (𝓝 0) := by
      simpa using hd.mul_const (∫ q, negSq (I q) ∂T.P)
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hN.const_mul (d n)) ?_
    filter_upwards [hDv n] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negSq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hq (negSq_nonneg _)
  have l2 : Tendsto (fun n => ∫ q, deriv negSq (I q) * (DI q * v n q) ∂T.P) atTop
      (𝓝 (∫ q, deriv negSq (I q) * DI q ∂T.P)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => K * |deriv negSq (I q) * DI q|)
      (fun n => ?_) (hDG.abs.const_mul K) (fun n => ?_) ?_
    · have := (hT.core_measurable (hv n)).1
      refine (hDG.aestronglyMeasurable.mul this).congr (Eventually.of_forall fun q => ?_)
      exact mul_assoc _ _ _
    · filter_upwards [hvK n] with q hq
      rw [← mul_assoc, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    · filter_upwards with q
      have := (hv1 q).const_mul (deriv negSq (I q) * DI q)
      simpa only [mul_assoc, mul_one] using this
  have h1 : ∀ n, ∫ q, negSq (I q) * Dv n q ∂T.P + ∫ q, deriv negSq (I q) * (DI q * v n q) ∂T.P =
      -∫ q, T.c q * negSq (I0 q) ∂T.F := fun n => by
    rw [hT.renorm_negSq hI.mem_W (hv n), hw0, hwL]
    simp [hv0]
  have h2 : ∫ q, deriv negSq (I q) * DI q ∂T.P = -∫ q, T.c q * negSq (I0 q) ∂T.F := by
    have := l1.add l2
    simp only [h1, zero_add] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  -- the sign of the collision term
  set N : X × S2 → ℝ := fun q => max (-I q) 0 with hNdef
  set J : X × S2 → ℝ := fun q => max (I q) 0 with hJ
  have mN : MemLp N 2 T.P := hLp.neg.pos_part
  have mJ : MemLp J 2 T.P := hLp.pos_part
  have hsplit : I = J + (-1 : ℝ) • N := by
    funext q
    simp only [hNdef, hJ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total (I q) 0 with h | h <;> simp [h]
  have hK : M.collision I =ᵐ[T.P] M.collision J + (-1 : ℝ) • M.collision N := by
    have h1 := M.collision_add_smul_ae (m := T.m) mJ mN (-1)
    rwa [← hsplit] at h1
  have hmix : ∀ q, N q * M.collision J q ≤ 0 := fun q => by
    have h1 : N q * J q = 0 := by
      simp only [hNdef, hJ]
      rcases le_total (I q) 0 with h | h <;> simp [h]
    have h2 : N q * M.collision J q = -(M.χs q.1 * (N q * M.scatter J q)) := by
      simp only [Medium.collision, Medium.χs]
      linear_combination M.χ q.1 * h1
    rw [h2, neg_nonpos]
    exact mul_nonneg (M.χs_nonneg _) (mul_nonneg (le_max_right _ _)
      (M.scatter_nonneg (fun _ => le_max_right _ _) q))
  have iJ : Integrable (fun q => N q * M.collision J q) T.P :=
    mN.integrable_mul (M.memLp_collision (m := T.m) mJ)
  have iN : Integrable (fun q => N q * M.collision N q) T.P :=
    mN.integrable_mul (M.memLp_collision (m := T.m) mN)
  have h3 : ∫ q, deriv negSq (I q) * DI q ∂T.P =
      2 * (∫ q, N q * M.collision J q ∂T.P) - 2 * T.energy M N := by
    unfold energy
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iJ.const_mul 2) (iN.const_mul 2)]
    refine integral_congr_ae ?_
    filter_upwards [hI.deriv_eq, hK] with q q1 q2
    have h3 : min (I q) 0 = -N q := by
      simp only [hNdef]
      rcases le_total (I q) 0 with h | h <;> simp [h]
    rw [q1, Pi.neg_apply, q2, deriv_negSq]
    simp only [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have pJ : ∫ q, N q * M.collision J q ∂T.P ≤ 0 := integral_nonpos hmix
  have pN := hT.energy_nonneg M mN
  have i0 := integrable_negSq hI.mem_W.memLp_trace0
  have t0 := hT.integral_c i0
  have z0 : ∫ q, max (T.c q) 0 * negSq (I0 q) ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hI.incoming0] with q hq
    rcases le_or_gt (T.c q) 0 with h | h
    · simp [h]
    · simp [hq h, negSq_of_nonneg ha]
  have p0 : 0 ≤ ∫ q, max (-T.c q) 0 * negSq (I0 q) ∂T.F :=
    integral_nonneg fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _)
  have h4 : ∫ q, max (-T.c q) 0 * negSq (I0 q) ∂T.F = 0 := by
    rw [t0, z0] at h2
    linarith
  have h5 := (integral_eq_zero_iff_of_nonneg
    (fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _)) (hT.integrable_max_neg i0)).1 h4
  refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
  filter_upwards [h5] with q hq
  have h6 : max (-T.c q) 0 * negSq (I0 q) = 0 := hq
  rcases mul_eq_zero.1 h6 with h | h
  · simp [h]
  · exact mul_nonneg (le_max_right _ _) (nonneg_of_negSq_eq_zero h)

end RadiativeBounds.TransportData
