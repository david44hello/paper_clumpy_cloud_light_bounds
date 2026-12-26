-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.HalfRange

/-!
# The primal-dual inequalities in a transport system

For a solution `I = ψ + φ` with constant incoming intensities `a`, `b`, the net dissipation is
`w0 a (a - out0)/4 + wL b (b - outL)/4`. Completing the square gives a lower bound for every odd
trial function and an upper bound for every even one. The slab, the symmetric and antisymmetric
slab problems, the half-space and both shells are special cases.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds.TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : TransportData X Y}

/-- The net dissipation in terms of the outgoing fluxes. -/
def net (T : TransportData X Y) (a b : ℝ) (I0 IL : Y × S2 → ℝ) : ℝ :=
  T.w0 * (a * (a - T.out0 I0) / 4) + T.wL * (b * (b - T.outL IL) / 4)

/-- The even and odd parts of a solution and the two coupled equations between them. -/
theorem Solution.parts (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    T.W (evenPart I) (oddPart DI) (evenPart I0) (evenPart IL) ∧
      T.W (oddPart I) (evenPart DI) (oddPart I0) (oddPart IL) ∧
      evenPart DI =ᵐ[T.P] -M.collision (evenPart I) ∧
      oddPart DI =ᵐ[T.P] -M.collision (oddPart I) := by
  have := hT.sFinite_m
  have hLp := hI.mem_W.memLp
  have hLp' : MemLp (parity I) 2 T.P := memLp_parity hLp
  have h1 : ∀ᵐ q ∂T.P, DI q = -M.collision I q := by
    filter_upwards [hI.transfer] with q hq
    simp only [Medium.collision, Medium.χs] at hq ⊢
    linear_combination hq
  have h2 : ∀ᵐ q ∂T.P, DI (q.1, -q.2) = -M.collision I (q.1, -q.2) := ae_reflect h1
  have h3 : ∀ q, M.collision (parity I) q = M.collision I (q.1, -q.2) := fun q => by
    rw [M.collision_parity]
    rfl
  refine ⟨(hI.mem_W.parts hT).1, (hI.mem_W.parts hT).2, ?_, ?_⟩
  · have h4 := M.collision_add_smul_ae (m := T.m) hLp hLp' 1
    filter_upwards [h1, h2, h4] with q q1 q2 q4
    have q5 : M.collision (evenPart I) q = (1 / 2) * M.collision (I + (1 : ℝ) • parity I) q := by
      rw [evenPart_eq, one_smul]
      simp only [Medium.collision, M.scatter_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Pi.neg_apply, q5, q4, evenPart, q1, q2, Pi.add_apply, Pi.smul_apply, h3, smul_eq_mul]
    ring
  · have h4 := M.collision_add_smul_ae (m := T.m) hLp hLp' (-1)
    filter_upwards [h1, h2, h4] with q q1 q2 q4
    have q5 : M.collision (oddPart I) q = (1 / 2) * M.collision (I + (-1 : ℝ) • parity I) q := by
      rw [oddPart_eq]
      simp only [Medium.collision, M.scatter_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Pi.neg_apply, q5, q4, oddPart, q1, q2, Pi.add_apply, Pi.smul_apply, h3, smul_eq_mul]
    ring

/-- On the incoming half of the first face `ψ = a - φ`. -/
theorem Solution.half_even_mul (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) {k : Y × S2 → ℝ}
    (hk : MemLp k 2 T.face) :
    T.half (fun q => evenPart I0 q * k q) =
      a * T.half k - T.half (fun q => oddPart I0 q * k q) := by
  have i1 : Integrable (fun q => oddPart I0 q * k q) T.face :=
    (hI.parts hT).2.1.memLp_trace0.integrable_mul hk
  have h1 : T.half (fun q => evenPart I0 q * k q) =
      T.half (fun q => a * k q + -1 * (oddPart I0 q * k q)) := by
    refine half_congr ?_
    filter_upwards [hI.incoming0] with q hq hc
    simp only [evenPart, oddPart, hq hc]
    ring
  rw [h1, hT.half_add ((hT.integrable_trace hk).const_mul a) (i1.const_mul _), half_const_mul,
    half_const_mul]
  ring

/-- On the outgoing half of the last face `ψ = b + φ`. -/
theorem Solution.half_evenL_mul (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) {k : Y × S2 → ℝ}
    (hk : MemLp k 2 T.face) :
    T.half (fun q => evenPart IL q * k q) =
      b * T.half k + T.half (fun q => oddPart IL q * k q) := by
  have := hT.prob_ν
  have i1 : Integrable (fun q => oddPart IL q * k q) T.face :=
    (hI.parts hT).2.1.memLp_traceL.integrable_mul hk
  have h1 : T.half (fun q => evenPart IL q * k q) =
      T.half (fun q => b * k q + oddPart IL q * k q) := by
    have h2 : ∀ᵐ q ∂T.F, T.c (q.1, -q.2) < 0 → IL (q.1, -q.2) = b := ae_reflect hI.incomingL
    refine half_congr ?_
    filter_upwards [h2] with q hq hc
    simp only [evenPart, oddPart, hq (by rw [hT.c_neg]; exact neg_lt_zero.2 hc)]
    ring
  rw [h1, hT.half_add ((hT.integrable_trace hk).const_mul b) i1, half_const_mul]

theorem half_parity_eq (hT : T.Valid) (h : Y × S2 → ℝ) : T.half (parity h) = T.out0 h / 2 := by
  rw [half, ← hT.integral_max_neg, out0]
  ring

theorem half_eq_outL (h : Y × S2 → ℝ) : T.half h = T.outL h / 2 := by
  rw [half, outL]
  ring

theorem half_oddPart (hT : T.Valid) {h : Y × S2 → ℝ} (hh : Integrable h T.face)
    (hh' : Integrable (parity h) T.face) :
    T.half (oddPart h) = (T.half h - T.half (parity h)) / 2 := by
  have h1 : oddPart h = fun q => 1 / 2 * h q + -(1 / 2) * parity h q := by
    funext q
    simp only [oddPart, parity]
    ring
  rw [h1, hT.half_add (hh.const_mul _) (hh'.const_mul _), half_const_mul, half_const_mul]
  ring

theorem Solution.half_I0 (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) : T.half I0 = a / 2 := by
  rw [← hT.half_const a]
  exact half_congr hI.incoming0

theorem Solution.half_parity_IL (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) : T.half (parity IL) = b / 2 := by
  have := hT.prob_ν
  rw [← hT.half_const b]
  refine half_congr ?_
  have h2 : ∀ᵐ q ∂T.F, T.c (q.1, -q.2) < 0 → IL (q.1, -q.2) = b := ae_reflect hI.incomingL
  filter_upwards [h2] with q hq hc
  exact hq (by rw [hT.c_neg]; exact neg_lt_zero.2 hc)

theorem Solution.half_odd0 (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    T.half (oddPart I0) = (a - T.out0 I0) / 4 := by
  rw [half_oddPart hT (hT.integrable_trace hI.mem_W.memLp_trace0)
    (hT.integrable_trace (hI.mem_W.parity hT).memLp_trace0), hI.half_I0 hT, half_parity_eq hT]
  ring

theorem Solution.half_oddL (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    T.half (oddPart IL) = (T.outL IL - b) / 4 := by
  rw [half_oddPart hT (hT.integrable_trace hI.mem_W.memLp_traceL)
    (hT.integrable_trace (hI.mem_W.parity hT).memLp_traceL), hI.half_parity_IL hT,
    half_eq_outL IL]
  ring

/-- Pairing with a derivative that equals `-K f`. -/
theorem integral_mul_of_eq_neg_collision {M : Medium X} {h f Df : X × S2 → ℝ}
    (hf : Df =ᵐ[T.P] -M.collision f) :
    ∫ q, h q * M.collision f q ∂T.P = -∫ q, h q * Df q ∂T.P := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hf] with q hq
  rw [hq, Pi.neg_apply]
  ring

/-- The exact dissipation identity. -/
theorem Solution.dissipation (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    T.net a b I0 IL =
      T.energy M (evenPart I) + T.energy M (oddPart I)
        + T.w0 * T.half (fun q => oddPart I0 q ^ 2) + T.wL * T.half (fun q => oddPart IL q ^ 2) := by
  obtain ⟨hψ, hφ, e1, e2⟩ := hI.parts hT
  have g1 := hT.green_half hψ hφ
    (parity_mul_ae (.of_eq (parity_evenPart I0)) (.of_eq (parity_oddPart I0)))
    (parity_mul_ae (.of_eq (parity_evenPart IL)) (.of_eq (parity_oddPart IL)))
  have g2 := integral_mul_of_eq_neg_collision (T := T) (h := evenPart I) e1
  have g3 := integral_mul_of_eq_neg_collision (T := T) (h := oddPart I) e2
  rw [hI.half_even_mul hT hφ.memLp_trace0, hI.half_evenL_mul hT hφ.memLp_traceL,
    hI.half_odd0 hT, hI.half_oddL hT] at g1
  simp only [← pow_two] at g1
  simp only [net, energy, g2, g3]
  linear_combination g1

/-- The dual lower bound: `t` is an odd trial function with derivative `Dt` and traces `t0`, `tL`,
and `Q` bounds the dual energy of `Dt`. -/
theorem Solution.dual_bound (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL)
    {t Dt : X × S2 → ℝ} {t0 tL : Y × S2 → ℝ} (ht : T.W t Dt t0 tL) (hodd : T.Odd t)
    (h0 : parity t0 =ᵐ[T.F] -t0) (hL : parity tL =ᵐ[T.F] -tL)
    {Q : ℝ} (hQ : T.DualEnergyEven M Dt Q) :
    2 * (T.w0 * a * T.half t0 - T.wL * b * T.half tL) - T.energy M t - Q
        - T.w0 * T.half (fun q => t0 q ^ 2) - T.wL * T.half (fun q => tL q ^ 2)
      ≤ T.net a b I0 IL := by
  obtain ⟨hψ, hφ, e1, e2⟩ := hI.parts hT
  have g1 := hT.green_half hψ ht (parity_mul_ae (.of_eq (parity_evenPart I0)) h0)
    (parity_mul_ae (.of_eq (parity_evenPart IL)) hL)
  have g2 := integral_mul_of_eq_neg_collision (T := T) (h := t) e2
  have g3 := hT.energy_nonneg M (hφ.memLp.add (ht.memLp.const_smul (-1 : ℝ)))
  have g4 := hQ (evenPart I) hψ.memLp (.of_eq (parity_evenPart I))
  have s0 := mul_nonneg hT.w0_nonneg
    (half_nonneg (T := T) fun q => sq_nonneg (oddPart I0 q - t0 q))
  have sL := mul_nonneg hT.wL_nonneg
    (half_nonneg (T := T) fun q => sq_nonneg (oddPart IL q - tL q))
  rw [hT.energy_add_smul M hφ.memLp ht.memLp, g2] at g3
  rw [hT.half_sub_sq hφ.memLp_trace0 ht.memLp_trace0] at s0
  rw [hT.half_sub_sq hφ.memLp_traceL ht.memLp_traceL] at sL
  rw [hI.half_even_mul hT ht.memLp_trace0, hI.half_evenL_mul hT ht.memLp_traceL] at g1
  rw [hI.dissipation hT]
  linarith

/-- The primal upper bound: `t` is an even trial function with derivative `Dt` and traces `t0`,
`tL`, and `Q` bounds the dual energy of `Dt`. -/
theorem Solution.primal_bound (hT : T.Valid) {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ}
    {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL)
    {t Dt : X × S2 → ℝ} {t0 tL : Y × S2 → ℝ} (ht : T.W t Dt t0 tL) (heven : T.Even t)
    (h0 : parity t0 =ᵐ[T.F] t0) (hL : parity tL =ᵐ[T.F] tL)
    {Q : ℝ} (hQ : T.DualEnergyOdd M Dt Q) :
    T.net a b I0 IL ≤
      T.energy M t + Q + T.w0 * T.half (fun q => (a - t0 q) ^ 2)
        + T.wL * T.half (fun q => (b - tL q) ^ 2) := by
  have := hT.isFiniteMeasure_face
  obtain ⟨hψ, hφ, e1, e2⟩ := hI.parts hT
  have g1 := hT.green_half ht hφ (parity_mul_ae h0 (.of_eq (parity_oddPart I0)))
    (parity_mul_ae hL (.of_eq (parity_oddPart IL)))
  have g2 := integral_mul_of_eq_neg_collision (T := T) (h := t) e1
  have g3 := hT.energy_nonneg M (hψ.memLp.add (ht.memLp.const_smul (-1 : ℝ)))
  have g4 := hQ (oddPart I) hφ.memLp (.of_eq (parity_oddPart I))
  have m0 : MemLp (fun q => a - t0 q) 2 T.face := (memLp_const a).sub ht.memLp_trace0
  have mL : MemLp (fun q => tL q - b) 2 T.face := ht.memLp_traceL.sub (memLp_const b)
  have s0 := mul_nonneg hT.w0_nonneg
    (half_nonneg (T := T) fun q => sq_nonneg ((a - t0 q) - oddPart I0 q))
  have sL := mul_nonneg hT.wL_nonneg
    (half_nonneg (T := T) fun q => sq_nonneg ((tL q - b) - oddPart IL q))
  have p0 : T.half (fun q => (a - t0 q) * oddPart I0 q) =
      a * T.half (oddPart I0) - T.half (fun q => t0 q * oddPart I0 q) := by
    have i1 : Integrable (fun q => t0 q * oddPart I0 q) T.face :=
      ht.memLp_trace0.integrable_mul hφ.memLp_trace0
    have h1 : (fun q => (a - t0 q) * oddPart I0 q) =
        fun q => a * oddPart I0 q + -1 * (t0 q * oddPart I0 q) := by
      funext q
      ring
    rw [h1, hT.half_add ((hT.integrable_trace hφ.memLp_trace0).const_mul a) (i1.const_mul _),
      half_const_mul, half_const_mul]
    ring
  have pL : T.half (fun q => (tL q - b) * oddPart IL q) =
      T.half (fun q => tL q * oddPart IL q) - b * T.half (oddPart IL) := by
    have i1 : Integrable (fun q => tL q * oddPart IL q) T.face :=
      ht.memLp_traceL.integrable_mul hφ.memLp_traceL
    have h1 : (fun q => (tL q - b) * oddPart IL q) =
        fun q => tL q * oddPart IL q + -b * oddPart IL q := by
      funext q
      ring
    rw [h1, hT.half_add i1 ((hT.integrable_trace hφ.memLp_traceL).const_mul _), half_const_mul]
    ring
  have qL : T.half (fun q => (tL q - b) ^ 2) = T.half (fun q => (b - tL q) ^ 2) := by
    congr 1
    funext q
    ring
  rw [hT.energy_add_smul M hψ.memLp ht.memLp, g2] at g3
  rw [hT.half_sub_sq m0 hφ.memLp_trace0, p0, hI.half_odd0 hT] at s0
  rw [hT.half_sub_sq mL hφ.memLp_traceL, pL, hI.half_oddL hT, qL] at sL
  have d := hI.dissipation hT
  have d' : T.net a b I0 IL =
    T.w0 * (a * (a - T.out0 I0) / 4) + T.wL * (b * (b - T.outL IL) / 4) := rfl
  linarith

/-- The transfer equation in the form `D I = -K I`. -/
theorem Solution.deriv_eq {M : Medium X} {a b : ℝ} {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ}
    (hI : T.Solution M a b I DI I0 IL) : DI =ᵐ[T.P] -M.collision I := by
  filter_upwards [hI.transfer] with q hq
  simp only [Medium.collision, Medium.χs, Pi.neg_apply] at hq ⊢
  linear_combination hq

/-- The scattering term conserves energy. -/
theorem integral_χs_scatter (hT : T.Valid) (hm : IsFiniteMeasure T.m) (M : Medium X)
    {f : X × S2 → ℝ} (hf : MemLp f 2 T.P) :
    Integrable (fun q => M.χs q.1 * M.scatter f q) T.P ∧
      Integrable (fun q => M.χs q.1 * f q) T.P ∧
      ∫ q, M.χs q.1 * M.scatter f q ∂T.P = ∫ q, M.χs q.1 * f q ∂T.P := by
  have := hT.sFinite_m
  have hfin : IsFiniteMeasure T.P := by
    unfold P
    infer_instance
  obtain ⟨C, hC⟩ := M.χ_bounded
  have h1 : MemLp (fun q : X × S2 => M.χs q.1) 2 T.P := by
    refine MemLp.of_bound (((M.measurable_ω₀.mul M.measurable_χ).comp
      measurable_fst).aestronglyMeasurable) C (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (M.χs_nonneg _)]
    exact (mul_le_of_le_one_left (M.χ_nonneg _) (M.ω₀_mem _).2).trans (hC _)
  have h2 : M.scatter (fun q : X × S2 => M.χs q.1) = fun q => M.χs q.1 :=
    funext fun q => M.scatter_const M.χs q
  have h3 : MemLp (M.scatter f) 2 T.P := M.memLp_scatter hf
  refine ⟨h1.integrable_mul h3, h1.integrable_mul hf, ?_⟩
  have h4 := M.integral_scatter_mul_comm (m := T.m) h1 hf
  rw [h2] at h4
  exact h4

/-- The flux balance: what enters and does not leave is absorbed. -/
theorem Solution.flux_balance (hT : T.Valid) (hm : IsFiniteMeasure T.m) {M : Medium X} {a b : ℝ}
    {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    T.w0 * (a - T.out0 I0) / 4 + T.wL * (b - T.outL IL) / 4 =
      ∫ q, M.χa q.1 * I q ∂T.P := by
  have := hT.sFinite_m
  have hfin : IsFiniteMeasure T.P := by
    unfold P
    infer_instance
  have h1 := hI.mem_W.green _ _ _ _ (hT.core_one hm)
  simp only [mul_zero, mul_one, zero_add] at h1
  obtain ⟨i1, i2, h2⟩ := integral_χs_scatter hT hm M hI.mem_W.memLp
  have i3 : Integrable DI T.P := hI.mem_W.memLp_deriv.integrable one_le_two
  have h3 : ∫ q, M.χa q.1 * I q ∂T.P = -∫ q, DI q ∂T.P := by
    have h4 : ∀ᵐ q ∂T.P, M.χa q.1 * I q =
        (M.χs q.1 * M.scatter I q - M.χs q.1 * I q) - DI q := by
      filter_upwards [hI.transfer] with q hq
      simp only [Medium.χa, Medium.χs] at hq ⊢
      linear_combination hq
    have i4 : Integrable (fun q => M.χs q.1 * M.scatter I q - M.χs q.1 * I q) T.P := i1.sub i2
    rw [integral_congr_ae h4, integral_sub i4 i3, integral_sub i1 i2, h2]
    ring
  have t0 := hT.integral_c (hT.integrable_trace hI.mem_W.memLp_trace0)
  have tL := hT.integral_c (hT.integrable_trace hI.mem_W.memLp_traceL)
  have s0 := hI.half_I0 hT
  have sL := hI.half_parity_IL hT
  rw [half_parity_eq hT] at sL
  simp only [half] at s0
  simp only [out0] at sL
  rw [h3, h1, t0, tL]
  simp only [out0, outL]
  linear_combination (-T.w0 / 2) * s0 - (T.wL / 2) * sL

/-- The renormalization `s ↦ min(s, 0)²`. -/
def negSq (s : ℝ) : ℝ := min s 0 ^ 2

theorem hasDerivAt_negSq (s : ℝ) : HasDerivAt negSq (2 * min s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    rw [min_eq_left h.le]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [negSq, min_eq_left (le_of_lt hx)]
  · subst h
    have h1 : HasDerivWithinAt negSq (2 * min (0 : ℝ) 0) (Iic 0) 0 := by
      have h2 : HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * min (0 : ℝ) 0) (Iic 0) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
      exact h2.congr (fun x hx => by rw [negSq, min_eq_left hx]) (by simp [negSq])
    have h3 : HasDerivWithinAt negSq (2 * min (0 : ℝ) 0) (Ici 0) 0 := by
      have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (2 * min (0 : ℝ) 0) (Ici 0) 0 := by
        simpa using hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)
      exact h2.congr (fun x hx => by rw [negSq, min_eq_right hx]; simp) (by simp [negSq])
    simpa [Iic_union_Ici] using h1.union h3
  · rw [min_eq_right h.le, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [negSq, min_eq_right (le_of_lt hx)]
    simp

theorem deriv_negSq : deriv negSq = fun s => 2 * min s 0 :=
  funext fun s => (hasDerivAt_negSq s).deriv

theorem contDiff_negSq : ContDiff ℝ 1 negSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_negSq s).differentiableAt, ?_⟩
  rw [deriv_negSq]
  fun_prop

theorem lipschitz_deriv_negSq : LipschitzWith 2 (deriv negSq) := by
  rw [deriv_negSq]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
  have h1 : |min x 0 - min y 0| ≤ |x - y| := by
    simpa using abs_min_sub_min_le_max x 0 y 0
  simpa using h1

theorem negSq_nonneg (s : ℝ) : 0 ≤ negSq s := sq_nonneg _

theorem negSq_of_nonneg {s : ℝ} (h : 0 ≤ s) : negSq s = 0 := by
  rw [negSq, min_eq_right h]
  simp

theorem nonneg_of_negSq_eq_zero {s : ℝ} (h : negSq s = 0) : 0 ≤ s :=
  min_eq_right_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

theorem integrable_negSq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f : Z → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun q => negSq (f q)) μ := by
  have h1 : MemLp (fun q => max (-f q) 0) 2 μ := hf.neg.pos_part
  refine h1.integrable_sq.congr (Eventually.of_forall fun q => ?_)
  simp only [negSq]
  rw [← neg_zero, max_neg_neg, neg_zero, neg_sq]

/-- The energy of the negative part vanishes: no negative outgoing trace on either face, and
`D I = 0` where `I < 0`. -/
theorem Solution.negative_part (hT : T.Valid) (hm : IsFiniteMeasure T.m) {M : Medium X}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ}
    (hI : T.Solution M a b I DI I0 IL) :
    T.w0 * ∫ q, max (-T.c q) 0 * negSq (I0 q) ∂T.F = 0 ∧
      T.wL * ∫ q, max (T.c q) 0 * negSq (IL q) ∂T.F = 0 ∧
      ∀ᵐ q ∂T.P, I q < 0 → DI q = 0 := by
  have := hT.sFinite_m
  have hLp := hI.mem_W.memLp
  set N : X × S2 → ℝ := fun q => max (-I q) 0 with hN
  set J : X × S2 → ℝ := fun q => max (I q) 0 with hJ
  have mN : MemLp N 2 T.P := hLp.neg.pos_part
  have mJ : MemLp J 2 T.P := hLp.pos_part
  have hsplit : I = J + (-1 : ℝ) • N := by
    funext q
    simp only [hN, hJ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_total (I q) 0 with h | h <;> simp [h]
  have hK : M.collision I =ᵐ[T.P] M.collision J + (-1 : ℝ) • M.collision N := by
    have h1 := M.collision_add_smul_ae (m := T.m) mJ mN (-1)
    rwa [← hsplit] at h1
  -- the mixed term has a sign
  have hmix : ∀ q, N q * M.collision J q ≤ 0 := fun q => by
    have h1 : N q * J q = 0 := by
      simp only [hN, hJ]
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
  -- the chain rule with the test function one
  have h1 := hT.renorm hm hI.mem_W contDiff_negSq lipschitz_deriv_negSq (hT.core_one hm)
  simp only [mul_zero, mul_one, zero_add, deriv_negSq] at h1
  have h2 : ∫ q, 2 * min (I q) 0 * DI q ∂T.P =
      2 * (∫ q, N q * M.collision J q ∂T.P) - 2 * T.energy M N := by
    unfold energy
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (iJ.const_mul 2) (iN.const_mul 2)]
    refine integral_congr_ae ?_
    filter_upwards [hI.deriv_eq, hK] with q q1 q2
    have h3 : min (I q) 0 = -N q := by
      simp only [hN]
      rcases le_total (I q) 0 with h | h <;> simp [h]
    rw [q1, Pi.neg_apply, q2, h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have t0 := hT.integral_c (integrable_negSq hI.mem_W.memLp_trace0)
  have tL := hT.integral_c (integrable_negSq hI.mem_W.memLp_traceL)
  have z0 : ∫ q, max (T.c q) 0 * negSq (I0 q) ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hI.incoming0] with q hq
    rcases le_or_gt (T.c q) 0 with h | h
    · simp [h]
    · simp [hq h, negSq_of_nonneg ha]
  have zL : ∫ q, max (-T.c q) 0 * negSq (IL q) ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hI.incomingL] with q hq
    rcases le_or_gt 0 (T.c q) with h | h
    · simp [h]
    · simp [hq h, negSq_of_nonneg hb]
  have p0 : 0 ≤ T.w0 * ∫ q, max (-T.c q) 0 * negSq (I0 q) ∂T.F :=
    mul_nonneg hT.w0_nonneg
      (integral_nonneg fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
  have pL : 0 ≤ T.wL * ∫ q, max (T.c q) 0 * negSq (IL q) ∂T.F :=
    mul_nonneg hT.wL_nonneg
      (integral_nonneg fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
  have pJ : ∫ q, N q * M.collision J q ∂T.P ≤ 0 := integral_nonpos hmix
  have pN := hT.energy_nonneg M mN
  rw [h2, t0, tL, z0, zL] at h1
  refine ⟨by linarith, by linarith, ?_⟩
  have hJ0 : ∫ q, -(N q * M.collision J q) ∂T.P = 0 := by
    rw [integral_neg]
    linarith
  have aJ := (integral_eq_zero_iff_of_nonneg (fun q => neg_nonneg.2 (hmix q)) iJ.neg).1 hJ0
  have aN := hT.collision_eq_zero M mN (by linarith)
  filter_upwards [hI.deriv_eq, hK, aJ, aN] with q q1 q2 q3 q4 hq
  have h3 : N q ≠ 0 := by
    simp only [hN]
    rw [max_eq_left (by linarith)]
    linarith
  have h4 : M.collision J q = 0 := by
    have h5 : N q * M.collision J q = 0 := by simpa using q3
    exact (mul_eq_zero.1 h5).resolve_left h3
  rw [q1, Pi.neg_apply, q2, Pi.add_apply, Pi.smul_apply, h4, q4]
  simp

/-- The outgoing traces are non-negative wherever the direction is not tangent to the face, and
`D I = 0` almost everywhere on `{I < 0}`. -/
theorem Solution.outgoing_nonneg_of_c_ne_zero (hT : T.Valid) (hm : IsFiniteMeasure T.m)
    {M : Medium X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ}
    (hI : T.Solution M a b I DI I0 IL) :
    (0 < T.w0 → ∀ᵐ q ∂T.F, T.c q ≠ 0 → 0 ≤ I0 q) ∧
      (0 < T.wL → ∀ᵐ q ∂T.F, T.c q ≠ 0 → 0 ≤ IL q) ∧
      ∀ᵐ q ∂T.P, I q < 0 → DI q = 0 := by
  obtain ⟨h0, hL, h1⟩ := hI.negative_part hT hm ha hb
  refine ⟨fun hw => ?_, fun hw => ?_, h1⟩
  · have h2 := (mul_eq_zero.1 h0).resolve_left hw.ne'
    have h3 := (integral_eq_zero_iff_of_nonneg
      (fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
      (hT.integrable_max_neg (integrable_negSq hI.mem_W.memLp_trace0))).1 h2
    filter_upwards [h3, hI.incoming0] with q q1 q2 hc
    rcases lt_or_gt_of_ne hc with h | h
    · have h4 : max (-T.c q) 0 * negSq (I0 q) = 0 := q1
      refine nonneg_of_negSq_eq_zero ((mul_eq_zero.1 h4).resolve_left ?_)
      rw [max_eq_left (by linarith)]
      linarith
    · rw [q2 h]
      exact ha
  · have h2 := (mul_eq_zero.1 hL).resolve_left hw.ne'
    have h3 := (integral_eq_zero_iff_of_nonneg
      (fun q => mul_nonneg (le_max_right _ _) (negSq_nonneg _))
      (hT.integrable_max (integrable_negSq hI.mem_W.memLp_traceL))).1 h2
    filter_upwards [h3, hI.incomingL] with q q1 q2 hc
    rcases lt_or_gt_of_ne hc with h | h
    · rw [q2 h]
      exact hb
    · have h4 : max (T.c q) 0 * negSq (IL q) = 0 := q1
      refine nonneg_of_negSq_eq_zero ((mul_eq_zero.1 h4).resolve_left ?_)
      rw [max_eq_left h.le]
      exact h.ne'

/-- The outgoing traces are non-negative when the incoming intensities are, and `D I = 0` almost
everywhere on `{I < 0}`. Almost no direction may be tangent to a face. -/
theorem Solution.outgoing_nonneg (hT : T.Valid) (hm : IsFiniteMeasure T.m)
    (hc : ∀ᵐ q ∂T.F, T.c q ≠ 0) {M : Medium X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ} (hI : T.Solution M a b I DI I0 IL) :
    (0 < T.w0 → ∀ᵐ q ∂T.F, 0 ≤ I0 q) ∧ (0 < T.wL → ∀ᵐ q ∂T.F, 0 ≤ IL q) ∧
      ∀ᵐ q ∂T.P, I q < 0 → DI q = 0 := by
  obtain ⟨h0, hL, h1⟩ := hI.outgoing_nonneg_of_c_ne_zero hT hm ha hb
  exact ⟨fun hw => by filter_upwards [h0 hw, hc] with q q1 q2 using q1 q2,
    fun hw => by filter_upwards [hL hw, hc] with q q1 q2 using q1 q2, h1⟩

/-- Interior positivity, when some core function increases along almost every ray. -/
theorem Solution.nonneg (hT : T.Valid) (hm : IsFiniteMeasure T.m) {M : Medium X}
    (hw0 : 0 < T.w0) (hwL : 0 < T.wL)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {I DI : X × S2 → ℝ} {I0 IL : Y × S2 → ℝ}
    (hI : T.Solution M a b I DI I0 IL)
    (hesc : ∃ v Dv v0 vL, T.Core v Dv v0 vL ∧ ∀ᵐ q ∂T.P, 0 < Dv q) :
    ∀ᵐ q ∂T.P, 0 ≤ I q := by
  obtain ⟨v, Dv, v0, vL, hv, hpos⟩ := hesc
  obtain ⟨n0, nL, hD⟩ := hI.outgoing_nonneg_of_c_ne_zero hT hm ha hb
  have h1 := hT.renorm hm hI.mem_W contDiff_negSq lipschitz_deriv_negSq hv
  have z0 : ∫ q, T.c q * negSq (I0 q) * v0 q ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [n0 hw0] with q hq
    by_cases hc : T.c q = 0
    · simp [hc]
    · simp [negSq_of_nonneg (hq hc)]
  have zL : ∫ q, T.c q * negSq (IL q) * vL q ∂T.F = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [nL hwL] with q hq
    by_cases hc : T.c q = 0
    · simp [hc]
    · simp [negSq_of_nonneg (hq hc)]
  have h2 : ∫ q, (negSq (I q) * Dv q + deriv negSq (I q) * DI q * v q) ∂T.P =
      ∫ q, negSq (I q) * Dv q ∂T.P := by
    refine integral_congr_ae ?_
    filter_upwards [hD] with q hq
    rw [deriv_negSq]
    rcases lt_or_ge (I q) 0 with h | h
    · simp [hq h]
    · simp [h]
  rw [h2, z0, zL, mul_zero, mul_zero, sub_zero] at h1
  obtain ⟨C, hC, -⟩ := hT.core_bounded hv
  have i1 : Integrable (fun q => negSq (I q) * Dv q) T.P := by
    refine (integrable_negSq hI.mem_W.memLp).mul_bdd (c := C) (hT.core_measurable hv).2.1 ?_
    filter_upwards [hC] with q hq
    exact hq.2
  have h3 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [hpos] with q hq
    exact mul_nonneg (negSq_nonneg _) hq.le) i1).1 h1
  filter_upwards [h3, hpos] with q q1 q2
  have h4 : negSq (I q) * Dv q = 0 := q1
  exact nonneg_of_negSq_eq_zero ((mul_eq_zero.1 h4).resolve_right q2.ne')

end RadiativeBounds.TransportData
