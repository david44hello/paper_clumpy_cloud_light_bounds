-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.WeakStrong
public import RadiativeBounds.Sphere.Scatter

/-!
# Parity, half-range integrals and the algebra of the collision energy

Auxiliary facts for the primal-dual inequalities: the reflection `Ω ↦ -Ω` preserves the phase
measure and the face measures, face integrals of `c h` with `h` odd are half-range integrals, the
even and odd parts of a transport function are transport functions, and the collision energy is a
non-negative symmetric quadratic form.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

section Reflection

variable {Z : Type*} [MeasurableSpace Z]

/-- The reflection `(z, Ω) ↦ (z, -Ω)`. -/
def reflect (Z : Type*) [MeasurableSpace Z] : Z × S2 ≃ᵐ Z × S2 :=
  (MeasurableEquiv.refl Z).prodCongr (MeasurableEquiv.neg S2)

theorem reflect_apply (q : Z × S2) : reflect Z q = (q.1, -q.2) := rfl

theorem parity_eq_comp (f : Z × S2 → ℝ) : parity f = f ∘ reflect Z := rfl

theorem measurePreserving_reflect (μ : Measure Z) [SFinite μ] :
    MeasurePreserving (reflect Z) (μ.prod sphereProb) (μ.prod sphereProb) :=
  (MeasurePreserving.id μ).prod measurePreserving_neg_sphereProb

theorem integral_parity (μ : Measure Z) [SFinite μ] (f : Z × S2 → ℝ) :
    ∫ q, parity f q ∂(μ.prod sphereProb) = ∫ q, f q ∂(μ.prod sphereProb) :=
  (measurePreserving_reflect μ).integral_comp' f

theorem ae_reflect {μ : Measure Z} [SFinite μ] {p : Z × S2 → Prop}
    (h : ∀ᵐ q ∂(μ.prod sphereProb), p q) : ∀ᵐ q ∂(μ.prod sphereProb), p (q.1, -q.2) :=
  (measurePreserving_reflect μ).quasiMeasurePreserving.ae h

theorem memLp_parity {μ : Measure Z} [SFinite μ] {f : Z × S2 → ℝ}
    (hf : MemLp f 2 (μ.prod sphereProb)) : MemLp (parity f) 2 (μ.prod sphereProb) :=
  hf.comp_measurePreserving (measurePreserving_reflect μ)

end Reflection

section Parity

variable {Z : Type*}

theorem parity_evenPart (f : Z × S2 → ℝ) : parity (evenPart f) = evenPart f := by
  funext q
  simp only [parity, evenPart, neg_neg]
  ring

theorem parity_oddPart (f : Z × S2 → ℝ) : parity (oddPart f) = -oddPart f := by
  funext q
  simp only [parity, oddPart, neg_neg, Pi.neg_apply]
  ring

theorem evenPart_eq (f : Z × S2 → ℝ) : evenPart f = (1 / 2 : ℝ) • (f + parity f) := by
  funext q
  simp only [evenPart, parity, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem oddPart_eq (f : Z × S2 → ℝ) : oddPart f = (1 / 2 : ℝ) • (f + (-1 : ℝ) • parity f) := by
  funext q
  simp only [oddPart, parity, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

end Parity

namespace Medium

variable {X : Type*} [MeasurableSpace X] (M : Medium X) {m : Measure X} [SFinite m]

theorem collision_parity (f : X × S2 → ℝ) :
    M.collision (parity f) = parity (M.collision f) := by
  funext q
  simp only [collision, M.scatter_parity f q]
  rfl

/-- The collision operator is linear, up to null sets. -/
theorem collision_add_smul_ae {f h : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb))
    (hh : MemLp h 2 (m.prod sphereProb)) (a : ℝ) :
    M.collision (f + a • h) =ᵐ[m.prod sphereProb] M.collision f + a • M.collision h := by
  filter_upwards [M.scatter_add_ae hf (hh.const_smul a)] with q hq
  simp only [collision, hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M.scatter_smul]
  ring

/-- Scattering of a non-negative function is non-negative. -/
theorem scatter_nonneg {f : X × S2 → ℝ} (hf : ∀ q, 0 ≤ f q) (q : X × S2) :
    0 ≤ M.scatter f q := by
  refine integral_nonneg fun Ω' => mul_nonneg (M.p_nonneg _ _ ?_) (hf _)
  have h := abs_real_inner_le_norm (q.2 : E3) (Ω' : E3)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h
  exact abs_le.1 h

theorem χs_nonneg (x : X) : 0 ≤ M.χs x := mul_nonneg (M.ω₀_mem x).1 (M.χ_nonneg x)

end Medium

namespace TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : TransportData X Y}

section Face

/-- A face-integrable function is integrable with any weight dominated by `|c|`. -/
theorem Valid.integrable_weight (hT : T.Valid) {h : Y × S2 → ℝ} (hh : Integrable h T.face)
    {w : Y × S2 → ℝ} (hw : Measurable w) (hwc : ∀ q, |w q| ≤ |T.c q|) :
    Integrable (fun q => w q * h q) T.F := by
  have hc := hT.measurable_c
  have h1 : Integrable (fun q => |T.c q| * h q) T.F := by
    have := (integrable_withDensity_iff_integrable_smul' (μ := T.F) (g := h)
      (f := fun q => ENNReal.ofReal |T.c q|) hc.abs.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 hh
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using this
  have h2 : Integrable (fun q => (w q / |T.c q|) * (|T.c q| * h q)) T.F := by
    refine h1.bdd_mul (c := 1) (hw.div hc.abs).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_abs]
    exact div_le_one_of_le₀ (hwc q) (abs_nonneg _)
  refine h2.congr (Eventually.of_forall fun q => ?_)
  by_cases h0 : T.c q = 0
  · have : w q = 0 := by simpa [h0] using hwc q
    simp [this]
  · have : |T.c q| ≠ 0 := abs_ne_zero.2 h0
    field_simp

theorem Valid.integrable_max (hT : T.Valid) {h : Y × S2 → ℝ} (hh : Integrable h T.face) :
    Integrable (fun q => max (T.c q) 0 * h q) T.F :=
  hT.integrable_weight hh (hT.measurable_c.max measurable_const) fun q => by
    rcases le_total (T.c q) 0 with h | h <;> simp [h]

theorem Valid.integrable_max_neg (hT : T.Valid) {h : Y × S2 → ℝ} (hh : Integrable h T.face) :
    Integrable (fun q => max (-T.c q) 0 * h q) T.F :=
  hT.integrable_weight hh (hT.measurable_c.neg.max measurable_const) fun q => by
    rcases le_total (T.c q) 0 with h | h <;> simp [h]

theorem Valid.ae_face (_ : T.Valid) {p : Y × S2 → Prop} (h : ∀ᵐ q ∂T.F, p q) :
    ∀ᵐ q ∂T.face, p q :=
  (withDensity_absolutelyContinuous T.F _).ae_le h

/-- A square integrable trace is integrable. -/
theorem Valid.integrable_trace (hT : T.Valid) {h : Y × S2 → ℝ} (hh : MemLp h 2 T.face) :
    Integrable h T.face := by
  have := hT.isFiniteMeasure_face
  exact hh.integrable one_le_two

/-- `∫ c h = ∫ c⁺ h - ∫ c⁻ h`. -/
theorem Valid.integral_c (hT : T.Valid) {h : Y × S2 → ℝ} (hh : Integrable h T.face) :
    ∫ q, T.c q * h q ∂T.F =
      ∫ q, max (T.c q) 0 * h q ∂T.F - ∫ q, max (-T.c q) 0 * h q ∂T.F := by
  rw [← integral_sub (hT.integrable_max hh) (hT.integrable_max_neg hh)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  rcases le_total (T.c q) 0 with h | h <;> simp [h]

theorem Valid.integral_max_neg (hT : T.Valid) (h : Y × S2 → ℝ) :
    ∫ q, max (-T.c q) 0 * h q ∂T.F = ∫ q, max (T.c q) 0 * parity h q ∂T.F := by
  have := hT.prob_ν
  rw [F, ← integral_parity]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [parity, hT.c_neg, neg_neg]

/-- For odd `h`, `∫ c h` is a half-range integral. -/
theorem Valid.integral_c_of_odd (hT : T.Valid) {h : Y × S2 → ℝ} (hh : Integrable h T.face)
    (hodd : parity h =ᵐ[T.F] -h) : ∫ q, T.c q * h q ∂T.F = T.half h := by
  have h1 : ∫ q, max (T.c q) 0 * parity h q ∂T.F = -∫ q, max (T.c q) 0 * h q ∂T.F := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hodd] with q hq
    rw [hq, Pi.neg_apply]
    ring
  rw [hT.integral_c hh, hT.integral_max_neg, h1, half]
  ring

theorem half_congr {h k : Y × S2 → ℝ} (hhk : ∀ᵐ q ∂T.F, 0 < T.c q → h q = k q) :
    T.half h = T.half k := by
  unfold half
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hhk] with q hq
  rcases le_or_gt (T.c q) 0 with h0 | h0
  · simp [h0]
  · rw [hq h0]

theorem Valid.half_add (hT : T.Valid) {h k : Y × S2 → ℝ} (hh : Integrable h T.face)
    (hk : Integrable k T.face) : T.half (fun q => h q + k q) = T.half h + T.half k := by
  unfold half
  rw [← mul_add, ← integral_add (hT.integrable_max hh) (hT.integrable_max hk)]
  simp only [mul_add]

theorem half_const_mul (a : ℝ) (h : Y × S2 → ℝ) :
    T.half (fun q => a * h q) = a * T.half h := by
  have h1 : ∀ q, max (T.c q) 0 * (a * h q) = a * (max (T.c q) 0 * h q) := fun q => by ring
  simp only [half, h1, integral_const_mul]
  ring

theorem half_nonneg {h : Y × S2 → ℝ} (hh : ∀ q, 0 ≤ h q) : 0 ≤ T.half h :=
  mul_nonneg zero_le_two (integral_nonneg fun q => mul_nonneg (le_max_right _ _) (hh q))

/-- Expansion of a half-range square. -/
theorem Valid.half_sub_sq (hT : T.Valid) {h k : Y × S2 → ℝ} (hh : MemLp h 2 T.face)
    (hk : MemLp k 2 T.face) :
    T.half (fun q => (h q - k q) ^ 2) =
      T.half (fun q => h q ^ 2) - 2 * T.half (fun q => h q * k q) + T.half (fun q => k q ^ 2) := by
  have i1 : Integrable (fun q => h q * k q) T.face := hh.integrable_mul hk
  have h1 : (fun q => (h q - k q) ^ 2) = fun q => (h q ^ 2 + -2 * (h q * k q)) + k q ^ 2 := by
    funext q
    ring
  have i2 : Integrable (fun q => h q ^ 2 + -2 * (h q * k q)) T.face :=
    hh.integrable_sq.add (i1.const_mul _)
  rw [h1, hT.half_add i2 hk.integrable_sq,
    hT.half_add hh.integrable_sq (i1.const_mul _), half_const_mul]
  ring

theorem Valid.integral_max_c (hT : T.Valid) : ∫ q, max (T.c q) 0 ∂T.F = 1 / 4 := by
  have := hT.prob_ν
  have := hT.isFiniteMeasure_face
  have hi : Integrable (fun q => max (T.c q) 0) T.F := by
    simpa using hT.integrable_max (integrable_const (1 : ℝ))
  rw [F] at hi
  rw [F, integral_prod _ hi]
  simp [hT.c_half]

theorem Valid.half_const (hT : T.Valid) (a : ℝ) : T.half (fun _ => a) = a / 2 := by
  unfold half
  rw [integral_mul_const, hT.integral_max_c]
  ring

end Face

section Parts

theorem parity_mul_ae {Z : Type*} [MeasurableSpace Z] {μ : Measure (Z × S2)} {f g : Z × S2 → ℝ}
    (hf : parity f =ᵐ[μ] f) (hg : parity g =ᵐ[μ] -g) :
    parity (fun q => f q * g q) =ᵐ[μ] -fun q => f q * g q := by
  filter_upwards [hf, hg] with q h1 h2
  have h3 : parity (fun q => f q * g q) q = parity f q * parity g q := rfl
  rw [h3, h1, h2, Pi.neg_apply, Pi.neg_apply, mul_neg]

/-- The even and odd parts of a transport function are transport functions. The derivative
exchanges the parities. -/
theorem W.parts {u Du : X × S2 → ℝ} {u0 uL : Y × S2 → ℝ} (hT : T.Valid)
    (hu : T.W u Du u0 uL) :
    T.W (evenPart u) (oddPart Du) (evenPart u0) (evenPart uL) ∧
      T.W (oddPart u) (evenPart Du) (oddPart u0) (oddPart uL) := by
  have hp := hu.parity hT
  constructor
  · have h := (hu.add hT hp).smul hT (1 / 2)
    convert h using 1
    · exact evenPart_eq u
    · funext q
      simp only [oddPart, RadiativeBounds.parity, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    · exact evenPart_eq u0
    · exact evenPart_eq uL
  · have h := (hu.add hT (hp.smul hT (-1))).smul hT (1 / 2)
    convert h using 1
    · exact oddPart_eq u
    · funext q
      simp only [evenPart, RadiativeBounds.parity, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    · exact oddPart_eq u0
    · exact oddPart_eq uL

/-- Green's identity for a pair whose traces have an odd product. -/
theorem Valid.green_half (hT : T.Valid) {f Df : X × S2 → ℝ} {f0 fL : Y × S2 → ℝ}
    {g Dg : X × S2 → ℝ} {g0 gL : Y × S2 → ℝ} (hf : T.W f Df f0 fL) (hg : T.W g Dg g0 gL)
    (h0 : parity (fun q => f0 q * g0 q) =ᵐ[T.F] -fun q => f0 q * g0 q)
    (hL : parity (fun q => fL q * gL q) =ᵐ[T.F] -fun q => fL q * gL q) :
    ∫ q, f q * Dg q ∂T.P + ∫ q, g q * Df q ∂T.P =
      T.wL * T.half (fun q => fL q * gL q) - T.w0 * T.half (fun q => f0 q * g0 q) := by
  have i0 : Integrable (fun q => f0 q * g0 q) T.face := hf.memLp_trace0.integrable_mul hg.memLp_trace0
  have iL : Integrable (fun q => fL q * gL q) T.face := hf.memLp_traceL.integrable_mul hg.memLp_traceL
  rw [← hT.integral_c_of_odd i0 h0, ← hT.integral_c_of_odd iL hL]
  have h := hT.green hf hg
  simp only [mul_assoc] at h
  have j1 : Integrable (fun q => f q * Dg q) T.P := hf.memLp.integrable_mul hg.memLp_deriv
  have j2 : Integrable (fun q => g q * Df q) T.P := hg.memLp.integrable_mul hf.memLp_deriv
  rw [← h, ← integral_add j1 j2]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [mul_comm (g q)]

end Parts

section Energy

variable (M : Medium X)

/-- Expansion of the collision energy. -/
theorem Valid.energy_add_smul (hT : T.Valid) {f h : X × S2 → ℝ} (hf : MemLp f 2 T.P)
    (hh : MemLp h 2 T.P) (a : ℝ) :
    T.energy M (f + a • h) =
      T.energy M f + 2 * a * (∫ q, h q * M.collision f q ∂T.P) + a ^ 2 * T.energy M h := by
  have := hT.sFinite_m
  have hKf : MemLp (M.collision f) 2 T.P := M.memLp_collision hf
  have hKh : MemLp (M.collision h) 2 T.P := M.memLp_collision hh
  have hcomm : ∫ q, f q * M.collision h q ∂T.P = ∫ q, h q * M.collision f q ∂T.P := by
    rw [P, M.integral_collision_mul_comm hf hh]
    simp only [mul_comm]
  have i1 : Integrable (fun q => f q * M.collision f q) T.P := hf.integrable_mul hKf
  have i2 : Integrable (fun q => f q * M.collision h q) T.P := hf.integrable_mul hKh
  have i3 : Integrable (fun q => h q * M.collision f q) T.P := hh.integrable_mul hKf
  have i4 : Integrable (fun q => h q * M.collision h q) T.P := hh.integrable_mul hKh
  have key : T.energy M (f + a • h) =
      ∫ q, ((f q * M.collision f q + a * (f q * M.collision h q))
        + (a * (h q * M.collision f q) + a ^ 2 * (h q * M.collision h q))) ∂T.P := by
    refine integral_congr_ae ?_
    filter_upwards [M.collision_add_smul_ae (m := T.m) hf hh a] with q hq
    rw [hq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have j1 : Integrable (fun q => f q * M.collision f q + a * (f q * M.collision h q)) T.P :=
    i1.add (i2.const_mul a)
  have j2 : Integrable (fun q => a * (h q * M.collision f q)
      + a ^ 2 * (h q * M.collision h q)) T.P := (i3.const_mul a).add (i4.const_mul _)
  rw [key, integral_add j1 j2, integral_add i1 (i2.const_mul a),
    integral_add (i3.const_mul a) (i4.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hcomm]
  unfold energy
  ring

theorem Valid.energy_nonneg (hT : T.Valid) {f : X × S2 → ℝ} (hf : MemLp f 2 T.P) :
    0 ≤ T.energy M f := by
  have := hT.sFinite_m
  exact M.collision_nonneg hf

/-- A function without collision energy lies in the kernel of the collision operator. -/
theorem Valid.collision_eq_zero (hT : T.Valid) {f : X × S2 → ℝ} (hf : MemLp f 2 T.P)
    (h0 : T.energy M f = 0) : M.collision f =ᵐ[T.P] 0 := by
  have := hT.sFinite_m
  have hK : MemLp (M.collision f) 2 T.P := M.memLp_collision hf
  set n := ∫ q, M.collision f q * M.collision f q ∂T.P with hn
  set e := T.energy M (M.collision f)
  have hn0 : 0 ≤ n := integral_nonneg fun q => mul_self_nonneg _
  have he0 : 0 ≤ e := hT.energy_nonneg M hK
  have h1 := hT.energy_nonneg M (hf.add (hK.const_smul (-(n / (e + 1)))))
  rw [hT.energy_add_smul M hf hK, h0, ← hn] at h1
  have h2 : 0 ≤ -(n ^ 2 * (e + 2)) / (e + 1) ^ 2 := by
    refine h1.trans_eq ?_
    field_simp
    ring
  have h3 : n = 0 := by
    by_contra hne
    have hpos : 0 < n ^ 2 * (e + 2) := by positivity
    have : -(n ^ 2 * (e + 2)) / (e + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.2 hpos) (by positivity)
    linarith
  have h4 := (integral_eq_zero_iff_of_nonneg (fun q => mul_self_nonneg (M.collision f q))
    (hK.integrable_mul hK)).1 h3
  filter_upwards [h4] with q hq
  simpa using hq

end Energy

end TransportData

end RadiativeBounds
