-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Sphere.CollisionL2
public import RadiativeBounds.Transport.PrimalDual
public import RadiativeBounds.Transport.SlabSystem
public import RadiativeBounds.Transport.ShellSystem

/-!
# Lemma 1: the void-safe primal-dual inequalities

The exact dissipation identity, the dual lower bound and the primal upper bound for the slab, in
terms of the positive square root of the collision operator, and the positivity statements of the
setup section.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- `R` is a collision square root exactly if it is a positive square root of the bounded operator
`K` on `L²`. -/
theorem isCollisionSqrt_iff {X : Type*} [MeasurableSpace X] {M : Medium X} {m : Measure X}
    [SFinite m] {R : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb)} :
    IsCollisionSqrt M (m.prod sphereProb) R ↔ R.IsPositive ∧ R * R = M.collisionL2 m := by
  constructor
  · intro h
    refine ⟨h.positive, ?_⟩
    ext1 f
    exact Lp.ext ((h.sq f).trans (M.coeFn_collisionL2 f).symm)
  · rintro ⟨hR, hRR⟩
    refine ⟨hR, fun f => ?_⟩
    have h1 : R (R f) = M.collisionL2 m f := by
      rw [← hRR]
      rfl
    rw [h1]
    exact M.coeFn_collisionL2 f

/-- The positive square root of the collision operator on `L²` of positions times directions exists
and is unique, for every medium and every s-finite measure `m` on the positions. -/
theorem existsUnique_collisionSqrt {X : Type*} [MeasurableSpace X] (M : Medium X)
    (m : Measure X) [SFinite m] :
    ∃! R : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb),
      IsCollisionSqrt M (m.prod sphereProb) R := by
  obtain ⟨S, hS, huniq⟩ := PositiveSqrt.existsUnique (M.isPositive_collisionL2 (m := m))
  exact ⟨S, isCollisionSqrt_iff.2 hS, fun R hR => huniq R (isCollisionSqrt_iff.1 hR)⟩

/-- The square root commutes with parity, so it maps even functions to even ones and odd functions to
odd ones. The measure is an s-finite measure on the positions times the uniform one on the sphere. -/
theorem IsCollisionSqrt.parity_comm {X : Type*} [MeasurableSpace X] {M : Medium X}
    {m : Measure X} [SFinite m]
    {R : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb)}
    (hR : IsCollisionSqrt M (m.prod sphereProb) R) (f h : Lp ℝ 2 (m.prod sphereProb))
    (hfh : h =ᵐ[m.prod sphereProb] parity f) :
    R h =ᵐ[m.prod sphereProb] parity (R f) := by
  obtain ⟨hpos, hsq⟩ := isCollisionSqrt_iff.1 hR
  have hRR : ∀ g, R (R g) = M.collisionL2 m g := fun g => by
    rw [← hsq]
    rfl
  set P := parityL2 m with hP
  -- the conjugate of `R` by parity is again a positive square root
  let R' : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb) :=
    P.toContinuousLinearMap ∘L R ∘L P.toContinuousLinearMap
  have hR'a : ∀ g, R' g = P (R (P g)) := fun _ => rfl
  have hR' : R'.IsPositive ∧ R' * R' = M.collisionL2 m := by
    refine ⟨(ContinuousLinearMap.isPositive_iff _).2 ⟨fun g k => ?_, fun g => ?_⟩, ?_⟩
    · change ⟪P (R (P g)), k⟫ = ⟪g, P (R (P k))⟫
      rw [hP, inner_parityL2_left, hpos.inner_left_eq_inner_right, inner_parityL2_left]
    · rw [hR'a, hP, inner_parityL2_left]
      exact hpos.inner_nonneg_left _
    · ext1 g
      change R' (R' g) = _
      rw [hR'a, hR'a, hP, parityL2_parityL2, hRR, collisionL2_parityL2, parityL2_parityL2]
  have hRR' : R' = R :=
    (PositiveSqrt.existsUnique (M.isPositive_collisionL2 (m := m))).unique hR' ⟨hpos, hsq⟩
  have hh : h = P f := Lp.ext (hfh.trans (coeFn_parityL2 f).symm)
  have h1 : R h = P (R f) := by
    rw [hh, ← parityL2_parityL2 (R (parityL2 m f)), ← hP, ← hR'a, hRR']
  rw [h1]
  exact coeFn_parityL2 _

/-- If `K^{1/2} q = g`, then `‖q‖²` bounds the dual energy of `g`: complete the square in
`⟪K^{1/2} f, q⟫`. -/
theorem IsCollisionSqrt.dual_energy {X : Type*} [MeasurableSpace X] {M : Medium X}
    {m : Measure X} [SFinite m]
    {R : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb)}
    (hR : IsCollisionSqrt M (m.prod sphereProb) R) (q : Lp ℝ 2 (m.prod sphereProb))
    {g : X × S2 → ℝ} (hg : R q =ᵐ[m.prod sphereProb] g)
    {f : X × S2 → ℝ} (hf : MemLp f 2 (m.prod sphereProb)) :
    -2 * ∫ p, f p * g p ∂(m.prod sphereProb) ≤
      (∫ p, f p * M.collision f p ∂(m.prod sphereProb)) + ‖q‖ ^ 2 := by
  have hF : hf.toLp f =ᵐ[m.prod sphereProb] f := hf.coeFn_toLp
  have h1 : ⟪R (hf.toLp f), q⟫ = ∫ p, f p * g p ∂(m.prod sphereProb) := by
    rw [hR.positive.inner_left_eq_inner_right]
    exact inner_Lp_eq _ _ hF hg
  have h2 : ‖R (hf.toLp f)‖ ^ 2 = ∫ p, f p * M.collision f p ∂(m.prod sphereProb) := by
    rw [← real_inner_self_eq_norm_sq, hR.positive.inner_left_eq_inner_right]
    exact inner_Lp_eq _ _ hF ((hR.sq _).trans (M.collision_congr_ae hF))
  have h3 := norm_add_sq_real (R (hf.toLp f)) q
  have h4 := sq_nonneg ‖R (hf.toLp f) + q‖
  rw [← h1, ← h2]
  linarith

variable (D : Slab) (M : Medium SlabPos) {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}

/-- **Lemma 1 (1), exact dissipation identity,** for every slab, every bounded measurable medium and
every admissible solution with the incoming intensities `1` and `0`. `A` is the reflectance, and
`(1 - A)/4` is the collision energy of the even and of the odd part plus the boundary term. -/
theorem lemma1_dissipation (hI : D.IsSolution M 1 0 I DI I0 IL) :
    (1 / 4) * (1 - fluxDown D.Lx D.Ly I0) =
      slabEnergy D M (evenPart I) + slabEnergy D M (oddPart I)
        + faceHalf D (fun q => oddPart I0 q ^ 2 + oddPart IL q ^ 2) := by
  have h : 1 * (1 * (1 - fluxDown D.Lx D.Ly I0) / 4) + 1 * (0 * (0 - fluxUp D.Lx D.Ly IL) / 4) =
      slabEnergy D M (evenPart I) + slabEnergy D M (oddPart I)
        + 1 * faceHalf D (fun q => oddPart I0 q ^ 2)
        + 1 * faceHalf D (fun q => oddPart IL q ^ 2) :=
    TransportData.Solution.dissipation D.valid (D.data_solution_iff.2 hI)
  have hodd := ((D.data_solution_iff.2 hI).mem_W.parts D.valid).2
  have h2 : faceHalf D (fun q => oddPart I0 q ^ 2 + oddPart IL q ^ 2) =
      faceHalf D (fun q => oddPart I0 q ^ 2) + faceHalf D (fun q => oddPart IL q ^ 2) :=
    D.valid.half_add hodd.memLp_trace0.integrable_sq hodd.memLp_traceL.integrable_sq
  rw [h2]
  linarith

/-- **Lemma 1 (2), void-safe dual lower bound**, for every odd trial function `t` of the transport
space with odd traces whose streaming derivative is `K₊^{1/2} q` with `q` even and square
integrable. The solution has the incoming intensities `1` and `0`. -/
theorem lemma1_dual (hI : D.IsSolution M 1 0 I DI I0 IL)
    {R : Lp ℝ 2 D.phase →L[ℝ] Lp ℝ 2 D.phase} (hR : IsCollisionSqrt M D.phase R)
    {t Dt : SlabPos × S2 → ℝ} {t0 tL : (ℝ × ℝ) × S2 → ℝ} (ht : D.W2 t Dt t0 tL)
    (hodd : parity t =ᵐ[D.phase] -t)
    (h0 : parity t0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -t0)
    (hL : parity tL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -tL)
    (q : Lp ℝ 2 D.phase) (hq : parity q =ᵐ[D.phase] q) (hRq : R q =ᵐ[D.phase] Dt) :
    2 * faceHalf D t0 - slabEnergy D M t - ‖q‖ ^ 2
        - faceHalf D (fun q => t0 q ^ 2 + tL q ^ 2) ≤
      (1 / 4) * (1 - fluxDown D.Lx D.Ly I0) := by
  have hQ : D.data.DualEnergyEven M Dt (‖q‖ ^ 2) := fun f hf _ =>
    IsCollisionSqrt.dual_energy (m := D.posMeasure) hR q hRq hf
  have h : 2 * (1 * 1 * faceHalf D t0 - 1 * 0 * faceHalf D tL) - slabEnergy D M t - ‖q‖ ^ 2
        - 1 * faceHalf D (fun q => t0 q ^ 2) - 1 * faceHalf D (fun q => tL q ^ 2) ≤
      1 * (1 * (1 - fluxDown D.Lx D.Ly I0) / 4) + 1 * (0 * (0 - fluxUp D.Lx D.Ly IL) / 4) :=
    TransportData.Solution.dual_bound D.valid (D.data_solution_iff.2 hI) (D.data_W_iff.2 ht)
      hodd h0 hL hQ
  have h2 : faceHalf D (fun q => t0 q ^ 2 + tL q ^ 2) =
      faceHalf D (fun q => t0 q ^ 2) + faceHalf D (fun q => tL q ^ 2) :=
    D.valid.half_add ht.memLp_trace0.integrable_sq ht.memLp_traceL.integrable_sq
  rw [h2]
  linarith

/-- **Lemma 1 (3), void-safe primal upper bound**, for every even trial function `t` of the
transport space with even traces whose streaming derivative is `K₋^{1/2} r` with `r` odd and square
integrable. The solution has the incoming intensities `1` and `0`. -/
theorem lemma1_primal (hI : D.IsSolution M 1 0 I DI I0 IL)
    {R : Lp ℝ 2 D.phase →L[ℝ] Lp ℝ 2 D.phase} (hR : IsCollisionSqrt M D.phase R)
    {t Dt : SlabPos × S2 → ℝ} {t0 tL : (ℝ × ℝ) × S2 → ℝ} (ht : D.W2 t Dt t0 tL)
    (heven : parity t =ᵐ[D.phase] t)
    (h0 : parity t0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] t0)
    (hL : parity tL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] tL)
    (r : Lp ℝ 2 D.phase) (hr : parity r =ᵐ[D.phase] -r) (hRr : R r =ᵐ[D.phase] Dt) :
    (1 / 4) * (1 - fluxDown D.Lx D.Ly I0) ≤
      slabEnergy D M t + ‖r‖ ^ 2 + faceHalf D (fun q => (1 - t0 q) ^ 2 + tL q ^ 2) := by
  have hQ : D.data.DualEnergyOdd M Dt (‖r‖ ^ 2) := fun f hf _ =>
    IsCollisionSqrt.dual_energy (m := D.posMeasure) hR r hRr hf
  have h : 1 * (1 * (1 - fluxDown D.Lx D.Ly I0) / 4) + 1 * (0 * (0 - fluxUp D.Lx D.Ly IL) / 4) ≤
      slabEnergy D M t + ‖r‖ ^ 2 + 1 * faceHalf D (fun q => (1 - t0 q) ^ 2)
        + 1 * faceHalf D (fun q => (0 - tL q) ^ 2) :=
    TransportData.Solution.primal_bound D.valid (D.data_solution_iff.2 hI) (D.data_W_iff.2 ht)
      heven h0 hL hQ
  have : IsFiniteMeasure (slabFace D.Lx D.Ly) := D.valid.isFiniteMeasure_face
  have h1 : MemLp (fun q => 1 - t0 q) 2 (slabFace D.Lx D.Ly) :=
    (memLp_const 1).sub ht.memLp_trace0
  have h2 : faceHalf D (fun q => (1 - t0 q) ^ 2 + tL q ^ 2) =
      faceHalf D (fun q => (1 - t0 q) ^ 2) + faceHalf D (fun q => tL q ^ 2) :=
    D.valid.half_add h1.integrable_sq ht.memLp_traceL.integrable_sq
  simp only [zero_sub, neg_sq] at h
  rw [h2]
  linarith

/-- The directions tangent to a plane form a null set. -/
theorem ae_inner_ne_zero (a : S2) : ∀ᵐ Ω : S2 ∂sphereProb,⟪(a : E3), (Ω : E3)⟫ ≠ 0 := by
  have hm : Measurable fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫ := by fun_prop
  have h : ∀ᵐ t ∂(sphereProb.map fun Ω : S2 => ⟪(a : E3), (Ω : E3)⟫), t ≠ 0 := by
    rw [map_inner_sphereProb]
    exact Measure.ae_smul_measure (ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))) _
  exact ae_of_ae_map hm.aemeasurable h

/-- Almost every direction is transversal to the faces of a slab. -/
theorem ae_mu_ne_zero : ∀ᵐ Ω ∂sphereProb, mu Ω ≠ 0 := by
  have h := ae_inner_ne_zero ⟨EuclideanSpace.single 2 1, by simp⟩
  filter_upwards [h] with Ω hΩ
  simpa [mu, EuclideanSpace.inner_single_left] using hΩ

theorem Slab.ae_c_ne_zero : ∀ᵐ q ∂D.data.F, D.data.c q ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae ae_mu_ne_zero

/-- The weak streaming derivative of the zero function is zero. -/
theorem Slab.deriv_ae_eq_zero {Du : SlabPos × S2 → ℝ} {u0 uL : (ℝ × ℝ) × S2 → ℝ}
    (h : D.data.W (fun _ => 0) Du u0 uL) : Du =ᵐ[D.data.P] 0 := by
  refine strip_ae_eq_zero D.Lx_pos D.Ly_pos isOpen_Ioo (fun z hz => hz.1.le) h.memLp_deriv
    fun R f hf => ?_
  have hg := h.green _ _ _ _ ⟨f, hf.test, rfl, rfl, rfl, rfl⟩
  have h0 : ∀ y Ω, f ((y, 0), Ω) = 0 := fun y Ω => hf.zero_notMem y 0 Ω fun h => lt_irrefl _ h.1
  have hL : ∀ y Ω, f ((y, D.L), Ω) = 0 := fun y Ω =>
    hf.zero_notMem y D.L Ω fun h => lt_irrefl _ h.2
  simp only [zero_mul, zero_add, h0, hL, mul_zero, integral_zero, sub_zero] at hg
  exact hg

/-- If a transport function in the slab is a multiple of its reflection, so are its traces. -/
theorem Slab.trace_parity {u Du : SlabPos × S2 → ℝ} {u0 uL : (ℝ × ℝ) × S2 → ℝ}
    (hu : D.data.W u Du u0 uL) (a : ℝ) (h : parity u =ᵐ[D.data.P] fun q => a * u q) :
    (parity u0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] fun q => a * u0 q) ∧
      parity uL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] fun q => a * uL q := by
  have h1 := (hu.parity D.valid).add D.valid (hu.smul D.valid (-a))
  have h2 := h1.congr D.valid (u' := fun _ => 0) (by
    filter_upwards [h] with q hq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq]
    ring) ae_eq_rfl h1.memLp_trace0 h1.memLp_traceL ae_eq_rfl ae_eq_rfl
  have h3 := h2.congr D.valid ae_eq_rfl (D.deriv_ae_eq_zero h2) h1.memLp_trace0 h1.memLp_traceL
    ae_eq_rfl ae_eq_rfl
  obtain ⟨k0, kL⟩ := D.trace_unique _ _ h3
  have key : ∀ {k k' : (ℝ × ℝ) × S2 → ℝ}, (k' + -a • k) =ᵐ[slabFace D.Lx D.Ly] 0 →
      k' =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] fun q => a * k q := by
    intro k k' hk
    have hm : Measurable fun q : (ℝ × ℝ) × S2 => ENNReal.ofReal |mu q.2| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (measurable_mu.comp measurable_snd))
    have e2 := (ae_withDensity_iff hm).1 hk
    filter_upwards [e2, D.ae_c_ne_zero] with q hq hc
    have e3 := hq (ENNReal.ofReal_pos.2 (abs_pos.2 hc)).ne'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e3
    linarith
  exact ⟨key k0, key kL⟩

/-- **Lemma 1, the traces of even and odd functions.** If a function in the transport space of the
slab is even, so are its traces, and if it is odd, so are its traces. So the conditions on the traces
in `lemma1_dual` and `lemma1_primal` follow from the parity of the trial function. -/
theorem lemma1_trace_parity {u Du : SlabPos × S2 → ℝ} {u0 uL : (ℝ × ℝ) × S2 → ℝ}
    (hu : D.W2 u Du u0 uL) :
    (parity u =ᵐ[D.phase] u →
      parity u0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] u0 ∧
        parity uL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] uL) ∧
    (parity u =ᵐ[D.phase] -u →
      parity u0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -u0 ∧
        parity uL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -uL) := by
  have hW := D.data_W_iff.2 hu
  constructor
  · intro h
    obtain ⟨h0, hL⟩ := D.trace_parity hW 1 (h.trans (ae_of_all _ fun q => (one_mul _).symm))
    exact ⟨h0.trans (ae_of_all _ fun q => one_mul _), hL.trans (ae_of_all _ fun q => one_mul _)⟩
  · intro h
    obtain ⟨h0, hL⟩ := D.trace_parity hW (-1)
      (h.trans (ae_of_all _ fun q => (neg_one_mul _).symm))
    exact ⟨h0.trans (ae_of_all _ fun q => neg_one_mul _),
      hL.trans (ae_of_all _ fun q => neg_one_mul _)⟩

/-- Almost every direction is transversal to a boundary sphere. -/
theorem ae_faceMu_ne_zero : ∀ᵐ q ∂sphereFaceProb, faceMu q ≠ 0 := by
  have hm : Measurable faceMu := by
    unfold faceMu
    fun_prop
  exact (Measure.ae_prod_iff_ae_ae (hm (measurableSet_singleton 0).compl)).2
    (Eventually.of_forall ae_inner_ne_zero)

/-- Positivity in the slab: with non-negative constant incoming intensities the solution and its
traces are non-negative, vacuum voids and conservative regions included. -/
theorem slab_positivity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hI : D.IsSolution M a b I DI I0 IL) :
    (∀ᵐ q ∂D.phase, 0 ≤ I q) ∧
      (∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 ≤ I0 q) ∧
      ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 ≤ IL q := by
  have hS := D.data_solution_iff.2 hI
  have hm : IsFiniteMeasure D.data.m := D.isFiniteMeasure_posMeasure
  obtain ⟨h0, hL, -⟩ := hS.outgoing_nonneg D.valid hm D.ae_c_ne_zero ha hb
  exact ⟨hS.nonneg D.valid hm one_pos one_pos ha hb D.escape, h0 one_pos, hL one_pos⟩

/-- The flux balance of the slab: what is neither reflected nor transmitted is absorbed. -/
theorem slab_flux_balance (hI : D.IsSolution M 1 0 I DI I0 IL) :
    1 - fluxDown D.Lx D.Ly I0 - fluxUp D.Lx D.Ly IL = 4 * ∫ q, M.χa q.1 * I q ∂D.phase := by
  have h : 1 * (1 - fluxDown D.Lx D.Ly I0) / 4 + 1 * (0 - fluxUp D.Lx D.Ly IL) / 4 =
      ∫ q, M.χa q.1 * I q ∂D.phase :=
    TransportData.Solution.flux_balance D.valid D.isFiniteMeasure_posMeasure
      (D.data_solution_iff.2 hI)
  linarith

/-- Flux conservation in a conservative slab with the incoming intensities `1` and `0`: `T + A =
1`. -/
theorem slab_flux_conservation (hc : M.Conservative) (hI : D.IsSolution M 1 0 I DI I0 IL) :
    fluxUp D.Lx D.Ly IL + fluxDown D.Lx D.Ly I0 = 1 := by
  have h := slab_flux_balance D M hI
  have h0 : ∀ x, M.χa x = 0 := fun x => by simp [Medium.χa, hc x]
  simp only [h0, zero_mul, integral_zero, mul_zero] at h
  linarith

/-- With the incoming intensities `1` and `0` the flux fractions of a slab lie between `0` and `1`,
and `A + T ≤ 1`. -/
theorem slab_flux_bounds (hI : D.IsSolution M 1 0 I DI I0 IL) :
    0 ≤ fluxDown D.Lx D.Ly I0 ∧ 0 ≤ fluxUp D.Lx D.Ly IL ∧
      fluxDown D.Lx D.Ly I0 + fluxUp D.Lx D.Ly IL ≤ 1 := by
  obtain ⟨hpos, h0, hL⟩ := slab_positivity D M zero_le_one le_rfl hI
  have h := slab_flux_balance D M hI
  have habs : 0 ≤ ∫ q, M.χa q.1 * I q ∂D.phase := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpos] with q hq
    exact mul_nonneg (M.χa_nonneg q.1) hq
  refine ⟨mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_),
    mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_), by linarith⟩
  · filter_upwards [h0] with q hq
    exact mul_nonneg (le_max_right _ _) hq
  · filter_upwards [hL] with q hq
    exact mul_nonneg (le_max_right _ _) hq

/-- The impact parameters of the two boundary spheres are positive. -/
theorem StaticMetric.bin_pos (G : StaticMetric) : 0 < G.bin :=
  div_pos G.Rin_pos (G.N_pos _ (left_mem_Icc.2 G.Rin_lt_Rout.le))

theorem StaticMetric.bout_pos (G : StaticMetric) : 0 < G.bout :=
  div_pos (G.Rin_pos.trans G.Rin_lt_Rout) (G.N_pos _ (right_mem_Icc.2 G.Rin_lt_Rout.le))

theorem StaticMetric.data_w0_pos (G : StaticMetric) : 0 < G.data.w0 := by
  have := G.bin_pos
  change 0 < 4 * Real.pi * G.bin ^ 2
  positivity

theorem StaticMetric.data_wL_pos (G : StaticMetric) : 0 < G.data.wL := by
  have := G.bout_pos
  change 0 < 4 * Real.pi * G.bout ^ 2
  positivity

/-- Outgoing traces of a curved shell are non-negative, trapped null geodesics or not. -/
theorem shell_outgoing_nonneg (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ}
    {Iin Iout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout) :
    (∀ᵐ q ∂sphereFaceProb, 0 ≤ Iin q) ∧ ∀ᵐ q ∂sphereFaceProb, 0 ≤ Iout q := by
  obtain ⟨h0, hL, -⟩ := (G.data_solution_iff.2 hI).outgoing_nonneg G.valid
    G.isFiniteMeasure_posMeasure ae_faceMu_ne_zero zero_le_one le_rfl
  exact ⟨h0 G.data_w0_pos, hL G.data_wL_pos⟩

/-- In the flat shell the function `x·Ω` increases with unit speed along every ray. -/
theorem flatStream_inner (q : E3 × S2) :
    flatStream (fun p : E3 × E3 => ⟪p.1, p.2⟫) q = 1 := by
  have h : fderiv ℝ (fun p : E3 × E3 => ⟪p.1, p.2⟫) (q.1, (q.2 : E3)) ((q.2 : E3), 0) =
      ⟪q.1, (0 : E3)⟫ + ⟪(q.2 : E3), (q.2 : E3)⟫ := by
    rw [fderiv_inner_apply ℝ differentiableAt_fst differentiableAt_snd]
    simp [fderiv_fst, fderiv_snd]
  rw [flatStream, h, inner_zero_right, zero_add, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow]

/-- Almost every point of the phase space lies over the shell. -/
theorem Shell.ae_mem_region (D : Shell) : ∀ᵐ q ∂D.phase, q.1 ∈ D.region :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)))

/-- **Positivity in the flat spherical shell.** For every bounded measurable medium, every admissible
solution with unit isotropic emission at `r = Rin` and nothing incoming at `r = Rout` is non-negative
almost everywhere. -/
theorem flatShell_positivity (D : Shell) (M : Medium E3) {I DI : E3 × S2 → ℝ}
    {Iin Iout : S2 × S2 → ℝ} (hI : D.IsSolution M I DI Iin Iout) :
    ∀ᵐ q ∂D.phase, 0 ≤ I q := by
  have ht : ContDiff ℝ 1 (fun p : E3 × E3 => ⟪p.1, p.2⟫) := contDiff_fst.inner ℝ contDiff_snd
  have hS := D.flat.data_solution_iff.2 (D.isSolution_iff_flat.1 hI)
  have h : ∀ᵐ q ∂D.flat.phase, 0 ≤ I q := by
    refine hS.nonneg D.flat.valid D.flat.isFiniteMeasure_posMeasure D.flat.data_w0_pos
      D.flat.data_wL_pos zero_le_one le_rfl ⟨_, _, _, _, ⟨_, ht, rfl, rfl, rfl, rfl⟩, ?_⟩
    change ∀ᵐ q ∂D.flat.phase, _
    rw [D.flat_phase]
    filter_upwards [D.ae_mem_region] with q hq
    rw [D.geodesicStream_flat ht q hq, flatStream_inner]
    exact one_pos
  rwa [D.flat_phase] at h

end RadiativeBounds
