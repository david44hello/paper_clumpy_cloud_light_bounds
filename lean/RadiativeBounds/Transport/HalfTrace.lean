-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.SlabSystem
public import RadiativeBounds.Transport.WeakStrong
public import RadiativeBounds.Sphere.Kernel

/-!
# Traces of a half-space function at every height

A member `u` of the transport space of the half-space has a square integrable trace on every section
`z = H`, and the norm of this trace is at most the norm of `u` and of its derivative above `H`. So
the traces tend to zero as `H → ∞`. For a `C¹` function the estimate is the divergence identity for
`s(μ) v²` above `H`, where `s` is a smooth replacement of the sign of `μ`, which is constant along
the rays. The general case follows by density.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

namespace HalfTrace

/-! ### A smooth sign of the cosine -/

/-- A smooth replacement of the sign of `μ`. -/
def smoothSign (ε : ℝ) (Ω : E3) : ℝ := Ω 2 / √(Ω 2 ^ 2 + ε ^ 2)

theorem contDiff_smoothSign {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (smoothSign ε) := by
  have h1 : ContDiff ℝ 1 fun Ω : E3 => Ω 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  exact h1.div (((h1.pow 2).add contDiff_const).sqrt fun Ω => by positivity) fun Ω => by positivity

theorem abs_smoothSign_le {ε : ℝ} (hε : 0 < ε) (Ω : E3) : |smoothSign ε Ω| ≤ 1 := by
  have h1 : 0 < √(Ω 2 ^ 2 + ε ^ 2) := by positivity
  rw [smoothSign, abs_div, abs_of_pos h1, div_le_one h1]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])

theorem le_mul_smoothSign {ε : ℝ} (hε : 0 < ε) (Ω : E3) : |Ω 2| - ε ≤ Ω 2 * smoothSign ε Ω := by
  have h1 : 0 < √(Ω 2 ^ 2 + ε ^ 2) := by positivity
  have h2 : √(Ω 2 ^ 2 + ε ^ 2) ≤ |Ω 2| + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs (Ω 2), abs_nonneg (Ω 2)]
  rw [smoothSign, ← mul_div_assoc, le_div_iff₀ h1]
  rcases le_total |Ω 2| ε with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) h1.le).trans (mul_self_nonneg _)
  · calc (|Ω 2| - ε) * √(Ω 2 ^ 2 + ε ^ 2) ≤ (|Ω 2| - ε) * (|Ω 2| + ε) :=
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h)
      _ ≤ Ω 2 * Ω 2 := by nlinarith [sq_abs (Ω 2), sq_nonneg ε]

theorem slabTest_dir {Lx Ly : ℝ} {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) :
    SlabTest Lx Ly fun p : SlabPos × E3 => g p.2 :=
  ⟨hg.comp contDiff_snd, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem slabStream_dir {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) (q : SlabPos × S2) :
    slabStream (fun p : SlabPos × E3 => g p.2) q = 0 := by
  have h1 : HasFDerivAt (fun p : SlabPos × E3 => g p.2)
      ((fderiv ℝ g (q.2 : E3)).comp (ContinuousLinearMap.snd ℝ SlabPos E3)) (q.1, (q.2 : E3)) :=
    ((hg.differentiable one_ne_zero (q.2 : E3)).hasFDerivAt).comp (q.1, (q.2 : E3))
      (ContinuousLinearMap.snd ℝ SlabPos E3).hasFDerivAt
  rw [slabStream, h1.fderiv]
  simp

/-! ### The estimate for `C¹` functions -/

variable {Lx Ly : ℝ}

/-- The part of the phase space above the height `H`. -/
def above (H : ℝ) : Set (SlabPos × S2) := {q | H ≤ q.1.2}

theorem measurableSet_above (H : ℝ) : MeasurableSet (above H) :=
  measurableSet_le measurable_const (by fun_prop)

theorem strip_eq_restrict (H : ℝ) : stripPhase Lx Ly (Ioo 0 H) =
    (stripPhase Lx Ly (Ioi 0)).restrict (above H)ᶜ := by
  have h5 : (above H)ᶜ = ((univ : Set (ℝ × ℝ)) ×ˢ Iio H) ×ˢ (univ : Set S2) := by
    ext q
    simp [above]
  rw [h5, stripPhase, stripPhase, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio]

/-- The light through the section `z = H` is bounded by the energy above it. -/
theorem trace_sq_le (hx : 0 < Lx) (hy : 0 < Ly) {t : SlabPos × E3 → ℝ} (ht : SlabTest Lx Ly t)
    (hR : ∃ R, ∀ y z Ω, R ≤ z → t ((y, z), Ω) = 0) {H : ℝ} (hH : 0 < H) :
    ∫ q, |mu q.2| * t ((q.1, H), (q.2 : E3)) ^ 2 ∂((cellProb Lx Ly).prod sphereProb) ≤
      ∫ q in above H, (t (q.1, (q.2 : E3)) ^ 2 + slabStream t q ^ 2)
        ∂stripPhase Lx Ly (Ioi 0) := by
  have hV := halfData_valid hx hy
  let D : Slab := ⟨Lx, Ly, H, hx, hy, hH⟩
  have hprob := isProbabilityMeasure_cellProb hx hy
  set F := (cellProb Lx Ly).prod sphereProb with hF
  set P := stripPhase Lx Ly (Ioi 0) with hP
  have hcore : (halfData Lx Ly).Core _ _ _ _ := ⟨t, ht, hR, rfl, rfl, rfl, rfl⟩
  obtain ⟨m1, m2, -, -⟩ := hV.core_memLp hcore
  have hE : Integrable (fun q : SlabPos × S2 => t (q.1, (q.2 : E3)) ^ 2 + slabStream t q ^ 2) P :=
    m1.integrable_sq.add m2.integrable_sq
  -- the trace is bounded
  have hcD : D.data.Core _ _ _ _ := ⟨t, ht, rfl, rfl, rfl, rfl⟩
  obtain ⟨C, -, hC⟩ := D.valid.core_bounded hcD
  have hms := (D.valid.core_measurable hcD).2.2.2
  have hsq : Integrable (fun q : (ℝ × ℝ) × S2 => t ((q.1, H), (q.2 : E3)) ^ 2) F := by
    refine Integrable.of_bound (hms.pow 2) (C ^ 2) ?_
    filter_upwards [hC] with q hq
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hq.2 2
  have hmsq : Integrable (fun q : (ℝ × ℝ) × S2 => |mu q.2| * t ((q.1, H), (q.2 : E3)) ^ 2) F := by
    refine hsq.bdd_mul (c := 1)
      (continuous_mu.abs.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_mu_le q.2
  set K := ∫ q, t ((q.1, H), (q.2 : E3)) ^ 2 ∂F with hK
  have hK0 : 0 ≤ K := integral_nonneg fun q => sq_nonneg _
  -- the divergence identity with the smooth sign
  have key : ∀ ε : ℝ, 0 < ε → ∫ q, |mu q.2| * t ((q.1, H), (q.2 : E3)) ^ 2 ∂F ≤
      (∫ q in above H, (t (q.1, (q.2 : E3)) ^ 2 + slabStream t q ^ 2) ∂P) + ε * K := by
    intro ε hε
    have hs := contDiff_smoothSign hε
    set w : SlabPos × E3 → ℝ := (fun p => smoothSign ε p.2) * (t * t) with hw
    have hwT : SlabTest Lx Ly w := (slabTest_dir hs).mul (ht.mul ht)
    have hwR : ∃ R, ∀ y z Ω, R ≤ z → w ((y, z), Ω) = 0 := by
      obtain ⟨R, hR⟩ := hR
      exact ⟨R, fun y z Ω hz => by simp [hw, hR y z Ω hz]⟩
    have hwD : ∀ q : SlabPos × S2, slabStream w q =
        smoothSign ε (q.2 : E3) * (2 * (t (q.1, (q.2 : E3)) * slabStream t q)) := by
      intro q
      rw [hw, slabStream_mul (slabTest_dir (Lx := Lx) (Ly := Ly) hs).1 (ht.mul ht).1,
        slabStream_mul ht.1 ht.1]
      simp only [slabStream_dir hs]
      ring
    have hwc : (halfData Lx Ly).Core _ _ _ _ := ⟨w, hwT, hwR, rfl, rfl, rfl, rfl⟩
    have hwi : Integrable (slabStream w) P := (hV.core_integrable hwc).2
    have e1 : ∫ q, slabStream w q ∂P = -∫ q, mu q.2 * w ((q.1, 0), (q.2 : E3)) ∂F := by
      have h := hV.core_div hwc
      change ∫ q, slabStream w q ∂P = 0 * _ - 1 * ∫ q, mu q.2 * w ((q.1, 0), (q.2 : E3)) ∂F at h
      rw [h, zero_mul, one_mul, zero_sub]
    have e2 := integral_slabStream hx hy hH hwT
    rw [strip_eq_restrict] at e2
    have e3 := integral_add_compl (measurableSet_above H) hwi
    have e4 : ∫ q, mu q.2 * w ((q.1, H), (q.2 : E3)) ∂F = -∫ q in above H, slabStream w q ∂P := by
      linarith
    have e5 : -∫ q in above H, slabStream w q ∂P ≤
        ∫ q in above H, (t (q.1, (q.2 : E3)) ^ 2 + slabStream t q ^ 2) ∂P := by
      rw [← integral_neg]
      refine integral_mono hwi.integrableOn.neg hE.integrableOn fun q => ?_
      have h1 := abs_smoothSign_le hε (q.2 : E3)
      have h2 : |2 * (t (q.1, (q.2 : E3)) * slabStream t q)| ≤
          t (q.1, (q.2 : E3)) ^ 2 + slabStream t q ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (t (q.1, (q.2 : E3)) + slabStream t q),
          sq_nonneg (t (q.1, (q.2 : E3)) - slabStream t q)]
      simp only [hwD]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2
    have e6 : ∫ q, |mu q.2| * t ((q.1, H), (q.2 : E3)) ^ 2 ∂F - ε * K ≤
        ∫ q, mu q.2 * w ((q.1, H), (q.2 : E3)) ∂F := by
      rw [hK, ← integral_const_mul, ← integral_sub hmsq (hsq.const_mul ε)]
      have hwcD : D.data.Core _ _ _ _ := ⟨w, hwT, rfl, rfl, rfl, rfl⟩
      obtain ⟨Cw, -, hCw⟩ := D.valid.core_bounded hwcD
      have hwm := (D.valid.core_measurable hwcD).2.2.2
      have hwint : Integrable (fun q : (ℝ × ℝ) × S2 => mu q.2 * w ((q.1, H), (q.2 : E3))) F := by
        refine Integrable.of_bound
          ((continuous_mu.comp continuous_snd).aestronglyMeasurable.mul hwm) Cw ?_
        filter_upwards [hCw] with q hq
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mu_le q.2)).trans hq.2
      refine integral_mono (hmsq.sub (hsq.const_mul ε)) hwint fun q => ?_
      have h1 := le_mul_smoothSign hε (q.2 : E3)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (t ((q.1, H), (q.2 : E3))))
      simp only [hw, Pi.mul_apply, mu]
      calc |(q.2 : E3) 2| * t ((q.1, H), (q.2 : E3)) ^ 2 - ε * t ((q.1, H), (q.2 : E3)) ^ 2
          = (|(q.2 : E3) 2| - ε) * t ((q.1, H), (q.2 : E3)) ^ 2 := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hK1 : 0 < K + 1 := by linarith
  refine (key (δ / (K + 1)) (by positivity)).trans ?_
  have : δ / (K + 1) * K ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
    nlinarith
  linarith

theorem strip_le (H : ℝ) : stripPhase Lx Ly (Ioo 0 H) ≤ stripPhase Lx Ly (Ioi 0) := by
  rw [strip_eq_restrict]
  exact Measure.restrict_le_self

/-- The section of a `C¹` function is square integrable. -/
theorem memLp_section (hx : 0 < Lx) (hy : 0 < Ly) {t : SlabPos × E3 → ℝ} (ht : SlabTest Lx Ly t)
    {H : ℝ} (hH : 0 < H) :
    MemLp (fun q : (ℝ × ℝ) × S2 => t ((q.1, H), (q.2 : E3))) 2 (slabFace Lx Ly) := by
  let D : Slab := ⟨Lx, Ly, H, hx, hy, hH⟩
  have hcD : D.data.Core _ _ _ _ := ⟨t, ht, rfl, rfl, rfl, rfl⟩
  exact (D.valid.core_memLp hcD).2.2.2

theorem eLpNorm_eq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : eLpNorm f 2 μ = ENNReal.ofReal √(∫ a, f a ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  congr 2
  · refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp
  · norm_num

theorem sqrt_add_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The estimate as an inequality between norms. -/
theorem eLpNorm_trace_le (hx : 0 < Lx) (hy : 0 < Ly) {t : SlabPos × E3 → ℝ}
    (ht : SlabTest Lx Ly t) (hR : ∃ R, ∀ y z Ω, R ≤ z → t ((y, z), Ω) = 0) {H : ℝ} (hH : 0 < H) :
    eLpNorm (fun q : (ℝ × ℝ) × S2 => t ((q.1, H), (q.2 : E3))) 2 (slabFace Lx Ly) ≤
      eLpNorm (fun q : SlabPos × S2 => t (q.1, (q.2 : E3))) 2
          ((stripPhase Lx Ly (Ioi 0)).restrict (above H)) +
        eLpNorm (slabStream t) 2 ((stripPhase Lx Ly (Ioi 0)).restrict (above H)) := by
  have hV := halfData_valid hx hy
  let D : Slab := ⟨Lx, Ly, H, hx, hy, hH⟩
  have hcore : (halfData Lx Ly).Core _ _ _ _ := ⟨t, ht, hR, rfl, rfl, rfl, rfl⟩
  have hcD : D.data.Core _ _ _ _ := ⟨t, ht, rfl, rfl, rfl, rfl⟩
  have m1 : MemLp (fun q : SlabPos × S2 => t (q.1, (q.2 : E3))) 2 (stripPhase Lx Ly (Ioi 0)) :=
    (hV.core_memLp hcore).1
  have m2 : MemLp (slabStream t) 2 (stripPhase Lx Ly (Ioi 0)) := (hV.core_memLp hcore).2.1
  have m3 : MemLp (fun q : (ℝ × ℝ) × S2 => t ((q.1, H), (q.2 : E3))) 2 (slabFace Lx Ly) :=
    (D.valid.core_memLp hcD).2.2.2
  have m1' := m1.restrict (above H)
  have m2' := m2.restrict (above H)
  rw [eLpNorm_eq_sqrt m3]
  refine (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (?_ : _ ≤
    (∫ q in above H, t (q.1, (q.2 : E3)) ^ 2 ∂stripPhase Lx Ly (Ioi 0)) +
      ∫ q in above H, slabStream t q ^ 2 ∂stripPhase Lx Ly (Ioi 0)))).trans ?_
  · rw [← integral_add m1'.integrable_sq m2'.integrable_sq]
    refine le_trans (le_of_eq ?_) (trace_sq_le hx hy ht hR hH)
    have h := D.valid.integral_weight zero_le_one
      fun q : (ℝ × ℝ) × S2 => t ((q.1, H), (q.2 : E3)) ^ 2
    rw [ENNReal.ofReal_one, one_smul, one_mul] at h
    exact h
  · refine (ENNReal.ofReal_le_ofReal (sqrt_add_le_add ?_ ?_)).trans ?_
    · exact integral_nonneg fun q => sq_nonneg _
    · exact integral_nonneg fun q => sq_nonneg _
    · rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      exact add_le_add (eLpNorm_eq_sqrt m1').ge (eLpNorm_eq_sqrt m2').ge

/-! ### Traces of members of the transport space -/

/-- A sequence of square integrable functions whose differences tend to zero has a limit. -/
theorem exists_limit {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : ℕ → α → ℝ}
    (hJ : ∀ n, MemLp (J n) 2 μ) {a : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (hdiff : ∀ n m, eLpNorm (J n - J m) 2 μ ≤ a n + a m) :
    ∃ g : α → ℝ, MemLp g 2 μ ∧ Tendsto (fun n => eLpNorm (J n - g) 2 μ) atTop (𝓝 0) := by
  have hcau : CauchySeq fun n => (hJ n).toLp (J n) := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have h2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds h2))
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Lp.edist_toLp_toLp]
    calc _ ≤ a n + a m := hdiff n m
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN n hn) (hN m hm)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨g, Lp.memLp g, (tendsto_iff_edist_tendsto_0.1 hg).congr fun n => ?_⟩
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((hJ n).coeFn_toLp.sub ae_eq_rfl)

/-- Members of the transport space of the half-space are limits of `C¹` functions that vanish at
large heights. -/
theorem exists_approx (hx : 0 < Lx) (hy : 0 < Ly) {u Du : SlabPos × S2 → ℝ}
    {u0 : (ℝ × ℝ) × S2 → ℝ} (h : HalfW2 Lx Ly u Du u0) :
    ∃ t : ℕ → SlabPos × E3 → ℝ, (∀ n, SlabTest Lx Ly (t n)) ∧
      (∀ n, ∃ R, ∀ y z Ω, R ≤ z → t n ((y, z), Ω) = 0) ∧
      Tendsto (fun n => eLpNorm ((fun q : SlabPos × S2 => t n (q.1, (q.2 : E3))) - u) 2
        (stripPhase Lx Ly (Ioi 0))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (slabStream (t n) - Du) 2 (stripPhase Lx Ly (Ioi 0))) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ((fun q : (ℝ × ℝ) × S2 => t n ((q.1, 0), (q.2 : E3))) - u0) 2
        (slabFace Lx Ly)) atTop (𝓝 0) := by
  obtain ⟨v, Dv, v0, vL, hc, l1, l2, l3, -⟩ :=
    (halfData_valid hx hy).strong_of_W (halfData_W_of Lx Ly h)
  choose t ht hR ev eDv ev0 _ using hc
  obtain rfl : v = fun n q => t n (q.1, (q.2 : E3)) := funext ev
  obtain rfl : Dv = fun n => slabStream (t n) := funext eDv
  obtain rfl : v0 = fun n q => t n ((q.1, 0), (q.2 : E3)) := funext ev0
  have hface : ENNReal.ofReal (halfData Lx Ly).w0 • (halfData Lx Ly).face = slabFace Lx Ly := by
    change ENNReal.ofReal 1 • slabFace Lx Ly = _
    rw [ENNReal.ofReal_one, one_smul]
  rw [hface] at l3
  exact ⟨t, ht, hR, l1, l2, l3⟩

/-- Limits of `C¹` functions belong to the transport space of the slab. -/
theorem slab_W2_of_limit (D : Slab) {t : ℕ → SlabPos × E3 → ℝ}
    (ht : ∀ n, SlabTest D.Lx D.Ly (t n)) {u Du : SlabPos × S2 → ℝ} {u0 g : (ℝ × ℝ) × S2 → ℝ}
    (m0 : MemLp u0 2 (slabFace D.Lx D.Ly)) (mg : MemLp g 2 (slabFace D.Lx D.Ly))
    (l1 : Tendsto (fun n => eLpNorm ((fun q : SlabPos × S2 => t n (q.1, (q.2 : E3))) - u) 2
      D.data.P) atTop (𝓝 0))
    (l2 : Tendsto (fun n => eLpNorm (slabStream (t n) - Du) 2 D.data.P) atTop (𝓝 0))
    (l3 : Tendsto (fun n => eLpNorm
      ((fun q : (ℝ × ℝ) × S2 => t n ((q.1, 0), (q.2 : E3))) - u0) 2 (slabFace D.Lx D.Ly)) atTop
      (𝓝 0))
    (l4 : Tendsto (fun n => eLpNorm
      ((fun q : (ℝ × ℝ) × S2 => t n ((q.1, D.L), (q.2 : E3))) - g) 2 (slabFace D.Lx D.Ly)) atTop
      (𝓝 0)) : D.W2 u Du u0 g := by
  have hface : ENNReal.ofReal D.data.w0 • D.data.face = slabFace D.Lx D.Ly := by
    change ENNReal.ofReal 1 • slabFace D.Lx D.Ly = _
    rw [ENNReal.ofReal_one, one_smul]
  have hfaceL : ENNReal.ofReal D.data.wL • D.data.face = slabFace D.Lx D.Ly := hface
  refine D.data_W_iff.1 (D.valid.W_of_strong m0 mg ⟨fun n q => t n (q.1, (q.2 : E3)),
    fun n => slabStream (t n), fun n q => t n ((q.1, 0), (q.2 : E3)),
    fun n q => t n ((q.1, D.L), (q.2 : E3)), fun n => ⟨t n, ht n, rfl, rfl, rfl, rfl⟩,
    l1, l2, ?_, ?_⟩)
  · rw [hface]
    exact l3
  · rw [hfaceL]
    exact l4

/-- The estimate for the difference of two `C¹` functions. -/
theorem eLpNorm_trace_sub_le (hx : 0 < Lx) (hy : 0 < Ly) {t s : SlabPos × E3 → ℝ}
    (ht : SlabTest Lx Ly t) (hs : SlabTest Lx Ly s)
    (hR : ∃ R, ∀ y z Ω, R ≤ z → t ((y, z), Ω) = 0) (hR' : ∃ R, ∀ y z Ω, R ≤ z → s ((y, z), Ω) = 0)
    {H : ℝ} (hH : 0 < H) (u Du : SlabPos × S2 → ℝ) :
    eLpNorm ((fun q : (ℝ × ℝ) × S2 => t ((q.1, H), (q.2 : E3))) -
        fun q => s ((q.1, H), (q.2 : E3))) 2 (slabFace Lx Ly) ≤
      (eLpNorm ((fun q : SlabPos × S2 => t (q.1, (q.2 : E3))) - u) 2 (stripPhase Lx Ly (Ioi 0)) +
        eLpNorm (slabStream t - Du) 2 (stripPhase Lx Ly (Ioi 0))) +
      (eLpNorm ((fun q : SlabPos × S2 => s (q.1, (q.2 : E3))) - u) 2 (stripPhase Lx Ly (Ioi 0)) +
        eLpNorm (slabStream s - Du) 2 (stripPhase Lx Ly (Ioi 0))) := by
  have hd : SlabTest Lx Ly (t + (-1 : ℝ) • s) := ht.add (hs.smul (-1))
  have hdR : ∃ R, ∀ y z Ω, R ≤ z → (t + (-1 : ℝ) • s) ((y, z), Ω) = 0 := by
    obtain ⟨R, h1⟩ := hR
    obtain ⟨R', h2⟩ := hR'
    exact ⟨max R R', fun y z Ω hz => by
      simp [h1 y z Ω ((le_max_left _ _).trans hz), h2 y z Ω ((le_max_right _ _).trans hz)]⟩
  have h1 := eLpNorm_trace_le hx hy hd hdR hH
  have e1 : (fun q : (ℝ × ℝ) × S2 => (t + (-1 : ℝ) • s) ((q.1, H), (q.2 : E3))) =
      (fun q => t ((q.1, H), (q.2 : E3))) - fun q => s ((q.1, H), (q.2 : E3)) := by
    funext q
    simp [sub_eq_add_neg]
  have e2 : (fun q : SlabPos × S2 => (t + (-1 : ℝ) • s) (q.1, (q.2 : E3))) =
      ((fun q => t (q.1, (q.2 : E3))) - u) - ((fun q => s (q.1, (q.2 : E3))) - u) := by
    funext q
    simp [sub_eq_add_neg]
  have e3 : slabStream (t + (-1 : ℝ) • s) = (slabStream t - Du) - (slabStream s - Du) := by
    rw [slabStream_add ht.1 (hs.smul (-1)).1, slabStream_smul hs.1]
    funext q
    simp [sub_eq_add_neg]
  rw [e1, e2, e3] at h1
  refine h1.trans ((add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans ?_)
  refine (add_le_add (eLpNorm_sub_le (by norm_num)) (eLpNorm_sub_le (by norm_num))).trans
    (le_of_eq ?_)
  ring

theorem eLpNorm_le_sub_add {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (hμν : μ ≤ ν)
    (p r : α → ℝ) : eLpNorm p 2 μ ≤ eLpNorm (p - r) 2 ν + eLpNorm r 2 μ := by
  have h := eLpNorm_add_le (f := p - r) (g := r) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add (eLpNorm_mono_measure _ hμν) le_rfl)

/-- A member of the transport space of the half-space has a trace on the section `z = H`. With it,
the restriction to `0 < z < H` belongs to the transport space of the slab, and the norm of the trace
is at most the norm of the function and of its derivative above `H`. -/
theorem exists_trace (hx : 0 < Lx) (hy : 0 < Ly) {u Du : SlabPos × S2 → ℝ}
    {u0 : (ℝ × ℝ) × S2 → ℝ} (h : HalfW2 Lx Ly u Du u0) {H : ℝ} (hH : 0 < H) :
    ∃ J, (⟨Lx, Ly, H, hx, hy, hH⟩ : Slab).W2 u Du u0 J ∧
      eLpNorm J 2 (slabFace Lx Ly) ≤
        eLpNorm u 2 ((stripPhase Lx Ly (Ioi 0)).restrict (above H)) +
          eLpNorm Du 2 ((stripPhase Lx Ly (Ioi 0)).restrict (above H)) := by
  obtain ⟨t, ht, hR, l1, l2, l3⟩ := exists_approx hx hy h
  have mJ : ∀ n, MemLp (fun q : (ℝ × ℝ) × S2 => t n ((q.1, H), (q.2 : E3))) 2 (slabFace Lx Ly) :=
    fun n => memLp_section hx hy (ht n) hH
  have la := l1.add l2
  rw [add_zero] at la
  obtain ⟨g, mg, lJ⟩ := exists_limit mJ la fun n m =>
    eLpNorm_trace_sub_le hx hy (ht n) (ht m) (hR n) (hR m) hH u Du
  have hle := strip_le (Lx := Lx) (Ly := Ly) H
  refine ⟨g, slab_W2_of_limit ⟨Lx, Ly, H, hx, hy, hH⟩ ht h.memLp_trace0 mg
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l1 (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hle)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l2 (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ hle) l3 lJ, ?_⟩
  -- the bound passes to the limit
  have hlim := (lJ.add la).add_const
    (eLpNorm u 2 ((stripPhase Lx Ly (Ioi 0)).restrict (above H)) +
      eLpNorm Du 2 ((stripPhase Lx Ly (Ioi 0)).restrict (above H)))
  rw [add_zero, zero_add] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  have h1 := eLpNorm_sub_le (f := fun q : (ℝ × ℝ) × S2 => t n ((q.1, H), (q.2 : E3)))
    (g := (fun q : (ℝ × ℝ) × S2 => t n ((q.1, H), (q.2 : E3))) - g) (μ := slabFace Lx Ly)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [sub_sub_cancel] at h1
  have h2 := eLpNorm_trace_le hx hy (ht n) (hR n) hH
  have hQ : (stripPhase Lx Ly (Ioi 0)).restrict (above H) ≤ stripPhase Lx Ly (Ioi 0) :=
    Measure.restrict_le_self
  have h3 := eLpNorm_le_sub_add hQ (fun q : SlabPos × S2 => t n (q.1, (q.2 : E3))) u
  have h4 := eLpNorm_le_sub_add hQ (slabStream (t n)) Du
  refine (h1.trans (add_le_add (h2.trans (add_le_add h3 h4)) le_rfl)).trans (le_of_eq ?_)
  ring

/-- The trace on the upper face of a slab is unique up to a null set. -/
theorem trace_ae_eq (D : Slab) {u Du : SlabPos × S2 → ℝ} {u0 J J' : (ℝ × ℝ) × S2 → ℝ}
    (h : D.W2 u Du u0 J) (h' : D.W2 u Du u0 J') : J =ᵐ[slabFace D.Lx D.Ly] J' := by
  have h1 := (D.data_W_iff.2 h).add D.valid ((D.data_W_iff.2 h').smul D.valid (-1))
  have e : ∀ {α : Type} (f : α → ℝ), f + (-1 : ℝ) • f = fun _ => 0 := fun f => by
    funext q
    simp
  rw [e u, e Du] at h1
  filter_upwards [(D.trace_unique _ _ h1).2] with q hq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
  linarith

/-! ### The flux -/

theorem slabFace_univ_le (hx : 0 < Lx) (hy : 0 < Ly) : slabFace Lx Ly univ ≤ 1 := by
  have hprob := isProbabilityMeasure_cellProb hx hy
  rw [slabFace, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc _ ≤ ∫⁻ _, 1 ∂((cellProb Lx Ly).prod sphereProb) := lintegral_mono fun q => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (abs_mu_le q.2)
    _ = 1 := by simp

/-- The upward flux is at most four times the norm of the trace. -/
theorem abs_fluxUp_le (hx : 0 < Lx) (hy : 0 < Ly) {J : (ℝ × ℝ) × S2 → ℝ}
    (hJ : MemLp J 2 (slabFace Lx Ly)) :
    |fluxUp Lx Ly J| ≤ 4 * (eLpNorm J 2 (slabFace Lx Ly)).toReal := by
  have h1 : ‖∫ q, max (mu q.2) 0 * J q ∂((cellProb Lx Ly).prod sphereProb)‖ₑ ≤
      eLpNorm J 2 (slabFace Lx Ly) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm : Measurable fun q : (ℝ × ℝ) × S2 => ENNReal.ofReal |mu q.2| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (measurable_mu.comp measurable_snd))
    have h2 : ∫⁻ q, ‖max (mu q.2) 0 * J q‖ₑ ∂((cellProb Lx Ly).prod sphereProb) ≤
        ∫⁻ q, ‖J q‖ₑ ∂slabFace Lx Ly := by
      rw [slabFace, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine lintegral_mono fun q => ?_
      simp only [Pi.mul_apply, eNorm_mul]
      refine mul_le_mul_left ?_ _
      rw [Real.eNorm_eq_ofReal (le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
    refine h2.trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hJ.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hJ.aestronglyMeasurable).trans ?_
    refine mul_le_of_le_one_right' (ENNReal.rpow_le_one (slabFace_univ_le hx hy) ?_)
    norm_num
  have h3 := ENNReal.toReal_mono hJ.eLpNorm_ne_top h1
  rw [toReal_eNorm, Real.norm_eq_abs] at h3
  rw [fluxUp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- The norm above the height `H` tends to zero. -/
theorem tendsto_above {f : SlabPos × S2 → ℝ} (hf : MemLp f 2 (stripPhase Lx Ly (Ioi 0))) :
    Tendsto (fun H => eLpNorm f 2 ((stripPhase Lx Ly (Ioi 0)).restrict (above H))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun H => ∫ q in above H, f q ^ 2 ∂stripPhase Lx Ly (Ioi 0)) atTop (𝓝 0) := by
    have h2 : ∀ H, ∫ q in above H, f q ^ 2 ∂stripPhase Lx Ly (Ioi 0) =
        ∫ q, (above H).indicator (fun q => f q ^ 2) q ∂stripPhase Lx Ly (Ioi 0) := fun H =>
      (integral_indicator (measurableSet_above H)).symm
    simp only [h2]
    have h3 := tendsto_integral_filter_of_dominated_convergence
      (μ := stripPhase Lx Ly (Ioi 0)) (l := (atTop : Filter ℝ))
      (F := fun H q => (above H).indicator (fun q => f q ^ 2) q) (f := fun _ => 0)
      (fun q => f q ^ 2)
      (Eventually.of_forall fun H =>
        hf.integrable_sq.aestronglyMeasurable.indicator (measurableSet_above H))
      (Eventually.of_forall fun H => Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) q)]
        exact indicator_le_self' (fun _ _ => sq_nonneg _) q)
      hf.integrable_sq
      (Eventually.of_forall fun q => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop q.1.2] with H hH
        exact (indicator_of_notMem (by simpa [above] using hH) _).symm)
    simpa using h3
  have h4 : ∀ H, eLpNorm f 2 ((stripPhase Lx Ly (Ioi 0)).restrict (above H)) =
      ENNReal.ofReal √(∫ q in above H, f q ^ 2 ∂stripPhase Lx Ly (Ioi 0)) := fun H =>
    eLpNorm_eq_sqrt (hf.restrict _)
  simp only [h4]
  have h5 := ENNReal.tendsto_ofReal (h1.sqrt)
  simpa using h5

/-- The upward flux through the section `z = H` tends to zero as `H → ∞`. -/
theorem tendsto_fluxUp (hx : 0 < Lx) (hy : 0 < Ly) {u Du : SlabPos × S2 → ℝ}
    {u0 : (ℝ × ℝ) × S2 → ℝ} (h : HalfW2 Lx Ly u Du u0) {J : ℝ → (ℝ × ℝ) × S2 → ℝ}
    (hJ : ∀ H, ∀ hH : 0 < H, (⟨Lx, Ly, H, hx, hy, hH⟩ : Slab).W2 u Du u0 (J H)) :
    Tendsto (fun H => fluxUp Lx Ly (J H)) atTop (𝓝 0) := by
  have m1 : MemLp u 2 (stripPhase Lx Ly (Ioi 0)) := h.memLp
  have m2 : MemLp Du 2 (stripPhase Lx Ly (Ioi 0)) := h.memLp_deriv
  have l1 := (tendsto_above m1).add (tendsto_above m2)
  rw [add_zero] at l1
  have l2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp l1
  have l3 := l2.const_mul 4
  rw [ENNReal.toReal_zero, mul_zero] at l3
  refine squeeze_zero_norm' ?_ l3
  filter_upwards [eventually_gt_atTop 0] with H hH
  obtain ⟨g, hg, hgle⟩ := exists_trace hx hy h hH
  have mH : MemLp (J H) 2 (slabFace Lx Ly) := (hJ H hH).memLp_traceL
  have hae : J H =ᵐ[slabFace Lx Ly] g :=
    trace_ae_eq (⟨Lx, Ly, H, hx, hy, hH⟩ : Slab) (hJ H hH) hg
  have h1 := abs_fluxUp_le hx hy mH
  rw [eLpNorm_congr_ae hae] at h1
  rw [Real.norm_eq_abs]
  refine h1.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ hgle) (by norm_num))
  exact ENNReal.add_ne_top.2
    ⟨(m1.restrict (above H)).eLpNorm_ne_top, (m2.restrict (above H)).eLpNorm_ne_top⟩

end HalfTrace

end RadiativeBounds
