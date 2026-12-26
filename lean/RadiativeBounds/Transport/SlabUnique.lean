-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.SlabTools

/-!
# Uniqueness and traces on a horizontally periodic strip

* `strip_ae_eq_zero`: a square integrable function on the strip that is orthogonal to all
  horizontally periodic bounded `C¹` functions with bounded derivative and with support in a
  bounded range of heights inside the strip vanishes.
* `face_ae_eq_zero`: the same for integrable functions on a face.
* `SlabBump`: the class of those test functions. The ray integral of such a function solves
  `φ - Ω·∇φ = f` and vanishes on the outgoing parts of the faces.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff

namespace RadiativeBounds

variable {Lx Ly : ℝ}

/-! ### The period cell as a torus -/

/-- The covering map `x ↦ e^{2πi x/ℓ}` of the circle. -/
def circ (l x : ℝ) : ℂ := Complex.exp (((2 * Real.pi / l * x : ℝ) : ℂ) * Complex.I)

theorem contDiff_circ (l : ℝ) : ContDiff ℝ ∞ (circ l) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => ((2 * Real.pi / l * x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (h1.mul contDiff_const).cexp

theorem circ_add_period {l : ℝ} (hl : 0 < l) (x : ℝ) : circ l (x + l) = circ l x := by
  have h1 : (((2 * Real.pi / l * (x + l) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi / l * x : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    have h2 : 2 * Real.pi / l * (x + l) = 2 * Real.pi / l * x + 2 * Real.pi := by
      field_simp
    rw [h2]
    push_cast
    ring
  rw [circ, h1, Complex.exp_periodic]
  rfl

theorem injOn_circ {l : ℝ} (hl : 0 < l) : InjOn (circ l) (Ioc 0 l) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
  have h1 := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, Complex.add_im] at h1
  have h2 : 2 * Real.pi / l * x = 2 * Real.pi / l * y + n * (2 * Real.pi) := by
    simpa using h1
  have h3 : x = y + n * l := by
    have hpi := Real.pi_pos
    field_simp at h2
    linarith
  have h4 : (n : ℝ) < 1 := by
    by_contra h
    nlinarith [hx.1, hx.2, hy.1, hy.2, not_lt.1 h]
  have h5 : (-1 : ℝ) < n := by
    by_contra h
    nlinarith [hx.1, hx.2, hy.1, hy.2, not_lt.1 h]
  have h6 : n = 0 := by
    have h7 : n < 1 := by exact_mod_cast h4
    have h8 : -1 < n := by exact_mod_cast h5
    omega
  simpa [h6] using h3

theorem lipschitzWith_circ (l : ℝ) : LipschitzWith (Real.nnabs (2 * Real.pi / l)) (circ l) := by
  refine lipschitzWith_of_nnNorm_deriv_le ((contDiff_circ l).differentiable (by simp)) fun x => ?_
  have h1 : HasDerivAt (circ l) (circ l x * (((2 * Real.pi / l : ℝ) : ℂ) * Complex.I)) x := by
    have h2 : HasDerivAt (fun x : ℝ => ((2 * Real.pi / l * x : ℝ) : ℂ))
        ((2 * Real.pi / l : ℝ) : ℂ) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi / l)).ofReal_comp
    exact (h2.mul_const Complex.I).cexp
  rw [h1.deriv, ← NNReal.coe_le_coe, coe_nnNorm, norm_mul, circ, Complex.norm_exp_ofReal_mul_I,
    one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  rfl

/-! ### Density on a face -/

/-- A face integrable function that is orthogonal to all horizontally periodic `C¹` functions
vanishes almost everywhere. -/
theorem face_ae_eq_zero (hx : 0 < Lx) (hy : 0 < Ly) {g : (ℝ × ℝ) × S2 → ℝ}
    (hg : Integrable g ((cellProb Lx Ly).prod sphereProb))
    (h : ∀ w : (ℝ × ℝ) × E3 → ℝ, ContDiff ℝ 1 w →
      (∀ x y Ω, w ((x + Lx, y), Ω) = w ((x, y), Ω)) →
      (∀ x y Ω, w ((x, y + Ly), Ω) = w ((x, y), Ω)) →
      ∫ q, g q * w (q.1, (q.2 : E3)) ∂((cellProb Lx Ly).prod sphereProb) = 0) :
    ∀ᵐ q ∂((cellProb Lx Ly).prod sphereProb), g q = 0 := by
  have hcx : Continuous (circ Lx) := (contDiff_circ Lx).continuous
  have hcy : Continuous (circ Ly) := (contDiff_circ Ly).continuous
  refine ae_eq_zero_of_integral_comp (V := (ℂ × ℂ) × E3)
    (s := (Ioc 0 Lx ×ˢ Ioc 0 Ly) ×ˢ univ)
    ((measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ)
    ((Measure.quasiMeasurePreserving_fst.ae ae_mem_cell).mono fun q hq => ⟨hq, mem_univ _⟩)
    (e := fun q : (ℝ × ℝ) × S2 => ((circ Lx q.1.1, circ Ly q.1.2), (q.2 : E3)))
    (by fun_prop) ?_ isOpen_univ (fun _ _ => mem_univ _) (fun K _ => hg.integrableOn)
    fun G hG _ _ => ?_
  · rintro ⟨⟨x, y⟩, Ω⟩ ⟨⟨hx1, hy1⟩, -⟩ ⟨⟨x', y'⟩, Ω'⟩ ⟨⟨hx2, hy2⟩, -⟩ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨⟨injOn_circ hx hx1 hx2 heq.1.1, injOn_circ hy hy1 hy2 heq.1.2⟩, Subtype.ext heq.2⟩
  · refine h (fun p => G ((circ Lx p.1.1, circ Ly p.1.2), p.2)) ?_ ?_ ?_
    · refine (hG.of_le (by simp)).comp ?_
      exact ((((contDiff_circ Lx).of_le (by simp)).comp (contDiff_fst.comp contDiff_fst)).prodMk
        (((contDiff_circ Ly).of_le (by simp)).comp (contDiff_snd.comp contDiff_fst))).prodMk
          contDiff_snd
    · intro x y Ω
      simp only [circ_add_period hx]
    · intro x y Ω
      simp only [circ_add_period hy]

/-! ### Density on the strip -/

/-- Horizontally periodic `C¹` functions, bounded with bounded derivative, that vanish outside
the heights `S` and above the height `R`. -/
structure SlabBump (Lx Ly : ℝ) (S : Set ℝ) (R : ℝ) (f : SlabPos × E3 → ℝ) : Prop where
  test : SlabTest Lx Ly f
  bounded : ∃ C, (∀ p, |f p| ≤ C) ∧ ∀ p, ‖fderiv ℝ f p‖ ≤ C
  zero_notMem : ∀ y z Ω, z ∉ S → f ((y, z), Ω) = 0
  zero_above : ∀ y z Ω, R ≤ z → f ((y, z), Ω) = 0

/-- The map of phase space to the space where the torus is embedded. -/
def torusMap (Lx Ly : ℝ) (p : SlabPos × E3) : (ℂ × ℂ) × (ℝ × E3) :=
  ((circ Lx p.1.1.1, circ Ly p.1.1.2), (p.1.2, p.2))

theorem contDiff_torusMap (Lx Ly : ℝ) : ContDiff ℝ ∞ (torusMap Lx Ly) :=
  (((contDiff_circ Lx).comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).prodMk
    ((contDiff_circ Ly).comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

theorem exists_lipschitz_torusMap (Lx Ly : ℝ) : ∃ K, LipschitzWith K (torusMap Lx Ly) :=
  ⟨_, (((lipschitzWith_circ Lx).comp
      (LipschitzWith.prod_fst.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_fst))).prodMk
    ((lipschitzWith_circ Ly).comp
      (LipschitzWith.prod_snd.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_fst)))).prodMk
    ((LipschitzWith.prod_snd.comp LipschitzWith.prod_fst).prodMk LipschitzWith.prod_snd)⟩

/-- Smooth functions with compact support on the space of the embedded torus give test
functions. -/
theorem slabBump_comp (hx : 0 < Lx) (hy : 0 < Ly) {S : Set ℝ} {G : (ℂ × ℂ) × (ℝ × E3) → ℝ}
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hGS : tsupport G ⊆ {w | w.2.1 ∈ S}) : ∃ R, SlabBump Lx Ly S R (G ∘ torusMap Lx Ly) := by
  have hz : IsCompact ((fun w : (ℂ × ℂ) × (ℝ × E3) => w.2.1) '' tsupport G) :=
    hGc.isCompact.image (by fun_prop)
  obtain ⟨R, hR⟩ := hz.bddAbove
  obtain ⟨K, hK⟩ := exists_lipschitz_torusMap Lx Ly
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  have hT1 : ContDiff ℝ 1 (torusMap Lx Ly) := (contDiff_torusMap Lx Ly).of_le (by simp)
  obtain ⟨C, hC⟩ := hGc.exists_bound_of_continuous hG.continuous
  obtain ⟨C', hC'⟩ := (hGc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hG1.continuous_fderiv one_ne_zero)
  have hzero : ∀ y z Ω, z ∉ (fun w : (ℂ × ℂ) × (ℝ × E3) => w.2.1) '' tsupport G →
      (G ∘ torusMap Lx Ly) ((y, z), Ω) = 0 := by
    intro y z Ω hzn
    have h1 : G (torusMap Lx Ly ((y, z), Ω)) = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
      hzn ⟨torusMap Lx Ly ((y, z), Ω), hmem, rfl⟩
    exact h1
  refine ⟨R + 1, ⟨⟨hG1.comp hT1, ?_, ?_⟩, ⟨max C (C' * K), ?_, ?_⟩, ?_, ?_⟩⟩
  · intro x y z Ω
    simp only [Function.comp_apply, torusMap, circ_add_period hx]
  · intro x y z Ω
    simp only [Function.comp_apply, torusMap, circ_add_period hy]
  · intro p
    exact (hC _).trans (le_max_left _ _)
  · intro p
    refine le_trans ?_ (le_max_right _ _)
    rw [fderiv_comp p (hG1.differentiable one_ne_zero _) (hT1.differentiable one_ne_zero _)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (hC' _) (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _)
      ((norm_nonneg _).trans (hC' 0))
  · intro y z Ω hzS
    refine hzero y z Ω ?_
    rintro ⟨w, hw, rfl⟩
    exact hzS (hGS hw)
  · intro y z Ω hRz
    refine hzero y z Ω fun hmem => ?_
    linarith [hR hmem]

/-- A square integrable function on the strip that is orthogonal to all `SlabBump` functions
vanishes almost everywhere. -/
theorem strip_ae_eq_zero (hx : 0 < Lx) (hy : 0 < Ly) {S : Set ℝ} (hS : IsOpen S)
    (hS0 : ∀ z ∈ S, 0 ≤ z) {u : SlabPos × S2 → ℝ} (hu : MemLp u 2 (stripPhase Lx Ly S))
    (h : ∀ R f, SlabBump Lx Ly S R f →
      ∫ q, u q * f (q.1, (q.2 : E3)) ∂stripPhase Lx Ly S = 0) :
    ∀ᵐ q ∂stripPhase Lx Ly S, u q = 0 := by
  have hcont : Continuous fun q : SlabPos × S2 => torusMap Lx Ly (q.1, (q.2 : E3)) :=
    (contDiff_torusMap Lx Ly).continuous.comp (by fun_prop)
  refine ae_eq_zero_of_integral_comp (V := (ℂ × ℂ) × (ℝ × E3))
    (s := ((Ioc 0 Lx ×ˢ Ioc 0 Ly) ×ˢ S) ×ˢ univ)
    (((measurableSet_Ioc.prod measurableSet_Ioc).prod hS.measurableSet).prod MeasurableSet.univ)
    ((ae_mem_strip hS.measurableSet).mono fun q hq => ⟨hq, mem_univ _⟩)
    (e := fun q : SlabPos × S2 => torusMap Lx Ly (q.1, (q.2 : E3))) hcont.measurable ?_
    (U := {w | w.2.1 ∈ S}) (hS.preimage (by fun_prop)) (fun q hq => hq.1.2) (fun K hK => ?_)
    fun G hG hGc hGS => ?_
  · rintro ⟨⟨⟨x, y⟩, z⟩, Ω⟩ ⟨⟨⟨hx1, hy1⟩, -⟩, -⟩ ⟨⟨⟨x', y'⟩, z'⟩, Ω'⟩ ⟨⟨⟨hx2, hy2⟩, -⟩, -⟩ heq
    simp only [torusMap, Prod.mk.injEq] at heq ⊢
    exact ⟨⟨⟨injOn_circ hx hx1 hx2 heq.1.1, injOn_circ hy hy1 hy2 heq.1.2⟩, heq.2.1⟩,
      Subtype.ext heq.2.2⟩
  · obtain ⟨R, hR⟩ := (hK.image (by fun_prop :
      Continuous fun w : (ℂ × ℂ) × (ℝ × E3) => w.2.1)).bddAbove
    have h1 : stripPhase Lx Ly S ((fun q : SlabPos × S2 => torusMap Lx Ly (q.1, (q.2 : E3))) ⁻¹' K)
        < ⊤ := by
      refine (measure_mono fun q hq => ?_).trans_lt
        ((stripPhase_le hx hy hS0 R).trans_lt ENNReal.ofReal_lt_top)
      exact hR ⟨_, hq, rfl⟩
    have h2 : IsFiniteMeasure ((stripPhase Lx Ly S).restrict
        ((fun q : SlabPos × S2 => torusMap Lx Ly (q.1, (q.2 : E3))) ⁻¹' K)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact (hu.restrict _).integrable one_le_two
  · obtain ⟨R, hR⟩ := slabBump_comp hx hy hG hGc hGS
    exact h R _ hR

/-! ### The ray integral of a bump function -/

namespace SlabBump

variable {S : Set ℝ} {R : ℝ} {f : SlabPos × E3 → ℝ}

theorem slabTest_ray (hf : SlabBump Lx Ly S R f) : SlabTest Lx Ly (rayIntegral f slabGen) := by
  obtain ⟨C, hC, hC'⟩ := hf.bounded
  refine ⟨contDiff_rayIntegral hf.test.1 hC hC', fun x y z Ω => ?_, fun x y z Ω => ?_⟩
  · unfold rayIntegral
    congr 1
    funext s
    have h1 := hf.test.2.1 (x + s * Ω 0) (y + s * Ω 1) (z + s * Ω 2) Ω
    simp only [slabGen_apply, slabDir, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, smul_zero,
      add_zero, add_right_comm x Lx]
    rw [h1]
  · unfold rayIntegral
    congr 1
    funext s
    have h1 := hf.test.2.2 (x + s * Ω 0) (y + s * Ω 1) (z + s * Ω 2) Ω
    simp only [slabGen_apply, slabDir, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, smul_zero,
      add_zero, add_right_comm y Ly]
    rw [h1]

theorem slabStream_ray (hf : SlabBump Lx Ly S R f) (q : SlabPos × S2) :
    slabStream (rayIntegral f slabGen) q =
      rayIntegral f slabGen (q.1, (q.2 : E3)) - f (q.1, (q.2 : E3)) := by
  obtain ⟨C, hC, hC'⟩ := hf.bounded
  exact fderiv_rayIntegral_apply hf.test.1 hC hC' slabGen_slabGen _

theorem ray_eq_zero {y : ℝ × ℝ} {z : ℝ} {Ω : E3}
    (h : ∀ s : ℝ, 0 < s → ∀ y', f ((y', z + s * Ω 2), Ω) = 0) :
    rayIntegral f slabGen ((y, z), Ω) = 0 := by
  unfold rayIntegral
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  simp only [slabGen_apply, slabDir, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, smul_zero,
    add_zero]
  rw [show y + (s * Ω 0, s * Ω 1) = (y.1 + s * Ω 0, y.2 + s * Ω 1) from rfl, h s hs, mul_zero]

/-- The ray integral vanishes where the rays leave through the first face. -/
theorem ray_first (hf : SlabBump Lx Ly S R f) (hS : ∀ z ∈ S, 0 < z) (y : ℝ × ℝ) {Ω : E3}
    (hΩ : Ω 2 ≤ 0) : rayIntegral f slabGen ((y, 0), Ω) = 0 :=
  ray_eq_zero fun s hs y' => hf.zero_notMem _ _ _ fun hmem => by
    have := hS _ hmem
    nlinarith

/-- The ray integral vanishes where the rays leave through the last face. -/
theorem ray_last (hf : SlabBump Lx Ly S R f) {L : ℝ} (hS : ∀ z ∈ S, z < L) (y : ℝ × ℝ) {Ω : E3}
    (hΩ : 0 ≤ Ω 2) : rayIntegral f slabGen ((y, L), Ω) = 0 :=
  ray_eq_zero fun s hs y' => hf.zero_notMem _ _ _ fun hmem => by
    have := hS _ hmem
    nlinarith

end SlabBump

/-! ### Traces -/

theorem integrable_mu_mul {g : (ℝ × ℝ) × S2 → ℝ} (hg : MemLp g 2 (slabFace Lx Ly)) :
    Integrable (fun q => mu q.2 * g q) ((cellProb Lx Ly).prod sphereProb) := by
  have hc : Measurable fun q : (ℝ × ℝ) × S2 => mu q.2 := measurable_mu.comp measurable_snd
  have hfin : IsFiniteMeasure (slabFace Lx Ly) := by
    refine isFiniteMeasure_withDensity_ofReal (Integrable.hasFiniteIntegral ?_)
    refine (integrable_const (1 : ℝ)).mono' hc.abs.aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_mu_le q.2
  have h1 : Integrable (fun q : (ℝ × ℝ) × S2 => |mu q.2| * g q)
      ((cellProb Lx Ly).prod sphereProb) := by
    have := (integrable_withDensity_iff_integrable_smul' (g := g) (μ := (cellProb Lx Ly).prod
      sphereProb) (f := fun q => ENNReal.ofReal |mu q.2|) hc.abs.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).1 (hg.integrable one_le_two)
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using this
  have h2 : Integrable (fun q : (ℝ × ℝ) × S2 => (mu q.2 / |mu q.2|) * (|mu q.2| * g q))
      ((cellProb Lx Ly).prod sphereProb) := by
    refine h1.bdd_mul (c := 1) (hc.div hc.abs).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_abs]
    exact div_self_le_one _
  refine h2.congr (Eventually.of_forall fun q => ?_)
  by_cases h0 : mu q.2 = 0
  · simp [h0]
  · have : |mu q.2| ≠ 0 := abs_ne_zero.2 h0
    simp only
    field_simp

/-- A trace that is orthogonal, with the weight `μ`, to all horizontally periodic `C¹` functions
vanishes. -/
theorem slabTrace_ae_eq_zero (hx : 0 < Lx) (hy : 0 < Ly) {g : (ℝ × ℝ) × S2 → ℝ}
    (hg : MemLp g 2 (slabFace Lx Ly))
    (h : ∀ w : (ℝ × ℝ) × E3 → ℝ, ContDiff ℝ 1 w →
      (∀ x y Ω, w ((x + Lx, y), Ω) = w ((x, y), Ω)) →
      (∀ x y Ω, w ((x, y + Ly), Ω) = w ((x, y), Ω)) →
      ∫ q, mu q.2 * g q * w (q.1, (q.2 : E3)) ∂((cellProb Lx Ly).prod sphereProb) = 0) :
    g =ᵐ[slabFace Lx Ly] 0 := by
  have h1 := face_ae_eq_zero hx hy (integrable_mu_mul hg) h
  have hc : Measurable fun q : (ℝ × ℝ) × S2 => mu q.2 := measurable_mu.comp measurable_snd
  rw [slabFace, EventuallyEq, ae_withDensity_iff hc.abs.ennreal_ofReal]
  filter_upwards [h1] with q hq h2
  rcases mul_eq_zero.1 hq with h3 | h3
  · simp [h3] at h2
  · exact h3

/-- A product of a function of the height and a function on a face. -/
theorem slabTest_mul_height {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) {w : (ℝ × ℝ) × E3 → ℝ}
    (hw : ContDiff ℝ 1 w) (hwx : ∀ x y Ω, w ((x + Lx, y), Ω) = w ((x, y), Ω))
    (hwy : ∀ x y Ω, w ((x, y + Ly), Ω) = w ((x, y), Ω)) :
    SlabTest Lx Ly fun p => b p.1.2 * w (p.1.1, p.2) := by
  refine ⟨(hb.comp (contDiff_snd.comp contDiff_fst)).mul
    (hw.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)), fun x y z Ω => ?_,
    fun x y z Ω => ?_⟩
  · simp only [hwx]
  · simp only [hwy]

/-! ### Cut-off at large heights -/

theorem slabStream_cut {b : ℝ → ℝ} {b' : ℝ} {v : SlabPos × E3 → ℝ} (hv : ContDiff ℝ 1 v)
    (q : SlabPos × S2) (hb : HasDerivAt b b' q.1.2) :
    slabStream (fun p => b p.1.2 * v p) q =
      b q.1.2 * slabStream v q + b' * mu q.2 * v (q.1, (q.2 : E3)) := by
  let ht : SlabPos × E3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ SlabPos E3)
  have h1 : HasFDerivAt (fun p : SlabPos × E3 => b p.1.2) (b' • ht) (q.1, (q.2 : E3)) :=
    HasDerivAt.comp_hasFDerivAt (q.1, (q.2 : E3)) hb ht.hasFDerivAt
  have h2 : HasFDerivAt (fun p => b p.1.2 * v p) _ (q.1, (q.2 : E3)) :=
    h1.mul (hv.differentiable one_ne_zero (q.1, (q.2 : E3))).hasFDerivAt
  rw [slabStream, h2.fderiv, slabStream]
  change b q.1.2 * fderiv ℝ v (q.1, (q.2 : E3)) (slabDir (q.2 : E3), 0) +
    v (q.1, (q.2 : E3)) * (b' * mu q.2) = _
  ring

/-- In the half-space the cut-off error vanishes in the limit. -/
theorem half_orthogonal (hx : 0 < Lx) (hy : 0 < Ly) {u : SlabPos × S2 → ℝ}
    (hu : MemLp u 2 (stripPhase Lx Ly (Ioi 0))) {R : ℝ} {f : SlabPos × E3 → ℝ}
    (hf : SlabBump Lx Ly (Ioi 0) R f)
    (h : ∀ v, SlabTest Lx Ly v → (∃ R, ∀ y z Ω, R ≤ z → v ((y, z), Ω) = 0) →
      (∀ y (Ω : E3), Ω 2 ≤ 0 → v ((y, 0), Ω) = 0) →
      ∫ q, (u q * slabStream v q + -1 * u q * v (q.1, (q.2 : E3))) ∂stripPhase Lx Ly (Ioi 0) = 0) :
    ∫ q, u q * f (q.1, (q.2 : E3)) ∂stripPhase Lx Ly (Ioi 0) = 0 := by
  have hS0 : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ z := fun z hz => le_of_lt hz
  obtain ⟨C, hC, -⟩ := hf.bounded
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ1 : ContDiff ℝ 1 β := β.contDiff
  have hβc : Continuous (deriv β) := hβ1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (β.hasCompactSupport.deriv).exists_bound_of_continuous hβc
  have hβ0 : ∀ x : ℝ, 2 < x → deriv β x = 0 := by
    intro x hx2
    by_contra hne
    have h1 := support_deriv_subset hne
    rw [β.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    exact absurd ((le_abs_self x).trans h1) (not_le.2 hx2)
  set φ := rayIntegral f slabGen with hφ
  have hφT : SlabTest Lx Ly φ := hf.slabTest_ray
  have hφC : ∀ p, |φ p| ≤ C := fun p => abs_rayIntegral_le hC p
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set I := ∫ q, u q * f (q.1, (q.2 : E3)) ∂stripPhase Lx Ly (Ioi 0) with hI
  set A := ∫ q, u q ^ 2 ∂stripPhase Lx Ly (Ioi 0) with hA
  have husq : Integrable (fun q => u q ^ 2) (stripPhase Lx Ly (Ioi 0)) :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  have hfm : MemLp (fun q : SlabPos × S2 => f (q.1, (q.2 : E3))) 2 (stripPhase Lx Ly (Ioi 0)) :=
    memLp_strip hx hy measurableSet_Ioi hS0 (continuous_slab_restrict hf.test.1) (H := R)
      fun q _ hq => hf.zero_above q.1.1 q.1.2 _ hq.le
  have key : ∀ m : ℕ, 1 ≤ m → R ≤ m → |I| ≤ (A + 2 * (M * C) ^ 2) / m := by
    intro m hm1 hmR
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm0 : (0 : ℝ) < m := one_pos.trans_le hm
    set n : ℝ := (m : ℝ) ^ 2 with hn
    have hn0 : 0 < n := by positivity
    have hnm : (m : ℝ) ≤ n := by nlinarith
    let r : SlabPos × S2 → ℝ := fun q => deriv β (q.1.2 / n) / n * mu q.2 * φ (q.1, (q.2 : E3))
    have hrc : Continuous r :=
      (((hβc.comp (by fun_prop : Continuous fun q : SlabPos × S2 => q.1.2 / n)).div_const n).mul
        (continuous_mu.comp continuous_snd)).mul (continuous_slab_restrict hφT.1)
    have hr0 : ∀ q : SlabPos × S2, q.1.2 ∈ Ioi (0 : ℝ) → 2 * n < q.1.2 → r q = 0 := by
      intro q _ hq
      have h1 : 2 < q.1.2 / n := by rwa [lt_div_iff₀ hn0]
      simp [r, hβ0 _ h1]
    have hrm : MemLp r 2 (stripPhase Lx Ly (Ioi 0)) :=
      memLp_strip hx hy measurableSet_Ioi hS0 hrc hr0
    have hrb : ∀ q : SlabPos × S2, |r q| ≤ M * C / n := by
      intro q
      have h1 : |deriv β (q.1.2 / n)| ≤ M := hM _
      calc |r q| = |deriv β (q.1.2 / n)| / n * |mu q.2| * |φ (q.1, (q.2 : E3))| := by
            simp only [r, abs_mul, abs_div, abs_of_pos hn0]
        _ ≤ M / n * 1 * C := by
            gcongr
            · exact abs_mu_le _
            · exact hφC _
        _ = M * C / n := by ring
    -- the equation for the cut-off test function
    have hdiv : ContDiff ℝ 1 fun z : ℝ => β (z / n) := hβ1.comp (contDiff_id.div_const n)
    have hder : ∀ z : ℝ, HasDerivAt (fun z : ℝ => β (z / n)) (deriv β (z / n) / n) z := by
      intro z
      have h1 := (hβ1.differentiable one_ne_zero (z / n)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℝ => z / n) (1 / n) z := (hasDerivAt_id z).div_const n
      have h3 := h1.comp z h2
      rw [mul_one_div] at h3
      exact h3
    have h1 := h (fun p => β (p.1.2 / n) * φ p)
      ⟨(hdiv.comp (contDiff_snd.comp contDiff_fst)).mul hφT.1,
        fun x y z Ω => by simp only [hφT.2.1 x y z Ω], fun x y z Ω => by simp only [hφT.2.2 x y z Ω]⟩
      ⟨2 * n, fun y z Ω hz => by
        have h2 : β (z / n) = 0 := by
          refine β.zero_of_le_dist ?_
          rw [Real.dist_eq, sub_zero]
          exact ((le_div_iff₀ hn0).2 hz).trans (le_abs_self _)
        simp only [h2, zero_mul]⟩
      (fun y Ω hΩ => by
        simp only [hφ, hf.ray_first (fun z hz => hz) y hΩ, mul_zero])
    have h2 : ∀ᵐ q ∂stripPhase Lx Ly (Ioi 0),
        u q * slabStream (fun p => β (p.1.2 / n) * φ p) q +
          -1 * u q * (β (q.1.2 / n) * φ (q.1, (q.2 : E3))) =
        u q * r q - u q * f (q.1, (q.2 : E3)) := by
      filter_upwards [ae_mem_strip measurableSet_Ioi] with q hq
      have hz : 0 < q.1.2 := hq.2
      rw [slabStream_cut (b := fun z => β (z / n)) hφT.1 q (hder _), hφ, hf.slabStream_ray]
      have h3 : β (q.1.2 / n) * f (q.1, (q.2 : E3)) = f (q.1, (q.2 : E3)) := by
        rcases le_total R q.1.2 with hR | hR
        · have : f (q.1, (q.2 : E3)) = 0 := hf.zero_above q.1.1 q.1.2 _ hR
          rw [this, mul_zero]
        · have : β (q.1.2 / n) = 1 := by
            refine β.one_of_mem_closedBall ?_
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (div_pos hz hn0)]
            exact (div_le_one hn0).2 (hR.trans (hmR.trans hnm))
          rw [this, one_mul]
      simp only [r]
      linear_combination (-u q) * h3
    have hur : Integrable (fun q => u q * r q) (stripPhase Lx Ly (Ioi 0)) :=
      hu.integrable_mul_two hrm
    have huf : Integrable (fun q : SlabPos × S2 => u q * f (q.1, (q.2 : E3)))
      (stripPhase Lx Ly (Ioi 0)) := hu.integrable_mul_two hfm
    have h4 : I = ∫ q, u q * r q ∂stripPhase Lx Ly (Ioi 0) := by
      have h5 := (integral_congr_ae h2).symm.trans h1
      rw [integral_sub hur huf] at h5
      rw [hI]
      linarith
    -- the bound of the error
    have h7 : ∀ᵐ q ∂stripPhase Lx Ly (Ioi 0), ‖u q * r q‖ ≤ 1 / m * u q ^ 2 +
        {q : SlabPos × S2 | q.1.2 ≤ 2 * n}.indicator (fun _ => m * (M * C / n) ^ 2) q := by
      filter_upwards [ae_mem_strip measurableSet_Ioi] with q hq
      by_cases hq2 : q.1.2 ≤ 2 * n
      · rw [indicator_of_mem (by exact hq2), Real.norm_eq_abs, abs_mul]
        have h8 : |r q| ^ 2 ≤ (M * C / n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hrb q) 2
        have h9 : 0 ≤ 1 / (m : ℝ) * (|u q| - m * |r q|) ^ 2 := by positivity
        have h10 : 1 / (m : ℝ) * (|u q| - m * |r q|) ^ 2 =
            1 / m * u q ^ 2 - 2 * (|u q| * |r q|) + m * |r q| ^ 2 := by
          rw [← sq_abs (u q)]
          field_simp
          ring
        have h11 : (m : ℝ) * |r q| ^ 2 ≤ m * (M * C / n) ^ 2 :=
          mul_le_mul_of_nonneg_left h8 hm0.le
        nlinarith [mul_nonneg (abs_nonneg (u q)) (abs_nonneg (r q))]
      · rw [indicator_of_notMem (by exact hq2), hr0 q hq.2 (not_le.1 hq2), mul_zero, norm_zero]
        positivity
    have hind := integrable_indicator_height hx hy hS0 (2 * n) (m * (M * C / n) ^ 2)
    have h12 : |I| ≤ ∫ q, (1 / m * u q ^ 2 +
        {q : SlabPos × S2 | q.1.2 ≤ 2 * n}.indicator (fun _ => m * (M * C / n) ^ 2) q)
          ∂stripPhase Lx Ly (Ioi 0) := by
      rw [h4, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le ((husq.const_mul _).add hind) h7
    rw [integral_add (husq.const_mul _) hind, integral_const_mul,
      integral_indicator (measurableSet_height_le _), setIntegral_const, smul_eq_mul] at h12
    have h13 : (stripPhase Lx Ly (Ioi 0)).real {q : SlabPos × S2 | q.1.2 ≤ 2 * n} ≤ 2 * n := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      exact stripPhase_le hx hy hS0 (2 * n)
    have h14 : (stripPhase Lx Ly (Ioi 0)).real {q : SlabPos × S2 | q.1.2 ≤ 2 * n} *
        (m * (M * C / n) ^ 2) ≤ 2 * n * (m * (M * C / n) ^ 2) :=
      mul_le_mul_of_nonneg_right h13 (by positivity)
    have h15 : 2 * n * (m * (M * C / n) ^ 2) = 2 * (M * C) ^ 2 / m := by
      rw [hn]
      field_simp
    calc |I| ≤ _ := h12
      _ ≤ 1 / m * A + 2 * (M * C) ^ 2 / m := by rw [← h15]; gcongr
      _ = _ := by ring
  have hlim : |I| ≤ 0 := by
    refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (A + 2 * (M * C) ^ 2)) ?_
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈R⌉₊] with m hm1 hm2
    exact key m hm1 ((Nat.le_ceil R).trans (by exact_mod_cast hm2))
  exact abs_nonpos_iff.1 hlim

end RadiativeBounds
