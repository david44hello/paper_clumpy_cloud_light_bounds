-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Lemma1
public import RadiativeBounds.Main.Theorem2
public import RadiativeBounds.Main.Theorem4
public import RadiativeBounds.Main.Theorem5
public import RadiativeBounds.Transport.Existence

/-!
# Admissible solutions exist

The theorems of the paper speak about admissible solutions. This file shows that there is one in
every case, so no theorem is empty: for every bounded medium in a slab, in a flat shell and in a
curved shell (vacuum voids, conservative regions and trapped rays included), and for every
half-space whose absorption is bounded below. In the slab and in the flat shell it is unique.
It also states the positivity of the setup section for arbitrary non-negative incoming data.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-! ### The slab -/

/-- Supersolutions in a slab are non-negative. -/
theorem Slab.nonneg_of_supersolution (D : Slab) (M : Medium SlabPos)
    {u Du : SlabPos × S2 → ℝ} {u0 uL : (ℝ × ℝ) × S2 → ℝ} (hW : D.data.W u Du u0 uL)
    (hs : ∀ᵐ q ∂D.data.P, 0 ≤ Du q + M.collision u q)
    (h0 : ∀ᵐ q ∂D.data.F, 0 < D.data.c q → 0 ≤ u0 q)
    (hL : ∀ᵐ q ∂D.data.F, D.data.c q < 0 → 0 ≤ uL q) : ∀ᵐ q ∂D.data.P, 0 ≤ u q :=
  hW.nonneg_of_escape D.valid D.isFiniteMeasure_posMeasure M one_pos one_pos hs h0 hL D.escape

/-- **Existence in the slab.** For every bounded medium and constant incoming intensities in
`[0, 1]` there is an admissible solution, and it takes values in `[0, 1]`. -/
theorem slab_solution_exists (D : Slab) (M : Medium SlabPos) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ I DI I0 IL, D.IsSolution M a b I DI I0 IL ∧ ∀ᵐ q ∂D.phase, I q ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨I, DI, I0, IL, hI, h01⟩ :=
    D.valid.exists_solution D.isFiniteMeasure_posMeasure M le_rfl zero_le_one ha hb
  exact ⟨I, DI, I0, IL, D.data_solution_iff.1 hI, h01⟩

/-- **Uniqueness in the slab.** Two admissible solutions with the same constant incoming
intensities agree almost everywhere. -/
theorem slab_solution_unique (D : Slab) (M : Medium SlabPos) {a b : ℝ}
    {I DI J DJ : SlabPos × S2 → ℝ} {I0 IL J0 JL : (ℝ × ℝ) × S2 → ℝ}
    (hI : D.IsSolution M a b I DI I0 IL) (hJ : D.IsSolution M a b J DJ J0 JL) :
    I =ᵐ[D.phase] J :=
  (D.data_solution_iff.2 hI).ae_unique D.valid D.isFiniteMeasure_posMeasure
    (fun _ _ _ _ hW => D.nonneg_of_supersolution M hW) (D.data_solution_iff.2 hJ)

/-- **Maximum principle in the slab.** Every admissible solution with constant incoming intensities in
`[0, 1]` has values in `[0, 1]`. -/
theorem slab_maximum_principle (D : Slab) (M : Medium SlabPos) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.IsSolution M a b I DI I0 IL) :
    ∀ᵐ q ∂D.phase, I q ∈ Icc (0 : ℝ) 1 :=
  (D.data_solution_iff.2 hI).mem_Icc D.valid D.isFiniteMeasure_posMeasure
    (fun _ _ _ _ hW => D.nonneg_of_supersolution M hW) le_rfl zero_le_one ha hb

/-- **Positivity in the slab for arbitrary non-negative incoming data.** Interior and outgoing
traces are non-negative, vacuum voids and conservative regions included. -/
theorem slab_positivity_of_nonneg_data (D : Slab) (M : Medium SlabPos)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hW : D.W2 I DI I0 IL)
    (heq : ∀ᵐ q ∂D.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q)
    (h0 : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 < mu q.2 → 0 ≤ I0 q)
    (hL : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), mu q.2 < 0 → 0 ≤ IL q) :
    (∀ᵐ q ∂D.phase, 0 ≤ I q) ∧
      (∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 ≤ I0 q) ∧
      ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 ≤ IL q := by
  have hW' := D.data_W_iff.2 hW
  have hs : ∀ᵐ q ∂D.data.P, 0 ≤ DI q + M.collision I q := by
    change ∀ᵐ q ∂D.phase, _
    filter_upwards [heq] with q hq
    refine le_of_eq ?_
    simp only [Medium.collision, Medium.χs] at hq ⊢
    linarith
  obtain ⟨n0, nL⟩ := hW'.outgoing_nonneg D.valid D.isFiniteMeasure_posMeasure M hs h0 hL
  refine ⟨D.nonneg_of_supersolution M hW' hs h0 hL, ?_, ?_⟩
  · filter_upwards [n0 one_pos, D.ae_c_ne_zero] with q q1 q2 using q1 q2
  · filter_upwards [nL one_pos, D.ae_c_ne_zero] with q q1 q2 using q1 q2

/-- The pair of hemispherical problems of Theorem 2 has a solution for every bounded medium. -/
theorem slabPair_nonempty (D : Slab) (M : Medium SlabPos) : Nonempty (SlabPair D M) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨I, DI, I0, IL, hI, -⟩ := slab_solution_exists D M h1 h0
  obtain ⟨J, DJ, J0, JL, hJ, -⟩ := slab_solution_exists D M h0 h1
  exact ⟨⟨I, DI, I0, IL, J, DJ, J0, JL, hI, hJ⟩⟩

/-- The frequency-dependent problem of Theorem 4 has a solution when the medium is the same at all
frequencies, for every measurable weight `w ≥ 0` with integral one over `(0, ∞)`. -/
theorem spectralSlab_exists (D : Slab) (M : Medium SlabPos) {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ ν, 0 ≤ w ν) (hw1 : ∫ ν in Ioi 0, w ν = 1) :
    ∃ S : SpectralSlab D, S.w = w ∧ ∀ ν, S.M ν = M := by
  obtain ⟨I, DI, I0, IL, hI, -⟩ := slab_solution_exists D M
    (a := 1) (b := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  exact ⟨{  M := fun _ => M
            measurable_χ := M.measurable_χ.comp measurable_snd
            measurable_ω₀ := M.measurable_ω₀.comp measurable_snd
            measurable_p := M.measurable_p.comp
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
            w := w
            measurable_w := hw
            w_nonneg := hw0
            w_normalized := hw1
            T := fun _ => fluxUp D.Lx D.Ly IL
            A := fun _ => fluxDown D.Lx D.Ly I0
            aemeasurable_T := aemeasurable_const
            aemeasurable_A := aemeasurable_const
            solution := Eventually.of_forall fun _ => ⟨I, DI, I0, IL, hI, rfl, rfl⟩ }, rfl,
    fun _ => rfl⟩

/-! ### The half-space -/

/-- **Existence in the half-space,** when the absorption coefficient is at least `κ > 0`
everywhere. This covers all homogeneous atmospheres with `χ > 0` and `ω₀ < 1`. -/
theorem halfSpace_solution_exists {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (M : Medium SlabPos)
    {κ : ℝ} (hκ : 0 < κ) (hM : ∀ x, κ ≤ M.χa x) : ∃ I DI I0, IsHalfSolution Lx Ly M I DI I0 := by
  obtain ⟨I, DI, I0, IL, hI⟩ := (halfData_valid hx hy).exists_solution_of_absorbing M hκ hM 1 0
  refine ⟨I, DI, I0, ⟨hI.mem_W.memLp, hI.mem_W.memLp_deriv, hI.mem_W.memLp_trace0, ?_⟩,
    hI.transfer, hI.incoming0⟩
  intro t ht hR
  have h := hI.mem_W.green _ _ _ _ ⟨t, ht, hR, rfl, rfl, rfl, rfl⟩
  simpa [halfData, TransportData.P, TransportData.F] using h

/-! ### Shells -/

/-- **Existence in the curved shell.** For every bounded medium and every static spherically
symmetric metric there is an admissible solution with values in `[0, 1]`, also when null geodesics
are trapped. So the passive solutions of Theorem 5 (4) exist. -/
theorem shell_solution_exists (G : StaticMetric) (M : Medium E3) :
    ∃ I DI Iin Iout, G.IsSolution M I DI Iin Iout ∧
      ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1 := by
  obtain ⟨I, DI, I0, IL, hI, h01⟩ :=
    G.valid.exists_solution (a := 1) (b := 0) G.isFiniteMeasure_posMeasure M le_rfl zero_le_one
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  exact ⟨I, DI, I0, IL, G.data_solution_iff.1 hI, h01⟩

/-- **Existence in the flat shell.** For every flat shell and every bounded medium there is an
admissible solution with values in `[0, 1]`. -/
theorem flatShell_solution_exists (D : Shell) (M : Medium E3) :
    ∃ I DI Iin Iout, D.IsSolution M I DI Iin Iout ∧
      ∀ᵐ q ∂D.phase, 0 ≤ I q ∧ I q ≤ 1 := by
  obtain ⟨I, DI, I0, IL, hI, h01⟩ := shell_solution_exists D.flat M
  rw [D.flat_phase] at h01
  exact ⟨I, DI, I0, IL, D.isSolution_iff_flat.2 hI, h01⟩

/-- **Uniqueness in the flat shell.** Two admissible solutions agree almost everywhere. -/
theorem flatShell_solution_unique (D : Shell) (M : Medium E3) {I DI J DJ : E3 × S2 → ℝ}
    {Iin Iout Jin Jout : S2 × S2 → ℝ} (hI : D.IsSolution M I DI Iin Iout)
    (hJ : D.IsSolution M J DJ Jin Jout) : I =ᵐ[D.phase] J := by
  have ht : ContDiff ℝ 1 (fun p : E3 × E3 => ⟪p.1, p.2⟫) := contDiff_fst.inner ℝ contDiff_snd
  have hesc : ∃ v Dv v0 vL, D.flat.data.Core v Dv v0 vL ∧ ∀ᵐ q ∂D.flat.data.P, 0 < Dv q := by
    refine ⟨_, _, _, _, ⟨_, ht, rfl, rfl, rfl, rfl⟩, ?_⟩
    change ∀ᵐ q ∂D.flat.phase, _
    rw [D.flat_phase]
    filter_upwards [D.ae_mem_region] with q hq
    rw [D.geodesicStream_flat ht q hq, flatStream_inner]
    exact one_pos
  have h := (D.flat.data_solution_iff.2 (D.isSolution_iff_flat.1 hI)).ae_unique D.flat.valid
    D.flat.isFiniteMeasure_posMeasure
    (fun _ _ _ _ hW h1 h2 h3 => hW.nonneg_of_escape D.flat.valid
      D.flat.isFiniteMeasure_posMeasure M D.flat.data_w0_pos D.flat.data_wL_pos h1 h2 h3 hesc)
    (D.flat.data_solution_iff.2 (D.isSolution_iff_flat.1 hJ))
  have h' : I =ᵐ[D.flat.phase] J := h
  rwa [D.flat_phase] at h'

/-- **The returned and the escaped fraction of a curved shell do not depend on the solution.** This
also holds when null geodesics are trapped. -/
theorem shell_fractions_unique (G : StaticMetric) (M : Medium E3) {I DI J DJ : E3 × S2 → ℝ}
    {Iin Iout Jin Jout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout)
    (hJ : G.IsSolution M J DJ Jin Jout) :
    G.returned Iin = G.returned Jin ∧ G.escaped Iout = G.escaped Jout := by
  obtain ⟨h0, hL⟩ := (G.data_solution_iff.2 hI).trace_unique G.valid (G.data_solution_iff.2 hJ)
  have h0' : ∀ᵐ q ∂sphereFaceProb, faceMu q * Iin q = faceMu q * Jin q := h0 G.data_w0_pos
  have hL' : ∀ᵐ q ∂sphereFaceProb, faceMu q * Iout q = faceMu q * Jout q := hL G.data_wL_pos
  constructor
  · unfold StaticMetric.returned
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h0'] with q hq
    rcases le_total 0 (faceMu q) with h | h
    · simp [h]
    · rw [max_eq_left (by linarith)]
      linarith
  · unfold StaticMetric.escaped
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [hL'] with q hq
    rcases le_total 0 (faceMu q) with h | h
    · rw [max_eq_left h]
      exact hq
    · simp [h]

/-- **Theorem 5 (4), the phase-space ceiling.** For every static spherically symmetric metric with
positive `C²` functions `N`, `B` on `[Rin, Rout]`, every bounded measurable medium and every
admissible solution, the escaped fraction is at most the vacuum value `(b_esc/b_in)²`. The paper
assumes `0 ≤ I ≤ 1`. This is not needed: there is always a solution with that property, and it has
the same escaped fraction. -/
theorem theorem5_part4_unconditional (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ}
    {Iin Iout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout) :
    G.escaped Iout ≤ (G.besc / G.bin) ^ 2 := by
  obtain ⟨J, DJ, Jin, Jout, hJ, h01⟩ := shell_solution_exists G M
  rw [(shell_fractions_unique G M hI hJ).2]
  exact theorem5_part4 G M hJ h01

/-- **Theorem 5 (4), vacuum equality.** For every static spherically symmetric metric and `χ ≡ 0`,
the escaped fraction of every admissible solution is `(b_esc/b_in)²`. -/
theorem theorem5_part4_vacuum_unconditional (G : StaticMetric) (M : Medium E3)
    (hvac : ∀ x, M.χ x = 0) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}
    (hI : G.IsSolution M I DI Iin Iout) : G.escaped Iout = (G.besc / G.bin) ^ 2 := by
  obtain ⟨J, DJ, Jin, Jout, hJ, h01⟩ := shell_solution_exists G M
  rw [(shell_fractions_unique G M hI hJ).2]
  exact theorem5_part4_vacuum G M hvac hJ h01

/-- **Theorem 5 (4), combined ceiling.** For every static spherically symmetric metric,
conservative scattering and every admissible solution, the escaped fraction is at most the minimum
of the vacuum value `(b_esc/b_in)²` and the diffusive bound of part (3). -/
theorem theorem5_combined_unconditional (G : StaticMetric) (M : Medium E3) (hc : M.Conservative)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout) :
    G.escaped Iout ≤ min ((G.besc / G.bin) ^ 2) (G.diffusiveBound M) := by
  obtain ⟨J, DJ, Jin, Jout, hJ, h01⟩ := shell_solution_exists G M
  rw [(shell_fractions_unique G M hI hJ).2]
  exact theorem5_combined G M hc hJ h01

end RadiativeBounds
