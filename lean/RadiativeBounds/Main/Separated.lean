-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Remarks

/-!
# Separated vacuum inclusions

Horizontally periodic inclusions with a positive distance from each other, none of which comes
close to both faces of the slab, leave the homogenized diffusion resistance positive. The potential
is a mollified, clamped distance to the union of the half-space `z ≤ 0` with all inclusions that
stay away from `z = L`. It is constant near every inclusion.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- The distance to a set that is invariant under a translation is invariant under it. -/
private lemma infDist_add_of_invariant {A : Set SlabPos} {v : SlabPos}
    (h : ∀ q, q + v ∈ A ↔ q ∈ A) (q : SlabPos) :
    Metric.infDist (q + v) A = Metric.infDist q A := by
  have himg : (fun q : SlabPos => q + v) '' A = A := by
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (h a).2 ha
    · intro hp
      exact ⟨p - v, (h (p - v)).1 (by rwa [sub_add_cancel]), sub_add_cancel p v⟩
  have hiso : Isometry fun q : SlabPos => q + v :=
    Isometry.of_dist_eq fun a b => dist_add_right a b v
  have h1 := Metric.infDist_image hiso (x := q) (t := A)
  rwa [himg] at h1

/-- Two sets with a positive distance are separated by a `C¹` function that is `0` near the first
and `1` near the second, and that keeps all translations which leave the first set invariant. -/
lemma exists_contDiff_separation {A B : Set SlabPos} {r : ℝ} (hr : 0 < r) (hA : A.Nonempty)
    (hAB : ∀ p ∈ A, ∀ q ∈ B, 4 * r ≤ dist p q) :
    ∃ u : SlabPos → ℝ, ContDiff ℝ 1 u ∧
      (∀ v : SlabPos, (∀ q, q + v ∈ A ↔ q ∈ A) → ∀ p, u (p + v) = u p) ∧
      (∀ p ∈ A, u =ᶠ[𝓝 p] fun _ => 0) ∧ (∀ p ∈ B, u =ᶠ[𝓝 p] fun _ => 1) := by
  set w : SlabPos → ℝ := fun q => max 0 (min 1 (Metric.infDist q A / (2 * r) - 1 / 2)) with hw
  have hwc : Continuous w := by
    have := Metric.continuous_infDist_pt A
    fun_prop
  have hw0 : ∀ p ∈ A, ∀ q, dist q p < r → w q = 0 := fun p hp q hq => by
    have h1 : Metric.infDist q A < r := (Metric.infDist_le_dist_of_mem hp).trans_lt hq
    have h2 : Metric.infDist q A / (2 * r) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hw1 : ∀ p ∈ B, ∀ q, dist q p < r → w q = 1 := fun p hp q hq => by
    have h1 : 3 * r ≤ Metric.infDist q A := (Metric.le_infDist hA).2 fun a ha => by
      have h3 := hAB a ha p hp
      have h4 := dist_triangle a q p
      rw [dist_comm a q] at h4
      linarith
    have h2 : 3 / 2 ≤ Metric.infDist q A / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    change max 0 (min 1 (Metric.infDist q A / (2 * r) - 1 / 2)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let φ : ContDiffBump (0 : SlabPos) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set u : SlabPos → ℝ :=
    convolution (φ.normed volume) w (ContinuousLinearMap.lsmul ℝ ℝ) volume with hu
  have hconst : ∀ (p : SlabPos) (c : ℝ), (∀ q, dist q p < r → w q = c) →
      u =ᶠ[𝓝 p] fun _ => c := fun p c h => by
    filter_upwards [Metric.ball_mem_nhds p (half_pos hr)] with q hq
    have hq' : dist q p < r / 2 := hq
    have h1 : w q = c := h q (by linarith)
    rw [← h1]
    refine φ.normed_convolution_eq_right fun y hy => ?_
    have hy' : dist y q < r / 2 := hy
    rw [h1]
    exact h y (by linarith [dist_triangle y q p])
  refine ⟨u, ?_, fun v hv p => ?_, fun p hp => hconst p 0 (hw0 p hp),
    fun p hp => hconst p 1 (hw1 p hp)⟩
  · have hinv2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hinv : (volume : Measure SlabPos).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _
      (by exact_mod_cast φ.contDiff_normed (n := 1)) hwc.locallyIntegrable
  · have hwv : ∀ q, w (q + v) = w q := fun q => by
      simp only [hw, infDist_add_of_invariant hv]
    simp only [hu, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change _ = (ContinuousLinearMap.lsmul ℝ ℝ) (φ.normed volume t) (w (p - t))
    rw [← hwv (p - t), sub_add_eq_add_sub]

/-- **Theorem 1, separated inclusions.** Let the transport extinction be at least `χmin > 0` outside
a family of inclusions `V i`. Every `V i` is horizontally periodic, so it holds all periodic copies of
one inclusion. Different `V i` have at least the distance `δ > 0`, and every `V i` keeps the distance
`δ` from at least one face of the slab. Then `τ_tr^eff > 0`. -/
theorem tauEff_pos_of_separated (D : Slab) (M : Medium SlabPos) {χmin δ : ℝ} (h0 : 0 < χmin)
    (hδ : 0 < δ) {ι : Type*} (V : ι → Set SlabPos)
    (hx : ∀ i x y z, ((x + D.Lx, y), z) ∈ V i ↔ ((x, y), z) ∈ V i)
    (hy : ∀ i x y z, ((x, y + D.Ly), z) ∈ V i ↔ ((x, y), z) ∈ V i)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ V i, ∀ q ∈ V j, δ ≤ dist p q)
    (hface : ∀ i, (∀ p ∈ V i, δ ≤ p.2) ∨ ∀ p ∈ V i, p.2 ≤ D.L - δ)
    (hM : ∀ᵐ x ∂D.posMeasure, (∀ i, x ∉ V i) → χmin ≤ M.χtr x) : 0 < D.tauEff M := by
  set P : ι → Prop := fun i => ∀ p ∈ V i, p.2 ≤ D.L - δ with hP
  -- the set of potential `0` and the set of potential `1`
  set A : Set SlabPos := {p | p.2 ≤ 0 ∨ ∃ i, P i ∧ p ∈ V i} with hA
  set B : Set SlabPos := {p | D.L ≤ p.2 ∨ ∃ i, ¬ P i ∧ p ∈ V i} with hB
  set r : ℝ := min δ D.L / 4 with hr
  have hL := D.L_pos
  have hr0 : 0 < r := by positivity
  have hrδ : 4 * r ≤ δ := by
    have := min_le_left δ D.L
    linarith
  have hrL : 4 * r ≤ D.L := by
    have := min_le_right δ D.L
    linarith
  have hheight : ∀ p q : SlabPos, q.2 - p.2 ≤ dist p q := fun p q => by
    have h1 : dist p.2 q.2 ≤ dist p q := by
      rw [Prod.dist_eq (x := p)]
      exact le_max_right _ _
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans h1
  have hAB : ∀ p ∈ A, ∀ q ∈ B, 4 * r ≤ dist p q := by
    rintro p (hp | ⟨i, hi, hp⟩) q (hq | ⟨j, hj, hq⟩)
    · linarith [hheight p q]
    · linarith [hheight p q, (hface j).resolve_right hj q hq]
    · linarith [hheight p q, hi p hp]
    · exact hrδ.trans (hsep i j (fun h => hj (h ▸ hi)) p hp q hq)
  obtain ⟨u, hu, hper, hu0, hu1⟩ :=
    exists_contDiff_separation hr0 ⟨((0, 0), 0), Or.inl le_rfl⟩ hAB
  have hux : ∀ x y z, u ((x + D.Lx, y), z) = u ((x, y), z) := fun x y z => by
    have h := hper ((D.Lx, 0), 0) (fun q => ?_) ((x, y), z)
    · simpa using h
    · obtain ⟨⟨a, b⟩, c⟩ := q
      simp [hA, hx]
  have huy : ∀ x y z, u ((x, y + D.Ly), z) = u ((x, y), z) := fun x y z => by
    have h := hper ((0, D.Ly), 0) (fun q => ?_) ((x, y), z)
    · simpa using h
    · obtain ⟨⟨a, b⟩, c⟩ := q
      simp [hA, hy]
  have hH1 : D.H1 u (slabGrad u) (fun _ => 0) (fun _ => 1) := by
    have h := Slab.H1.of_contDiff D hu hux huy
    have e0 : (fun y => u (y, 0)) = fun _ => 0 :=
      funext fun y => (hu0 (y, 0) (Or.inl le_rfl)).eq_of_nhds
    have e1 : (fun y => u (y, D.L)) = fun _ => 1 :=
      funext fun y => (hu1 (y, D.L) (Or.inl le_rfl)).eq_of_nhds
    rwa [e0, e1] at h
  refine tauEff_pos_of_inclusions D M (V := ⋃ i, V i) h0 ?_ hH1 (Eventually.of_forall fun p hp => ?_)
  · filter_upwards [hM] with p hp hpV
    exact hp fun i hi => hpV (mem_iUnion.2 ⟨i, hi⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    by_cases h : P i
    · exact slabGrad_eq_zero_of_eventuallyEq (hu0 p (Or.inr ⟨i, h, hi⟩))
    · exact slabGrad_eq_zero_of_eventuallyEq (hu1 p (Or.inr ⟨i, h, hi⟩))

end RadiativeBounds
