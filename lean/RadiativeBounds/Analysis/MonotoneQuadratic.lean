-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Minimization of an increasing sequence of quadratic forms

Let `G` be a closed midpoint-convex set in a Hilbert space, and let `‖T₀ x‖ ≤ ‖T₁ x‖ ≤ …` be
uniformly coercive. If the infima over `G` of `‖Tₙ x‖²` are bounded by `B`, then one point of `G`
satisfies `‖Tₙ x‖² ≤ sup_n inf_G ‖Tₙ ·‖²` for all `n`. The infimum over `G` is a countable infimum
when the space is separable, so it is measurable in a parameter.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace RadiativeBounds

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The parallelogram law in the form that bounds the distance of two almost minimizers. -/
theorem sq_norm_sub_le_of_midpoint (T : H →L[ℝ] K) {x y : H} {a b : ℝ} (hx : ‖T x‖ ^ 2 ≤ b)
    (hy : ‖T y‖ ^ 2 ≤ b) (hm : a ≤ ‖T ((1 / 2 : ℝ) • (x + y))‖ ^ 2) :
    ‖T (x - y)‖ ^ 2 ≤ 4 * (b - a) := by
  have h1 := parallelogram_law_with_norm ℝ (T x) (T y)
  have h2 : ‖T ((1 / 2 : ℝ) • (x + y))‖ = 1 / 2 * ‖T x + T y‖ := by
    rw [map_smul, map_add, norm_smul]
    norm_num
  rw [h2] at hm
  rw [map_sub]
  nlinarith

theorem bddBelow_sq_norm (G : Set H) (T : H →L[ℝ] K) :
    BddBelow (range fun x : G => ‖T x‖ ^ 2) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩

/-- An increasing sequence of uniformly coercive quadratic forms has a common almost minimizer:
one point at which every form is at most the supremum of the infima. -/
theorem exists_forall_sq_norm_le_iSup_iInf [CompleteSpace H] {G : Set H} (hG : IsClosed G)
    (hne : G.Nonempty) (hmid : ∀ x ∈ G, ∀ y ∈ G, (1 / 2 : ℝ) • (x + y) ∈ G)
    {T : ℕ → H →L[ℝ] K} (hmono : ∀ n m, n ≤ m → ∀ x, ‖T n x‖ ≤ ‖T m x‖)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ n x, c * ‖x‖ ≤ ‖T n x‖)
    (hbdd : BddAbove (range fun n => ⨅ x : G, ‖T n x‖ ^ 2)) :
    ∃ x ∈ G, ∀ n, ‖T n x‖ ^ 2 ≤ ⨆ n, ⨅ x : G, ‖T n x‖ ^ 2 := by
  have : Nonempty G := hne.to_subtype
  set l : ℕ → ℝ := fun n => ⨅ x : G, ‖T n x‖ ^ 2 with hl
  set b : ℝ := ⨆ n, l n with hb
  have hle : ∀ n, l n ≤ b := fun n => le_ciSup hbdd n
  have hlG : ∀ n, ∀ x ∈ G, l n ≤ ‖T n x‖ ^ 2 := fun n x hx =>
    ciInf_le (bddBelow_sq_norm G (T n)) (⟨x, hx⟩ : G)
  have hmonol : Monotone l := fun n m hnm =>
    ciInf_mono (bddBelow_sq_norm G (T n)) fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (hmono n m hnm x) 2
  have hlim : Tendsto l atTop (𝓝 b) := tendsto_atTop_ciSup hmonol hbdd
  -- the sets of almost minimizers
  set s : ℕ → Set H := fun n => G ∩ {x | ‖T n x‖ ^ 2 ≤ b + 1 / ((n : ℝ) + 1)} with hs
  have hclosed : ∀ n, IsClosed (s n) := fun n =>
    hG.inter (isClosed_le ((T n).continuous.norm.pow 2) continuous_const)
  have hanti : ∀ n m, n ≤ m → s m ⊆ s n := by
    rintro n m hnm x ⟨hx, hx'⟩
    refine ⟨hx, ?_⟩
    have h1 : ‖T n x‖ ^ 2 ≤ ‖T m x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hmono n m hnm x) 2
    exact h1.trans (hx'.trans (add_le_add le_rfl (Nat.one_div_le_one_div hnm)))
  have hsne : ∀ n, (s n).Nonempty := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (show l n < b + 1 / ((n : ℝ) + 1) by linarith [hle n])
    exact ⟨x, x.2, hx.le⟩
  set r : ℕ → ℝ := fun n => 2 / c * √(b + 1 / ((n : ℝ) + 1) - l n) with hr
  have hdist : ∀ n, ∀ x ∈ s n, ∀ y ∈ s n, dist x y ≤ r n := by
    rintro n x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    have h1 := sq_norm_sub_le_of_midpoint (T n) hx' hy' (hlG n _ (hmid x hx y hy))
    have h2 : 0 ≤ b + 1 / ((n : ℝ) + 1) - l n := by nlinarith [sq_nonneg ‖T n (x - y)‖]
    have h3 : ‖T n (x - y)‖ ≤ 2 * √(b + 1 / ((n : ℝ) + 1) - l n) := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, Real.sq_sqrt h2]
      linarith
    have h4 := (hcoer n (x - y)).trans h3
    rw [dist_eq_norm, hr]
    simp only
    rw [div_mul_eq_mul_div, le_div_iff₀' hc]
    exact h4
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => b + 1 / ((n : ℝ) + 1) - l n) atTop (𝓝 (b + 0 - b)) :=
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).sub hlim
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    have h3 := h2.const_mul (2 / c)
    simpa [hr] using h3
  have hbd : ∀ n, Bornology.IsBounded (s n) := fun n =>
    Metric.isBounded_iff.2 ⟨r n, fun x hx y hy => hdist n x hx y hy⟩
  have hr' : ∀ n, 0 ≤ r n := fun n => by positivity
  obtain ⟨x, hx⟩ := Metric.nonempty_iInter_of_nonempty_biInter hclosed hbd
    (fun N => (hsne N).mono (subset_iInter₂ fun n hn => hanti n N hn))
    (squeeze_zero (fun _ => Metric.diam_nonneg)
      (fun n => Metric.diam_le_of_forall_dist_le (hr' n) (hdist n)) hr0)
  rw [mem_iInter] at hx
  refine ⟨x, (hx 0).1, fun n => ?_⟩
  have h1 : Tendsto (fun m : ℕ => b + 1 / ((m : ℝ) + 1)) atTop (𝓝 (b + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (pow_le_pow_left₀ (norm_nonneg _) (hmono n m hm x) 2).trans (hx m).2

/-- In a separable space the infimum over `G` of a family of quadratic forms is measurable in the
parameter if the forms are measurable at every point of `G`. -/
theorem measurable_iInf_sq_norm [SecondCountableTopology H] {P : Type*} [MeasurableSpace P]
    (G : Set H) (T : P → H →L[ℝ] K) (hT : ∀ x ∈ G, Measurable fun p => ‖T p x‖ ^ 2) :
    Measurable fun p => ⨅ x : G, ‖T p x‖ ^ 2 := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp only [Real.iInf_of_isEmpty]
    exact measurable_const
  have : Nonempty G := hne.to_subtype
  have h1 : ∀ p, ⨅ x : G, ‖T p x‖ ^ 2 = ⨅ n, ‖T p (TopologicalSpace.denseSeq G n)‖ ^ 2 := by
    intro p
    have hcont : Continuous fun x : G => ‖T p x‖ ^ 2 :=
      ((T p).continuous.comp continuous_subtypeVal).norm.pow 2
    refine le_antisymm ?_ ?_
    · exact le_ciInf fun n => ciInf_le (bddBelow_sq_norm G (T p)) _
    · refine le_ciInf fun x => ?_
      have h2 : BddBelow (range fun n => ‖T p (TopologicalSpace.denseSeq G n)‖ ^ 2) :=
        ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
      have h3 : IsClosed {x : G | ⨅ n, ‖T p (TopologicalSpace.denseSeq G n)‖ ^ 2 ≤ ‖T p x‖ ^ 2} :=
        isClosed_le continuous_const hcont
      exact (TopologicalSpace.denseRange_denseSeq G).induction_on
        (p := fun x : G => ⨅ n, ‖T p (TopologicalSpace.denseSeq G n)‖ ^ 2 ≤ ‖T p x‖ ^ 2) x h3
        fun n => ciInf_le h2 n
  simp only [h1]
  exact Measurable.iInf fun n => hT _ (TopologicalSpace.denseSeq G n).2

end RadiativeBounds
