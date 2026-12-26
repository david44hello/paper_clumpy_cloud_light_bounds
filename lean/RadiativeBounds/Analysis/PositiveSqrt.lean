-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The positive square root of a positive bounded operator on a real Hilbert space

For `0 ≤ A ≤ 1` put `B = 1 - A`, `Y₀ = 0` and `Yₙ₊₁ = (B + Yₙ²)/2`. The scalar sequence with
`B = 1` is increasing and bounded by `1`, and it dominates the increments of `Yₙ` in norm. So `Yₙ`
converges in norm to a `Y` with `(1 - Y)² = A`, and `1 - Y ≥ 0`. The limit commutes with every
operator that commutes with `A`, which gives uniqueness.
-/

@[expose] public section

noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace RadiativeBounds.PositiveSqrt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_sq_le_inner {A : H →L[ℝ] H} (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) (x : H) :
    ‖A x‖ ^ 2 ≤ ⟪A x, x⟫ := by
  have h := hA.inner_nonneg_left (x - A x)
  have hs : ⟪A (A x), x⟫ = ⟪A x, A x⟫ := hA.inner_left_eq_inner_right (A x) x
  have hb : ⟪A (A x), A x⟫ ≤ ‖A x‖ ^ 2 := by
    calc ⟪A (A x), A x⟫ ≤ ‖A (A x)‖ * ‖A x‖ := real_inner_le_norm _ _
      _ ≤ (1 * ‖A x‖) * ‖A x‖ := by
          gcongr
          exact A.le_of_opNorm_le h1 _
      _ = _ := by ring
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs,
    real_inner_self_eq_norm_sq] at h
  linarith

theorem norm_one_sub_le {A : H →L[ℝ] H} (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) : ‖1 - A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h := norm_sq_le_inner hA h1 x
  have h2 : ‖x - A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
    nlinarith [sq_nonneg ‖A x‖]
  simpa using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- A positive operator kills every vector on which its form vanishes. -/
theorem apply_eq_zero {R : H →L[ℝ] H} (hR : R.IsPositive) {y : H} (hy : ⟪R y, y⟫ = 0) :
    R y = 0 := by
  rcases eq_or_ne R 0 with rfl | h0
  · simp
  have hn : 0 < ‖R‖ := norm_pos_iff.2 h0
  have hp : ((‖R‖⁻¹ : ℝ) • R).IsPositive := hR.smul_of_nonneg (inv_nonneg.2 hn.le)
  have h1 : ‖(‖R‖⁻¹ : ℝ) • R‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := norm_sq_le_inner hp h1 y
  have hs : ((‖R‖⁻¹ : ℝ) • R) y = (‖R‖⁻¹ : ℝ) • R y := rfl
  rw [hs, real_inner_smul_left, hy, mul_zero] at h
  have h3 : ‖R‖⁻¹ • R y = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h (sq_nonneg _))
  exact (smul_eq_zero.1 h3).resolve_left (inv_ne_zero hn.ne')

/-- The iteration for the square root. -/
def iter (B : H →L[ℝ] H) : ℕ → H →L[ℝ] H
  | 0 => 0
  | n + 1 => (1 / 2 : ℝ) • (B + iter B n * iter B n)

/-- The scalar iteration with `B = 1`. -/
def bound : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / 2 * (1 + bound n ^ 2)

theorem bound_nonneg : ∀ n, 0 ≤ bound n
  | 0 => le_rfl
  | n + 1 => by
      have := sq_nonneg (bound n)
      simp only [bound]
      linarith

theorem bound_le_one : ∀ n, bound n ≤ 1
  | 0 => zero_le_one
  | n + 1 => by
      have h0 := bound_nonneg n
      have h1 := bound_le_one n
      simp only [bound]
      nlinarith

theorem bound_mono (n : ℕ) : 0 ≤ bound (n + 1) - bound n := by
  simp only [bound]
  nlinarith [sq_nonneg (1 - bound n)]

theorem norm_iter_le {B : H →L[ℝ] H} (hB : ‖B‖ ≤ 1) : ∀ n, ‖iter B n‖ ≤ bound n
  | 0 => by simp [iter, bound]
  | n + 1 => by
      have h := norm_iter_le hB n
      have h0 := bound_nonneg n
      calc ‖iter B (n + 1)‖ = 1 / 2 * ‖B + iter B n * iter B n‖ := by
            simp only [iter]
            rw [norm_smul]
            norm_num
        _ ≤ 1 / 2 * (1 + bound n * bound n) := by
            gcongr
            refine (norm_add_le _ _).trans (add_le_add hB ((norm_mul_le _ _).trans ?_))
            gcongr
        _ = bound (n + 1) := by simp only [bound]; ring

theorem norm_iter_sub_le {B : H →L[ℝ] H} (hB : ‖B‖ ≤ 1) :
    ∀ n, ‖iter B (n + 1) - iter B n‖ ≤ bound (n + 1) - bound n
  | 0 => by
      have : iter B (0 + 1) - iter B 0 = (1 / 2 : ℝ) • B := by simp [iter]
      rw [this, norm_smul]
      norm_num [bound]
      linarith
  | n + 1 => by
      have h := norm_iter_sub_le hB n
      have ha := norm_iter_le hB (n + 1)
      have hb := norm_iter_le hB n
      have h1 := bound_nonneg (n + 1)
      have h0 := bound_nonneg n
      have key : iter B (n + 1 + 1) - iter B (n + 1) =
          (1 / 2 : ℝ) • (iter B (n + 1) * (iter B (n + 1) - iter B n)
            + (iter B (n + 1) - iter B n) * iter B n) := by
        have e1 : iter B (n + 1 + 1) = (1 / 2 : ℝ) • (B + iter B (n + 1) * iter B (n + 1)) := rfl
        have e2 : (1 / 2 : ℝ) • (B + iter B n * iter B n) = iter B (n + 1) := rfl
        rw [e1]
        nth_rewrite 3 [← e2]
        rw [← smul_sub]
        congr 1
        noncomm_ring
      calc ‖iter B (n + 1 + 1) - iter B (n + 1)‖
          = 1 / 2 * ‖iter B (n + 1) * (iter B (n + 1) - iter B n)
              + (iter B (n + 1) - iter B n) * iter B n‖ := by
            rw [key, norm_smul]
            norm_num
        _ ≤ 1 / 2 * (bound (n + 1) * (bound (n + 1) - bound n)
              + (bound (n + 1) - bound n) * bound n) := by
            gcongr
            refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
              ((norm_mul_le _ _).trans ?_))
            · gcongr
            · gcongr
              exact bound_mono n
        _ = bound (n + 1 + 1) - bound (n + 1) := by
            have e1 : bound (n + 1 + 1) = 1 / 2 * (1 + bound (n + 1) ^ 2) := rfl
            have e2 : bound (n + 1) = 1 / 2 * (1 + bound n ^ 2) := rfl
            rw [e1]
            linear_combination e2

variable [CompleteSpace H]

theorem exists_limit {B : H →L[ℝ] H} (hB : ‖B‖ ≤ 1) :
    ∃ Y, Tendsto (iter B) atTop (𝓝 Y) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
    (fun n => bound (n + 1) - bound n) (fun n => ?_) ?_)
  · rw [dist_comm, dist_eq_norm]
    exact norm_iter_sub_le hB n
  · refine summable_of_sum_range_le (c := 1) bound_mono fun n => ?_
    rw [Finset.sum_range_sub]
    simpa [bound] using bound_le_one n

theorem isSelfAdjoint_iter {B : H →L[ℝ] H} (hB : IsSelfAdjoint B) :
    ∀ n, IsSelfAdjoint (iter B n)
  | 0 => IsSelfAdjoint.zero _
  | n + 1 => by
      have h := isSelfAdjoint_iter hB n
      have h2 : IsSelfAdjoint (iter B n * iter B n) := by
        rw [isSelfAdjoint_iff, star_mul, h.star_eq]
      exact (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (hB.add h2)

omit [CompleteSpace H] in
theorem commute_iter {B C : H →L[ℝ] H} (hB : Commute C B) : ∀ n, Commute C (iter B n)
  | 0 => Commute.zero_right _
  | n + 1 => by
      have h := commute_iter hB n
      exact (hB.add_right (h.mul_right h)).smul_right _

/-- The square root of a positive contraction, with its commutation property. -/
theorem exists_of_norm_le_one {A : H →L[ℝ] H} (hA : A.IsPositive) (h1 : ‖A‖ ≤ 1) :
    ∃ S : H →L[ℝ] H, S.IsPositive ∧ S * S = A ∧ ∀ C, Commute C A → Commute C S := by
  have hB := norm_one_sub_le hA h1
  have hBs : IsSelfAdjoint (1 - A) := (IsSelfAdjoint.one _).sub hA.isSelfAdjoint
  obtain ⟨Y, hY⟩ := exists_limit hB
  have hYfix : Y = (1 / 2 : ℝ) • ((1 - A) + Y * Y) := by
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hY) ?_
    exact ((hY.mul hY).const_add (1 - A)).const_smul (1 / 2 : ℝ)
  have hYs : IsSelfAdjoint Y := by
    refine tendsto_nhds_unique ((continuous_star.tendsto Y).comp hY) (hY.congr fun n => ?_)
    exact ((isSelfAdjoint_iter hBs n).star_eq).symm
  have hYn : ‖Y‖ ≤ 1 :=
    le_of_tendsto hY.norm (Eventually.of_forall fun n =>
      (norm_iter_le hB n).trans (bound_le_one n))
  refine ⟨1 - Y, ?_, ?_, fun C hC => ?_⟩
  · refine (ContinuousLinearMap.isPositive_iff' _).2
      ⟨(IsSelfAdjoint.one _).sub hYs, fun x => ?_⟩
    have h2 : ⟪Y x, x⟫ ≤ ‖x‖ * ‖x‖ :=
      (real_inner_le_norm _ _).trans (by
        gcongr
        simpa using Y.le_of_opNorm_le hYn x)
    have h3 : (1 - Y) x = x - Y x := rfl
    rw [h3, inner_sub_left, real_inner_self_eq_norm_mul_norm]
    linarith
  · have h2 : (2 : ℝ) • Y = (1 - A) + Y * Y := by
      nth_rewrite 1 [hYfix]
      rw [smul_smul]
      norm_num
    have h3 : (1 - Y) * (1 - Y) = 1 - (2 : ℝ) • Y + Y * Y := by
      rw [two_smul]
      noncomm_ring
    rw [h3, h2]
    abel
  · have hCB : Commute C (1 - A) := (Commute.one_right C).sub_right hC
    have hCY : Commute C Y := by
      refine tendsto_nhds_unique (hY.const_mul C) ((hY.mul_const C).congr fun n => ?_)
      exact ((commute_iter hCB n).eq).symm
    exact (Commute.one_right C).sub_right hCY

/-- A positive bounded operator has a positive square root that commutes with everything that
commutes with the operator. -/
theorem exists_commuting {A : H →L[ℝ] H} (hA : A.IsPositive) :
    ∃ S : H →L[ℝ] H, S.IsPositive ∧ S * S = A ∧ ∀ C, Commute C A → Commute C S := by
  rcases eq_or_ne A 0 with rfl | h0
  · exact ⟨0, ContinuousLinearMap.isPositive_zero, by simp, fun C _ => Commute.zero_right C⟩
  have hn : 0 < ‖A‖ := norm_pos_iff.2 h0
  have hp : ((‖A‖⁻¹ : ℝ) • A).IsPositive := hA.smul_of_nonneg (inv_nonneg.2 hn.le)
  have h1 : ‖(‖A‖⁻¹ : ℝ) • A‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨S, hS, hSS, hSC⟩ := exists_of_norm_le_one hp h1
  refine ⟨√‖A‖ • S, hS.smul_of_nonneg (Real.sqrt_nonneg _), ?_, fun C hC => ?_⟩
  · rw [smul_mul_smul_comm, Real.mul_self_sqrt hn.le, hSS, smul_smul, mul_inv_cancel₀ hn.ne',
      one_smul]
  · exact (hSC C (hC.smul_right _)).smul_right _

/-- A positive bounded operator on a real Hilbert space has exactly one positive square root. -/
theorem existsUnique {A : H →L[ℝ] H} (hA : A.IsPositive) :
    ∃! S : H →L[ℝ] H, S.IsPositive ∧ S * S = A := by
  obtain ⟨S, hS, hSS, hSC⟩ := exists_commuting hA
  refine ⟨S, ⟨hS, hSS⟩, ?_⟩
  rintro R ⟨hR, hRR⟩
  have hRS : Commute R S := hSC R (by rw [← hRR]; exact (Commute.refl R).mul_right (Commute.refl R))
  have hD : IsSelfAdjoint (R - S) := hR.isSelfAdjoint.sub hS.isSelfAdjoint
  have hprod : (R + S) * (R - S) = 0 := by
    have : (R + S) * (R - S) = R * R - S * S + (S * R - R * S) := by noncomm_ring
    rw [this, hRR, hSS, hRS.eq]
    simp
  ext x
  have h1 : R ((R - S) x) + S ((R - S) x) = 0 := by
    have := congrArg (fun T : H →L[ℝ] H => T x) hprod
    simpa using this
  have h2 : ⟪R ((R - S) x), (R - S) x⟫ + ⟪S ((R - S) x), (R - S) x⟫ = 0 := by
    rw [← inner_add_left, h1, inner_zero_left]
  have hR0 := hR.inner_nonneg_left ((R - S) x)
  have hS0 := hS.inner_nonneg_left ((R - S) x)
  have hRz := apply_eq_zero hR (y := (R - S) x) (by linarith)
  have hSz := apply_eq_zero hS (y := (R - S) x) (by linarith)
  have h3 : (R - S) ((R - S) x) = 0 := by
    have h5 : (R - S) ((R - S) x) = R ((R - S) x) - S ((R - S) x) := rfl
    rw [h5, hRz, hSz, sub_zero]
  have h4 : ⟪(R - S) x, (R - S) x⟫ = 0 := by
    have := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hD) ((R - S) x) x
    have h5 : ⟪(R - S) ((R - S) x), x⟫ = ⟪(R - S) x, (R - S) x⟫ := this
    rw [← h5, h3, inner_zero_left]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)

end RadiativeBounds.PositiveSqrt
