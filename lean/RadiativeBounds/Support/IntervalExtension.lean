-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Extension of differentiable functions from a compact interval

A function that is `C^n` on a compact interval, one-sided at the end points, is the restriction of
a function that is `C^n` on the whole line.
-/

@[expose] public section

open Set MeasureTheory

namespace RadiativeBounds

/-- A `C^n` function on `[a, b]` extends to a `C^n` function on the line. -/
theorem exists_contDiff_eqOn_Icc (n : ℕ) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Icc a b)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ EqOn F f (Icc a b) := by
  induction n generalizing f with
  | zero =>
    have hc : ContinuousOn f (Icc a b) := hf.continuousOn
    refine ⟨IccExtend hab.le ((Icc a b).domRestrict f), ?_, fun x hx => ?_⟩
    · exact_mod_cast contDiff_zero.2 (hc.domRestrict.Icc_extend' (h := hab.le))
    · rw [IccExtend_of_mem _ _ hx, domRestrict_apply]
  | succ n ih =>
    have hf' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (Icc a b) := by exact_mod_cast hf
    obtain ⟨hdiff, -, hd⟩ := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hf'
    obtain ⟨g, hg, hgf⟩ := ih hd
    have hgc : Continuous g := hg.continuous
    have hder : ∀ x, HasDerivAt (fun x => f a + ∫ t in a..x, g t) (g x) x := fun x =>
      (hgc.integral_hasStrictDerivAt a x).hasDerivAt.const_add (f a)
    refine ⟨fun x => f a + ∫ t in a..x, g t, ?_, fun x hx => ?_⟩
    · have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun x => f a + ∫ t in a..x, g t) := by
        refine contDiff_succ_iff_deriv.2 ⟨fun x => (hder x).differentiableAt, by simp, ?_⟩
        have h2 : deriv (fun x => f a + ∫ t in a..x, g t) = g := funext fun x => (hder x).deriv
        rw [h2]
        exact hg
      exact_mod_cast h1
    · have h1 : ∫ t in a..x, g t = f x - f a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          (hdiff.continuousOn.mono (Icc_subset_Icc_right hx.2)) (fun y hy => ?_)
          (hgc.intervalIntegrable _ _)
        have hy' : y ∈ Icc a b := ⟨hy.1.le, hy.2.le.trans hx.2⟩
        have hn : Icc a b ∈ nhds y := Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)
        have h2 := (hdiff y hy').hasDerivWithinAt.hasDerivAt hn
        rwa [← hgf hy'] at h2
      simp only [h1]
      ring

end RadiativeBounds
