-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Support.TauCeti.Analysis.ODE.InitialCondition

/-!
# The flow of a compactly supported field, and integrals along it

A `C¹` vector field `W` with compact support on a Banach space has a global flow, which is `C¹`
in the time and in the starting point together. For a `C¹` function `g` the integral
`φ(x) = ∫₀ᵀ e^{-λ s} g(Φ_s x) ds` along the flow is `C¹` and solves
`W·∇φ = λ φ + e^{-λ T} g ∘ Φ_T - g`.
-/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace RadiativeBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Φ` is a `C¹` flow of the field `W`. -/
structure IsC1Flow (W : E → E) (Φ : E → ℝ → E) : Prop where
  contDiff : ContDiff ℝ 1 (fun p : E × ℝ => Φ p.1 p.2)
  zero : ∀ x, Φ x 0 = x
  hasDerivAt : ∀ x t, HasDerivAt (Φ x) (W (Φ x t)) t
  add : ∀ x s t, Φ x (s + t) = Φ (Φ x s) t
  stationary : ∀ x t, W (Φ x t) = 0 → ∀ s, Φ x s = Φ x t

/-- A `C¹` field with compact support has a `C¹` flow for all times. -/
theorem exists_isC1Flow [CompleteSpace E] {W : E → E} (hW : ContDiff ℝ 1 W)
    (hc : HasCompactSupport W) : ∃ Φ : E → ℝ → E, IsC1Flow W Φ := by
  obtain ⟨K, hK⟩ := hW.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hadd := ODE.globalSolution_add W hK
  refine ⟨ODE.globalSolution W hK, ?_, ODE.globalSolution_zero W hK,
    ODE.hasDerivAt_globalSolution W hK, hadd, ?_⟩
  · have h := ODE.contDiff_globalSolution (n := 0) W hK (by simpa using hW)
    simpa using h
  · intro x t h0 s
    have h1 : (fun _ : ℝ => ODE.globalSolution W hK x t) =
        ODE.globalSolution W hK (ODE.globalSolution W hK x t) :=
      ODE.eq_globalSolution W hK (γ := fun _ => ODE.globalSolution W hK x t) fun r => by
        rw [h0]
        exact hasDerivAt_const r _
    have h2 := hadd x t (s - t)
    rw [add_sub_cancel] at h2
    rw [h2, ← h1]

/-- The integral of `e^{-λ s} g` along the flow up to time `T`. -/
noncomputable def flowIntegral (Φ : E → ℝ → E) (g : E → ℝ) (lam T : ℝ) (x : E) : ℝ :=
  ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * g (Φ x s)

namespace IsC1Flow

variable {W : E → E} {Φ : E → ℝ → E}

theorem continuous_curve (h : IsC1Flow W Φ) (x : E) : Continuous (Φ x) :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt x t).continuousAt

theorem continuous_apply (h : IsC1Flow W Φ) (t : ℝ) : Continuous fun x => Φ x t :=
  h.contDiff.continuous.comp (continuous_id.prodMk continuous_const)

theorem contDiff_flowIntegral (h : IsC1Flow W Φ) {g : E → ℝ} (hg : ContDiff ℝ 1 g) (lam T : ℝ) :
    ContDiff ℝ 1 (flowIntegral Φ g lam T) := by
  have h1 : ContDiff ℝ 1 (fun p : E × ℝ => Real.exp (-lam * p.2) * g (Φ p.1 p.2)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul (hg.comp h.contDiff)
  have h2 := ContDiff.parametric_intervalIntegral (n := 1) (μ := volume) (a := 0) (b := T)
    (f := fun p : E × ℝ => Real.exp (-lam * p.2) * g (Φ p.1 p.2)) (by exact_mod_cast h1)
  exact_mod_cast h2

/-- The derivative of the integral along the flow in the direction of the field. -/
theorem fderiv_flowIntegral (h : IsC1Flow W Φ) {g : E → ℝ} (hg : ContDiff ℝ 1 g) (lam T : ℝ)
    (x : E) :
    fderiv ℝ (flowIntegral Φ g lam T) x (W x) =
      lam * flowIntegral Φ g lam T x + Real.exp (-lam * T) * g (Φ x T) - g x := by
  set G : ℝ → ℝ := fun s => Real.exp (-lam * s) * g (Φ x s) with hG
  have hGc : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.continuous.comp (h.continuous_curve x))
  set H : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, G s with hH
  have hHd : ∀ r, HasDerivAt H (G r) r := fun r =>
    (hGc.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hshift : ∀ ε, flowIntegral Φ g lam T (Φ x ε) =
      Real.exp (lam * ε) * (H (T + ε) - H (0 + ε)) := by
    intro ε
    have h1 : H (T + ε) - H (0 + ε) = ∫ s in (0 + ε)..(T + ε), G s :=
      intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable _ _)
        (hGc.intervalIntegrable _ _)
    rw [h1, ← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hG]
    rw [← mul_assoc, ← Real.exp_add, ← h.add x ε s, add_comm ε s]
    congr 2
    ring
  have hd1 : HasDerivAt (fun ε => flowIntegral Φ g lam T (Φ x ε))
      (fderiv ℝ (flowIntegral Φ g lam T) x (W x)) 0 := by
    have h2 : HasFDerivAt (flowIntegral Φ g lam T) (fderiv ℝ (flowIntegral Φ g lam T) x)
        (Φ x 0) := by
      rw [h.zero]
      exact ((h.contDiff_flowIntegral hg lam T).differentiable one_ne_zero x).hasFDerivAt
    have h3 := h.hasDerivAt x 0
    rw [h.zero] at h3
    exact h2.comp_hasDerivAt 0 h3
  have hd2 : HasDerivAt (fun ε => Real.exp (lam * ε) * (H (T + ε) - H (0 + ε)))
      (lam * (H T - H 0) + (G T - G 0)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => Real.exp (lam * ε)) lam 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
      simpa using this
    have h2 : HasDerivAt (fun ε => H (T + ε)) (G T) 0 := by
      have h3 : HasDerivAt H (G T) (T + 0) := by simpa using hHd T
      exact h3.comp_const_add T 0
    have h4 : HasDerivAt (fun ε => H (0 + ε)) (G 0) 0 := by
      have h3 : HasDerivAt H (G 0) (0 + 0) := by simpa using hHd 0
      exact h3.comp_const_add 0 0
    exact (h1.mul (h2.sub h4)).congr_deriv (by simp)
  have heq := hd1.unique ((funext hshift : _ = _) ▸ hd2)
  have hG0 : G 0 = g x := by simp [hG, h.zero]
  have hH0 : H 0 = 0 := by simp [hH]
  rw [heq, hG0, hH0, sub_zero, add_sub_assoc]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem _root_.RadiativeBounds.flowIntegral_eq_zero {g : E → ℝ} {x : E} {T : ℝ} (hT : 0 ≤ T) (lam : ℝ)
    (h0 : ∀ s, 0 ≤ s → g (Φ x s) = 0) : flowIntegral Φ g lam T x = 0 := by
  unfold flowIntegral
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    rw [uIcc_of_le hT] at hs
    simp [h0 s hs.1]

end IsC1Flow

end RadiativeBounds
