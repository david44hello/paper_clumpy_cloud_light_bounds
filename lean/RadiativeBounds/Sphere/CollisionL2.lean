-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Analysis.PositiveSqrt
public import RadiativeBounds.Transport.HalfRange

/-!
# The collision operator and parity as operators on `L²`

The collision operator is a positive bounded operator on `L²`, and parity is a unitary involution
that commutes with it.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

variable {X : Type*} [MeasurableSpace X]

theorem parity_congr_ae {m : Measure X} [SFinite m] {f h : X × S2 → ℝ}
    (hfh : f =ᵐ[m.prod sphereProb] h) : parity f =ᵐ[m.prod sphereProb] parity h :=
  (measurePreserving_reflect m).quasiMeasurePreserving.ae_eq_comp hfh

theorem parity_parity {X : Type*} (f : X × S2 → ℝ) : parity (parity f) = f := by
  funext q
  simp [parity]

namespace Medium

variable (M : Medium X)

variable {m : Measure X} [SFinite m]

theorem collision_congr_ae {f h : X × S2 → ℝ} (hfh : f =ᵐ[m.prod sphereProb] h) :
    M.collision f =ᵐ[m.prod sphereProb] M.collision h := by
  filter_upwards [hfh, M.scatter_congr_ae hfh] with q h1 h2
  simp only [collision, h1, h2]

theorem collision_smul (a : ℝ) (f : X × S2 → ℝ) : M.collision (a • f) = a • M.collision f := by
  funext q
  simp only [collision, M.scatter_smul a f, Pi.smul_apply, smul_eq_mul]
  ring

variable (m) in
/-- The collision operator as a linear map of `L²`. -/
def collisionLin : Lp ℝ 2 (m.prod sphereProb) →ₗ[ℝ] Lp ℝ 2 (m.prod sphereProb) where
  toFun f := (M.memLp_collision (Lp.memLp f)).toLp _
  map_add' f h := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    exact (M.collision_congr_ae (Lp.coeFn_add f h)).trans
      (M.collision_add_ae (Lp.memLp f) (Lp.memLp h))
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    rw [← M.collision_smul a f]
    exact M.collision_congr_ae (Lp.coeFn_smul a f)

theorem coeFn_collisionLin (f : Lp ℝ 2 (m.prod sphereProb)) :
    M.collisionLin m f =ᵐ[m.prod sphereProb] M.collision f :=
  MemLp.coeFn_toLp (M.memLp_collision (Lp.memLp f))

end Medium

/-- The inner product of `L²` for given representatives. -/
theorem inner_Lp_eq {α : Type*} [MeasurableSpace α] {P : Measure α} (f h : Lp ℝ 2 P)
    {f' h' : α → ℝ} (hf : f =ᵐ[P] f') (hh : h =ᵐ[P] h') : ⟪f, h⟫ = ∫ q, f' q * h' q ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hh] with q h1 h2
  simp [h1, h2, mul_comm]

namespace Medium

variable (M : Medium X) {m : Measure X} [SFinite m]

theorem isSymmetric_collisionLin : (M.collisionLin m).IsSymmetric := by
  intro f h
  rw [inner_Lp_eq _ _ (M.coeFn_collisionLin f) (ae_eq_refl h),
    inner_Lp_eq _ _ (ae_eq_refl f) (M.coeFn_collisionLin h)]
  exact (M.integral_collision_mul_comm (Lp.memLp f) (Lp.memLp h)).symm

variable (m) in
/-- The collision operator as a bounded operator on `L²`. -/
def collisionL2 : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb) :=
  ⟨M.collisionLin m, M.isSymmetric_collisionLin.continuous⟩

theorem coeFn_collisionL2 (f : Lp ℝ 2 (m.prod sphereProb)) :
    M.collisionL2 m f =ᵐ[m.prod sphereProb] M.collision f :=
  M.coeFn_collisionLin f

theorem isPositive_collisionL2 : (M.collisionL2 m).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨M.isSymmetric_collisionLin, fun f => ?_⟩
  rw [real_inner_comm, inner_Lp_eq _ _ (ae_eq_refl f) (M.coeFn_collisionL2 f)]
  exact M.collision_nonneg (Lp.memLp f)

end Medium

/-- Parity as a linear isometry of `L²`. -/
def parityL2 (m : Measure X) [SFinite m] :
    Lp ℝ 2 (m.prod sphereProb) →ₗᵢ[ℝ] Lp ℝ 2 (m.prod sphereProb) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_reflect m)

theorem coeFn_parityL2 {m : Measure X} [SFinite m] (f : Lp ℝ 2 (m.prod sphereProb)) :
    parityL2 m f =ᵐ[m.prod sphereProb] parity f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_reflect m)

theorem parityL2_parityL2 {m : Measure X} [SFinite m] (f : Lp ℝ 2 (m.prod sphereProb)) :
    parityL2 m (parityL2 m f) = f := by
  refine Lp.ext ?_
  refine (coeFn_parityL2 _).trans ((parity_congr_ae (coeFn_parityL2 f)).trans ?_)
  rw [parity_parity]

theorem inner_parityL2_left {m : Measure X} [SFinite m] (f h : Lp ℝ 2 (m.prod sphereProb)) :
    ⟪parityL2 m f, h⟫ = ⟪f, parityL2 m h⟫ := by
  rw [← (parityL2 m).inner_map_map f, parityL2_parityL2]

theorem collisionL2_parityL2 (M : Medium X) {m : Measure X} [SFinite m]
    (f : Lp ℝ 2 (m.prod sphereProb)) :
    M.collisionL2 m (parityL2 m f) = parityL2 m (M.collisionL2 m f) := by
  refine Lp.ext ?_
  refine (M.coeFn_collisionL2 _).trans ((M.collision_congr_ae (coeFn_parityL2 f)).trans ?_)
  rw [M.collision_parity]
  exact (parity_congr_ae (M.coeFn_collisionL2 f)).symm.trans (coeFn_parityL2 _).symm

end RadiativeBounds
