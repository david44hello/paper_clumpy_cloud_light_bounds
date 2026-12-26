-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Main.Remarks

/-!
# `C¹` functions lie in the transport spaces

The transport spaces and `H¹` are defined by testing. This file connects the definitions with
ordinary calculus: a function that is `C¹` up to the boundary is a member, its weak derivative is
its ordinary derivative, and its traces are its boundary values. Written out, this is Green's
identity for two `C¹` functions, and it comes from the divergence theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- **Section 2.1, `C¹` functions in the slab.** A horizontally periodic function that is `C¹` up to
the boundary lies in the transport space of the slab. Its weak derivative is `Ω·∇v`, and its traces
are its boundary values. This is Green's identity for two such functions. -/
theorem slab_smooth_mem_W2 (D : Slab) {v : SlabPos × E3 → ℝ} (hv : SlabTest D.Lx D.Ly v) :
    D.W2 (fun q => v (q.1, (q.2 : E3))) (slabStream v)
      (fun q => v ((q.1, 0), (q.2 : E3))) (fun q => v ((q.1, D.L), (q.2 : E3))) :=
  D.data_W_iff.1 (D.valid.W_of_core ⟨v, hv, rfl, rfl, rfl, rfl⟩)

/-- **Section 2.1, `C¹` functions in the half-space.** The same for the half-space, for functions
that vanish at large heights. -/
theorem halfSpace_smooth_mem_W2 {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {v : SlabPos × E3 → ℝ}
    (hv : SlabTest Lx Ly v) (hR : ∃ R, ∀ y z Ω, R ≤ z → v ((y, z), Ω) = 0) :
    HalfW2 Lx Ly (fun q => v (q.1, (q.2 : E3))) (slabStream v)
      (fun q => v ((q.1, 0), (q.2 : E3))) := by
  have h := (halfData_valid hx hy).W_of_core ⟨v, hv, hR, rfl, rfl, rfl, rfl⟩
  refine ⟨h.memLp, h.memLp_deriv, h.memLp_trace0, fun w hw hwR => ?_⟩
  have h1 := h.green _ _ _ _ ⟨w, hw, hwR, rfl, rfl, rfl, rfl⟩
  simpa [halfData, TransportData.P, TransportData.F] using h1

/-- **Section 2.1, `C¹` functions in the flat shell.** A function that is `C¹` up to the boundary
lies in the transport space of the flat shell, with the derivative `Ω·∇v` and with its boundary
values as traces. -/
theorem flatShell_smooth_mem_W2 (D : Shell) {v : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    D.W2 (fun q => v (q.1, (q.2 : E3))) (flatStream v)
      (fun q => v (D.Rin • (q.1 : E3), (q.2 : E3)))
      (fun q => v (D.Rout • (q.1 : E3), (q.2 : E3))) := by
  refine D.W2_iff_flat.2 (D.flat.data_W_iff.1 ?_)
  have h := D.flat.valid.W_of_core ⟨v, hv, rfl, rfl, rfl, rfl⟩
  refine h.congr D.flat.valid ae_eq_rfl ?_ h.memLp_trace0 h.memLp_traceL ae_eq_rfl ae_eq_rfl
  have hae : ∀ᵐ q ∂D.flat.data.P, q.1 ∈ D.flat.region := D.flat.ae_phase_mem_region
  filter_upwards [hae] with q hq
  exact D.geodesicStream_flat hv q hq

/-- **Theorem 5 (1), Green's identity for `C¹` functions.** For every static spherically symmetric
metric with positive `C²` functions `N`, `B`, a function that is `C¹` up to the boundary lies in the
curved transport space. Its weak derivative is the derivative along null geodesics, and its traces
are its boundary values. -/
theorem theorem5_part1_smooth (G : StaticMetric) {v : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    G.W2 (fun q => v (q.1, (q.2 : E3))) (G.geodesicStream v)
      (fun q => v (G.Rin • (q.1 : E3), (q.2 : E3)))
      (fun q => v (G.Rout • (q.1 : E3), (q.2 : E3))) :=
  G.data_W_iff.1 (G.valid.W_of_core ⟨v, hv, rfl, rfl, rfl, rfl⟩)

/-- **Theorem 1, `C¹` functions in `H¹`.** A horizontally periodic `C¹` function lies in the space
`H¹` of the slab, with its ordinary gradient `du` and with its boundary values as traces. -/
theorem slab_smooth_mem_H1 (D : Slab) {u : SlabPos → ℝ} (hu : ContDiff ℝ 1 u)
    (hx : ∀ x y z, u ((x + D.Lx, y), z) = u ((x, y), z))
    (hy : ∀ x y z, u ((x, y + D.Ly), z) = u ((x, y), z)) {du : SlabPos → E3}
    (hdu : ∀ p e, ⟪du p, e⟫ = fderiv ℝ u p (slabDir e)) :
    D.H1 u du (fun y => u (y, 0)) (fun y => u (y, D.L)) := by
  have h : du = slabGrad u := funext fun p => ext_inner_right ℝ fun e => by
    rw [hdu, inner_slabGrad]
  rw [h]
  exact Slab.H1.of_contDiff D hu hx hy

end RadiativeBounds
