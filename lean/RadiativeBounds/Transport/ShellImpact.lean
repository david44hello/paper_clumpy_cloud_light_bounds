-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Transport.ShellDivergence

/-!
# The escape impact parameter

`b_esc` is the minimum of `b(r) = r/N(r)` over the shell.
-/

@[expose] public section

noncomputable section

open Set

namespace RadiativeBounds.StaticMetric

variable (G : StaticMetric)

theorem b_pos {r : ℝ} (hr : r ∈ Icc G.Rin G.Rout) : 0 < G.b r :=
  div_pos (G.pos_of_mem hr) (G.N_pos r hr)

/-- The infimum is attained. -/
theorem exists_isLeast_b : ∃ r ∈ Icc G.Rin G.Rout, G.b r = G.besc ∧
    ∀ s ∈ Icc G.Rin G.Rout, G.b r ≤ G.b s := by
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 G.Rin_lt_Rout.le) G.continuousOn_b
  have hle : ∀ s ∈ Icc G.Rin G.Rout, G.b r ≤ G.b s := fun s hs => hmin hs
  have h : IsLeast (G.b '' Icc G.Rin G.Rout) (G.b r) :=
    ⟨mem_image_of_mem _ hr, by rintro _ ⟨s, hs, rfl⟩; exact hle s hs⟩
  exact ⟨r, hr, h.csInf_eq.symm, hle⟩

theorem besc_pos : 0 < G.besc := by
  obtain ⟨r, hr, h, -⟩ := G.exists_isLeast_b
  rw [← h]
  exact G.b_pos hr

theorem besc_le {r : ℝ} (hr : r ∈ Icc G.Rin G.Rout) : G.besc ≤ G.b r := by
  obtain ⟨s, -, h, hle⟩ := G.exists_isLeast_b
  rw [← h]
  exact hle r hr

theorem besc_eq_of_le {r : ℝ} (hr : r ∈ Icc G.Rin G.Rout)
    (h : ∀ s ∈ Icc G.Rin G.Rout, G.b r ≤ G.b s) : G.besc = G.b r := by
  obtain ⟨s, hs, h1, hle⟩ := G.exists_isLeast_b
  rw [← h1]
  exact le_antisymm (hle r hr) (h s hs)

end RadiativeBounds.StaticMetric
