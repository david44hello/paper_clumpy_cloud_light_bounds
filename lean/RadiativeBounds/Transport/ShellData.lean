-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions
public import RadiativeBounds.Transport.System

/-!
# The data of a spherical shell as a transport system
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- The transport system of a curved shell. -/
def StaticMetric.data (G : StaticMetric) : TransportData E3 S2 where
  m := G.posMeasure
  ν := sphereProb
  c := faceMu
  w0 := 4 * Real.pi * G.bin ^ 2
  wL := 4 * Real.pi * G.bout ^ 2
  Core := fun v Dv v0 vL => ∃ t : E3 × E3 → ℝ, ContDiff ℝ 1 t ∧
    v = (fun q => t (q.1, (q.2 : E3))) ∧ Dv = G.geodesicStream t ∧
    v0 = (fun q => t (G.Rin • (q.1 : E3), (q.2 : E3))) ∧
    vL = fun q => t (G.Rout • (q.1 : E3), (q.2 : E3))

end RadiativeBounds
