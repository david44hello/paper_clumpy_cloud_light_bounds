-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RadiativeBounds.Definitions

/-!
# Transport systems

The slab, the half-space and the curved spherical shell share one structure: a phase space
`X × S²`, two faces `Y × S²` with the cosine `c` of the direction and the weights `w0`, `wL`, and
a core of functions that are `C¹` up to the boundary. The transport space is defined by testing
against the core. A valid system supplies the divergence identity on the core and the uniqueness
of weak solutions of `D u = -λ u` with zero incoming trace. Everything else follows from that.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- The data of a transport system. `Core v Dv v0 vL` says that `v` is a core function with
streaming derivative `Dv` and boundary values `v0` and `vL`. -/
structure TransportData (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- position measure -/
  m : Measure X
  /-- normalized measure on each face -/
  ν : Measure Y
  /-- cosine between direction and the first-to-last-face direction -/
  c : Y × S2 → ℝ
  /-- weight of the first face -/
  w0 : ℝ
  /-- weight of the last face -/
  wL : ℝ
  /-- core functions -/
  Core : (X × S2 → ℝ) → (X × S2 → ℝ) → (Y × S2 → ℝ) → (Y × S2 → ℝ) → Prop

namespace TransportData

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (T : TransportData X Y)

/-- phase-space measure -/
def P : Measure (X × S2) := T.m.prod sphereProb

/-- unweighted face measure -/
def F : Measure (Y × S2) := T.ν.prod sphereProb

/-- face measure with weight `|c|` -/
def face : Measure (Y × S2) := T.F.withDensity fun q => ENNReal.ofReal |T.c q|

/-- The transport space, defined by testing against the core. -/
structure W (u Du : X × S2 → ℝ) (u0 uL : Y × S2 → ℝ) : Prop where
  memLp : MemLp u 2 T.P
  memLp_deriv : MemLp Du 2 T.P
  memLp_trace0 : MemLp u0 2 T.face
  memLp_traceL : MemLp uL 2 T.face
  green : ∀ v Dv v0 vL, T.Core v Dv v0 vL →
    ∫ q, (u q * Dv q + Du q * v q) ∂T.P =
      T.wL * (∫ q, T.c q * uL q * vL q ∂T.F) - T.w0 * ∫ q, T.c q * u0 q * v0 q ∂T.F

/-- What each geometry has to supply. -/
structure Valid : Prop where
  sFinite_m : SFinite T.m
  prob_ν : IsProbabilityMeasure T.ν
  measurable_c : Measurable T.c
  c_neg : ∀ y Ω, T.c (y, -Ω) = -T.c (y, Ω)
  c_abs_le : ∀ q, |T.c q| ≤ 1
  c_half : ∀ y, ∫ Ω, max (T.c (y, Ω)) 0 ∂sphereProb = 1 / 4
  w0_nonneg : 0 ≤ T.w0
  wL_nonneg : 0 ≤ T.wL
  core_measurable : ∀ {v Dv v0 vL}, T.Core v Dv v0 vL →
    AEStronglyMeasurable v T.P ∧ AEStronglyMeasurable Dv T.P ∧
      AEStronglyMeasurable v0 T.F ∧ AEStronglyMeasurable vL T.F
  core_bounded : ∀ {v Dv v0 vL}, T.Core v Dv v0 vL →
    ∃ C : ℝ, (∀ᵐ q ∂T.P, |v q| ≤ C ∧ |Dv q| ≤ C) ∧ ∀ᵐ q ∂T.F, |v0 q| ≤ C ∧ |vL q| ≤ C
  core_integrable : ∀ {v Dv v0 vL}, T.Core v Dv v0 vL → Integrable v T.P ∧ Integrable Dv T.P
  core_one : IsFiniteMeasure T.m → T.Core (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
  core_add : ∀ {v Dv v0 vL w Dw w0 wL}, T.Core v Dv v0 vL → T.Core w Dw w0 wL →
    T.Core (v + w) (Dv + Dw) (v0 + w0) (vL + wL)
  core_smul : ∀ (a : ℝ) {v Dv v0 vL}, T.Core v Dv v0 vL → T.Core (a • v) (a • Dv) (a • v0) (a • vL)
  core_mul : ∀ {v Dv v0 vL w Dw w0 wL}, T.Core v Dv v0 vL → T.Core w Dw w0 wL →
    T.Core (v * w) (fun q => v q * Dw q + Dv q * w q) (v0 * w0) (vL * wL)
  core_comp : ∀ (G : ℝ → ℝ), ContDiff ℝ 1 G → G 0 = 0 → ∀ {v Dv v0 vL}, T.Core v Dv v0 vL →
    T.Core (G ∘ v) (fun q => deriv G (v q) * Dv q) (G ∘ v0) (G ∘ vL)
  core_parity : ∀ {v Dv v0 vL}, T.Core v Dv v0 vL →
    T.Core (parity v) (fun q => -parity Dv q) (parity v0) (parity vL)
  /-- the divergence identity -/
  core_div : ∀ {v Dv v0 vL}, T.Core v Dv v0 vL →
    ∫ q, Dv q ∂T.P = T.wL * (∫ q, T.c q * vL q ∂T.F) - T.w0 * ∫ q, T.c q * v0 q ∂T.F
  /-- the zero function has zero traces -/
  trace_unique : ∀ u0 uL, T.W (fun _ => 0) (fun _ => 0) u0 uL →
    u0 =ᵐ[ENNReal.ofReal T.w0 • T.face] 0 ∧ uL =ᵐ[ENNReal.ofReal T.wL • T.face] 0
  /-- uniqueness of weak solutions of `D u = -λ u` with zero incoming trace, for one `λ > 0` -/
  unique : ∃ lam : ℝ, 0 < lam ∧ ∀ u u0 uL, T.W u (fun q => -lam * u q) u0 uL →
    (∀ᵐ q ∂T.F, 0 < T.c q → u0 q = 0) → (∀ᵐ q ∂T.F, T.c q < 0 → uL q = 0) → u =ᵐ[T.P] 0
  /-- the zero function is a core function -/
  core_zero : T.Core 0 0 0 0

/-- `u` with derivative `Du` and traces `u0`, `uL` is a limit of core functions, in the graph
norm and in the trace norms. A trace with weight `0` is left free. -/
def Strong (u Du : X × S2 → ℝ) (u0 uL : Y × S2 → ℝ) : Prop :=
  ∃ v Dv : ℕ → X × S2 → ℝ, ∃ v0 vL : ℕ → Y × S2 → ℝ,
    (∀ n, T.Core (v n) (Dv n) (v0 n) (vL n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 T.P) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Dv n - Du) 2 T.P) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (v0 n - u0) 2 (ENNReal.ofReal T.w0 • T.face)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (vL n - uL) 2 (ENNReal.ofReal T.wL • T.face)) atTop (𝓝 0)

/-- `I` solves the transfer equation `D I + χ I = χ_s S I` with constant incoming intensities
`a` on the first face and `b` on the last face. -/
structure Solution (M : Medium X) (a b : ℝ) (I DI : X × S2 → ℝ) (I0 IL : Y × S2 → ℝ) : Prop where
  mem_W : T.W I DI I0 IL
  transfer : ∀ᵐ q ∂T.P, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q
  incoming0 : ∀ᵐ q ∂T.F, 0 < T.c q → I0 q = a
  incomingL : ∀ᵐ q ∂T.F, T.c q < 0 → IL q = b

/-- The half-range face integral `2 ∫_{c>0} c h`. -/
def half (h : Y × S2 → ℝ) : ℝ := 2 * ∫ q, max (T.c q) 0 * h q ∂T.F

/-- normalized flux leaving through the first face -/
def out0 (I0 : Y × S2 → ℝ) : ℝ := 4 * ∫ q, max (-T.c q) 0 * I0 q ∂T.F

/-- normalized flux leaving through the last face -/
def outL (IL : Y × S2 → ℝ) : ℝ := 4 * ∫ q, max (T.c q) 0 * IL q ∂T.F

/-- The collision energy `⟨⟨f, K f⟩⟩`. -/
def energy (M : Medium X) (f : X × S2 → ℝ) : ℝ := ∫ q, f q * M.collision f q ∂T.P

/-- `f` is even, up to a null set. -/
def Even (f : X × S2 → ℝ) : Prop := parity f =ᵐ[T.P] f

/-- `f` is odd, up to a null set. -/
def Odd (f : X × S2 → ℝ) : Prop := parity f =ᵐ[T.P] -f

/-- `Q` bounds the dual energy of `g` on even functions: `-2 ⟨⟨f, g⟩⟩ ≤ ⟨⟨f, K₊ f⟩⟩ + Q`. If
`K₊^{1/2} q = g` with `q` even, this holds with `Q = ‖q‖²`. -/
def DualEnergyEven (M : Medium X) (g : X × S2 → ℝ) (Q : ℝ) : Prop :=
  ∀ f, MemLp f 2 T.P → T.Even f → -2 * ∫ q, f q * g q ∂T.P ≤ T.energy M f + Q

/-- `Q` bounds the dual energy of `g` on odd functions: `-2 ⟨⟨f, g⟩⟩ ≤ ⟨⟨f, K₋ f⟩⟩ + Q`. -/
def DualEnergyOdd (M : Medium X) (g : X × S2 → ℝ) (Q : ℝ) : Prop :=
  ∀ f, MemLp f 2 T.P → T.Odd f → -2 * ∫ q, f q * g q ∂T.P ≤ T.energy M f + Q

end TransportData

end RadiativeBounds
