-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# All definitions

Directions, optical media and the scattering operator; the slab, the half-space and the spherical
shells with their transport spaces and solutions; optical depths and the homogenized diffusion
resistance; and the objects of the single theorems.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace RadiativeBounds

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of propagation directions. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- The normalized area measure `dΩ/(4π)` on the unit sphere. -/
def sphereProb : Measure S2 :=
  (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure E3).toSphere

/-- The Legendre polynomials, by Bonnet's recursion
`(n+2) P_{n+2}(t) = (2n+3) t P_{n+1}(t) - (n+1) P_n(t)`. -/
def legendreP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 =>
      Polynomial.C ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * Polynomial.X * legendreP (n + 1)
        - Polynomial.C (((n : ℝ) + 1) / ((n : ℝ) + 2)) * legendreP n

/-- Optical coefficients on a position space `X`, given at every point: a bounded measurable
extinction `χ ≥ 0` (which may vanish on sets of positive measure: vacuum voids), a measurable
single-scattering albedo `0 ≤ ω₀ ≤ 1` and a jointly measurable, non-negative, normalized scattering
phase function `p(x, ·)` on `[-1, 1]`. -/
structure Medium (X : Type*) [MeasurableSpace X] where
  /-- extinction coefficient -/
  χ : X → ℝ
  /-- single-scattering albedo -/
  ω₀ : X → ℝ
  /-- scattering phase function -/
  p : X → ℝ → ℝ
  measurable_χ : Measurable χ
  measurable_ω₀ : Measurable ω₀
  measurable_p : Measurable (Function.uncurry p)
  χ_nonneg : ∀ x, 0 ≤ χ x
  χ_bounded : ∃ C, ∀ x, χ x ≤ C
  ω₀_mem : ∀ x, ω₀ x ∈ Icc (0 : ℝ) 1
  p_nonneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ p x t
  p_normalized : ∀ x, (1 / 2) * ∫ t in (-1 : ℝ)..1, p x t = 1

namespace Medium

variable {X : Type*} [MeasurableSpace X] (M : Medium X)

/-- Absorption coefficient `χ_a = (1 - ω₀) χ`. -/
def χa (x : X) : ℝ := (1 - M.ω₀ x) * M.χ x

/-- Scattering coefficient `χ_s = ω₀ χ`. -/
def χs (x : X) : ℝ := M.ω₀ x * M.χ x

/-- Legendre moments `g_ℓ(x) = ½ ∫_{-1}^{1} p(x, t) P_ℓ(t) dt` of the phase function. -/
def g (l : ℕ) (x : X) : ℝ := (1 / 2) * ∫ t in (-1 : ℝ)..1, M.p x t * (legendreP l).eval t

/-- Transport extinction `χ_tr = χ (1 - ω₀ g₁)`. -/
def χtr (x : X) : ℝ := M.χ x * (1 - M.ω₀ x * M.g 1 x)

/-- The local scattering operator `(S I)(x, Ω) = ∫ p(x, Ω·Ω') I(x, Ω') dΩ'/(4π)`. -/
def scatter (I : X × S2 → ℝ) (q : X × S2) : ℝ :=
  ∫ Ω' : S2, M.p q.1 ⟪(q.2 : E3), (Ω' : E3)⟫ * I (q.1, Ω') ∂sphereProb

/-- The collision operator `K I = χ (I - ω₀ S I)`. On even functions of the direction it is the
paper's `K₊`, on odd ones the paper's `K₋`. -/
def collision (I : X × S2 → ℝ) (q : X × S2) : ℝ :=
  M.χ q.1 * (I q - M.ω₀ q.1 * M.scatter I q)

/-- The medium is conservative: `ω₀ ≡ 1`. -/
def Conservative : Prop := ∀ x, M.ω₀ x = 1

/-- Scattering is isotropic: `g_ℓ ≡ 0` for all `ℓ ≥ 1`. -/
def IsotropicScattering : Prop := ∀ l, 1 ≤ l → ∀ x, M.g l x = 0

/-- `min (0, inf_{ℓ ≥ 3 odd} g_ℓ(x))`. -/
def gMinOdd3 (x : X) : ℝ := min 0 (⨅ k : ℕ, M.g (2 * k + 3) x)

/-- `min (0, inf_{ℓ ≥ 1 odd} g_ℓ(x))`. -/
def gMinOdd1 (x : X) : ℝ := min 0 (⨅ k : ℕ, M.g (2 * k + 1) x)

end Medium

/-- The parity involution `(P f)(x, Ω) = f(x, -Ω)`. -/
def parity {X : Type*} (f : X × S2 → ℝ) (q : X × S2) : ℝ := f (q.1, -q.2)

/-- Even-parity part `ψ` of an intensity. -/
def evenPart {X : Type*} (f : X × S2 → ℝ) (q : X × S2) : ℝ := (f q + f (q.1, -q.2)) / 2

/-- Odd-parity part `φ` of an intensity. -/
def oddPart {X : Type*} (f : X × S2 → ℝ) (q : X × S2) : ℝ := (f q - f (q.1, -q.2)) / 2

/-- The universal function `L(x) = 1 - x + (x²/2) ln (1 + 2/x)` for `x > 0`, `L(0) = 1`. -/
def Lfun (x : ℝ) : ℝ := if x = 0 then 1 else 1 - x + x ^ 2 / 2 * Real.log (1 + 2 / x)

/-- The rank-one (Sherman-Morrison) anisotropic function
`L_*(τ_*, τ_tr) = L(τ_*) / (1 - ¾ (τ_* - τ_tr) L(τ_*))`. -/
def Lstar (τs τtr : ℝ) : ℝ := Lfun τs / (1 - 3 / 4 * (τs - τtr) * Lfun τs)

/-- Positions `((x, y), z)` in a slab. -/
abbrev SlabPos : Type := (ℝ × ℝ) × ℝ

/-- A slab `T²_{Lx,Ly} × (0, L)`. -/
structure Slab where
  /-- first horizontal period -/
  Lx : ℝ
  /-- second horizontal period -/
  Ly : ℝ
  /-- thickness -/
  L : ℝ
  Lx_pos : 0 < Lx
  Ly_pos : 0 < Ly
  L_pos : 0 < L

/-- The horizontal average `⟨·⟩_⊥` as a probability measure on the period cell, for positive
periods. -/
def cellProb (Lx Ly : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / (Lx * Ly)) • volume.restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)

/-- A direction as a displacement of slab positions. -/
def slabDir (Ω : E3) : SlabPos := ((Ω 0, Ω 1), Ω 2)

/-- The cosine `μ = Ω·z` of a direction. -/
def mu (Ω : S2) : ℝ := (Ω : E3) 2

/-- Horizontally periodic functions that are `C¹` up to the boundary, given as restrictions of
`C¹` functions on the whole space of positions and direction vectors. -/
def SlabTest (Lx Ly : ℝ) (v : SlabPos × E3 → ℝ) : Prop :=
  ContDiff ℝ 1 v ∧
    (∀ x y z Ω, v (((x + Lx, y), z), Ω) = v (((x, y), z), Ω)) ∧
    (∀ x y z Ω, v (((x, y + Ly), z), Ω) = v (((x, y), z), Ω))

/-- The streaming derivative `Ω·∇v` of a `C¹` function. -/
def slabStream (v : SlabPos × E3 → ℝ) (q : SlabPos × S2) : ℝ :=
  fderiv ℝ v (q.1, (q.2 : E3)) (slabDir (q.2 : E3), 0)

/-- The face measure `⟨·⟩_⊥ |μ| dΩ/(4π)`. -/
def slabFace (Lx Ly : ℝ) : Measure ((ℝ × ℝ) × S2) :=
  ((cellProb Lx Ly).prod sphereProb).withDensity fun q => ENNReal.ofReal |mu q.2|

namespace Slab

variable (D : Slab)

/-- The position measure `⟨∫₀ᴸ · dz⟩_⊥`. -/
def posMeasure : Measure SlabPos :=
  (cellProb D.Lx D.Ly).prod (volume.restrict (Ioo 0 D.L))

/-- The phase-space measure `⟨∫₀ᴸ dz ∫ dΩ/(4π) ·⟩_⊥`. -/
def phase : Measure (SlabPos × S2) := D.posMeasure.prod sphereProb

/-- The transport space `W²(Ω × S²)` of the slab: `Du` is the weak derivative `Ω·∇u`, and
`u0`, `uL` are the traces of `u` on the faces `z = 0` and `z = L`. -/
structure W2 (u Du : SlabPos × S2 → ℝ) (u0 uL : (ℝ × ℝ) × S2 → ℝ) : Prop where
  memLp : MemLp u 2 D.phase
  memLp_deriv : MemLp Du 2 D.phase
  memLp_trace0 : MemLp u0 2 (slabFace D.Lx D.Ly)
  memLp_traceL : MemLp uL 2 (slabFace D.Lx D.Ly)
  green : ∀ v, SlabTest D.Lx D.Ly v →
    ∫ q, (u q * slabStream v q + Du q * v (q.1, (q.2 : E3))) ∂D.phase =
      (∫ q, mu q.2 * uL q * v ((q.1, D.L), (q.2 : E3)) ∂((cellProb D.Lx D.Ly).prod sphereProb))
        - ∫ q, mu q.2 * u0 q * v ((q.1, 0), (q.2 : E3)) ∂((cellProb D.Lx D.Ly).prod sphereProb)

/-- `I` is an admissible solution of the transfer equation `Ω·∇I + χ I = χ_s S I` in the slab
with constant isotropic incoming intensities `a` on `z = 0` and `b` on `z = L`. -/
structure IsSolution (M : Medium SlabPos) (a b : ℝ)
    (I DI : SlabPos × S2 → ℝ) (I0 IL : (ℝ × ℝ) × S2 → ℝ) : Prop where
  mem_W2 : D.W2 I DI I0 IL
  transfer : ∀ᵐ q ∂D.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q
  incoming0 : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 < mu q.2 → I0 q = a
  incomingL : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), mu q.2 < 0 → IL q = b

/-- The vertical integral of the horizontal average, `∫₀ᴸ ⟨f⟩_⊥ dz`. -/
def depth (f : SlabPos → ℝ) : ℝ := ∫ z in (0 : ℝ)..D.L, ∫ y, f (y, z) ∂cellProb D.Lx D.Ly

end Slab

/-- Upward (`μ > 0`) normalized flux `π⁻¹ ⟨∫_{μ>0} μ I dΩ⟩_⊥` through a face. -/
def fluxUp (Lx Ly : ℝ) (J : (ℝ × ℝ) × S2 → ℝ) : ℝ :=
  4 * ∫ q, max (mu q.2) 0 * J q ∂((cellProb Lx Ly).prod sphereProb)

/-- Downward (`μ < 0`) normalized flux `π⁻¹ ⟨∫_{μ<0} |μ| I dΩ⟩_⊥` through a face. -/
def fluxDown (Lx Ly : ℝ) (J : (ℝ × ℝ) × S2 → ℝ) : ℝ :=
  4 * ∫ q, max (-mu q.2) 0 * J q ∂((cellProb Lx Ly).prod sphereProb)

/-- Layer-harmonic mean `⟨f⁻¹⟩_⊥⁻¹` at height `z`. It is `0` when `f` vanishes on a set of
positive measure of the layer or `f⁻¹` is not integrable there. -/
def layerHarmonic (Lx Ly : ℝ) (f : SlabPos → ℝ) (z : ℝ) : ℝ :=
  (∫⁻ y, (ENNReal.ofReal (f (y, z)))⁻¹ ∂cellProb Lx Ly)⁻¹.toReal

/-- The position measure of the half-space `T² × (0, ∞)`. -/
def halfPos (Lx Ly : ℝ) : Measure SlabPos :=
  (cellProb Lx Ly).prod (volume.restrict (Ioi 0))

/-- The transport space `W²` of the half-space `T² × (0, ∞)`. The test functions vanish at
large heights. -/
structure HalfW2 (Lx Ly : ℝ) (u Du : SlabPos × S2 → ℝ) (u0 : (ℝ × ℝ) × S2 → ℝ) : Prop where
  memLp : MemLp u 2 ((halfPos Lx Ly).prod sphereProb)
  memLp_deriv : MemLp Du 2 ((halfPos Lx Ly).prod sphereProb)
  memLp_trace0 : MemLp u0 2 (slabFace Lx Ly)
  green : ∀ v, SlabTest Lx Ly v → (∃ R, ∀ y z Ω, R ≤ z → v ((y, z), Ω) = 0) →
    ∫ q, (u q * slabStream v q + Du q * v (q.1, (q.2 : E3))) ∂((halfPos Lx Ly).prod sphereProb) =
      - ∫ q, mu q.2 * u0 q * v ((q.1, 0), (q.2 : E3)) ∂((cellProb Lx Ly).prod sphereProb)

/-- An admissible half-space solution with unit isotropic illumination on `z = 0`. -/
structure IsHalfSolution (Lx Ly : ℝ) (M : Medium SlabPos)
    (I DI : SlabPos × S2 → ℝ) (I0 : (ℝ × ℝ) × S2 → ℝ) : Prop where
  mem_W2 : HalfW2 Lx Ly I DI I0
  transfer : ∀ᵐ q ∂((halfPos Lx Ly).prod sphereProb),
    DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q
  incoming0 : ∀ᵐ q ∂((cellProb Lx Ly).prod sphereProb), 0 < mu q.2 → I0 q = 1

/-- The unit vector `x/|x|` for `x ≠ 0`. -/
def unitVec (x : E3) : E3 := ‖x‖⁻¹ • x

/-- The cosine `μ = Ω·x/|x|` between a direction and the outward radial direction. -/
def radialMu (x : E3) (Ω : S2) : ℝ := ⟪unitVec x, (Ω : E3)⟫

/-- The radii of a spherical shell. -/
structure Shell where
  /-- inner radius -/
  Rin : ℝ
  /-- outer radius -/
  Rout : ℝ
  Rin_pos : 0 < Rin
  Rin_lt_Rout : Rin < Rout

/-- The open shell `{Rin < |x| < Rout}`. -/
def Shell.region (D : Shell) : Set E3 := {x | D.Rin < ‖x‖ ∧ ‖x‖ < D.Rout}

/-- The positive `C²` metric functions `N`, `B` on `[Rin, Rout]` of a static spherically symmetric
spacetime `ds² = -N(r)² dt² + B(r)² dr² + r² (dθ² + sin²θ dφ²)` over a shell. -/
structure StaticMetric extends Shell where
  /-- lapse -/
  N : ℝ → ℝ
  /-- radial metric function -/
  B : ℝ → ℝ
  contDiffOn_N : ContDiffOn ℝ 2 N (Icc Rin Rout)
  contDiffOn_B : ContDiffOn ℝ 2 B (Icc Rin Rout)
  N_pos : ∀ r ∈ Icc Rin Rout, 0 < N r
  B_pos : ∀ r ∈ Icc Rin Rout, 0 < B r

/-- The flat metric `N = B = 1` over a shell. -/
def Shell.flat (D : Shell) : StaticMetric where
  toShell := D
  N := fun _ => 1
  B := fun _ => 1
  contDiffOn_N := contDiffOn_const
  contDiffOn_B := contDiffOn_const
  N_pos := fun _ _ => one_pos
  B_pos := fun _ _ => one_pos

namespace StaticMetric

variable (G : StaticMetric)

/-- The impact-parameter function `b(r) = r / N(r)`. -/
def b (r : ℝ) : ℝ := r / G.N r

/-- `b_in = b(Rin)`. -/
def bin : ℝ := G.b G.Rin

/-- `b_out = b(Rout)`. -/
def bout : ℝ := G.b G.Rout

/-- The gravitational escape impact parameter `b_esc = inf_{[Rin, Rout]} r/N(r)`. -/
def besc : ℝ := sInf (G.b '' Icc G.Rin G.Rout)

/-- `b(r) = r/N(r)` does not increase up to some radius and does not decrease after it. This is the
shape that keeps almost every null geodesic from being trapped: a ray moves where `b(r)` is at least
its impact parameter, and exceptions such as a circular orbit at the minimum of `b` form a null set.
Flat space and the Schwarzschild metric with `Rin > 2M` are examples. -/
def NonTrapping : Prop :=
  ∃ r₀ ∈ Icc G.Rin G.Rout, AntitoneOn G.b (Icc G.Rin r₀) ∧ MonotoneOn G.b (Icc r₀ G.Rout)

/-- `κ(r) = (1/B) (1/r - N'/N)`, the coefficient of `(1 - μ²) ∂_μ` in the geodesic generator. It is
only used in the open shell. -/
def kappa (r : ℝ) : ℝ := (1 / G.B r) * (1 / r - deriv G.N r / G.N r)

/-- The redshifted position measure: the redshifted Liouville measure is
`dμ_GR = (B r²/N²) dr dΩ_x dΩ_loc/(4π) = (B/N²) dx dΩ_loc/(4π)`. -/
def posMeasure : Measure E3 :=
  (volume.restrict G.region).withDensity fun x => ENNReal.ofReal (G.B ‖x‖ / G.N ‖x‖ ^ 2)

/-- The redshifted Liouville measure `dμ_GR` on phase space. -/
def phase : Measure (E3 × S2) := G.posMeasure.prod sphereProb

/-- The derivative `L_geo v = dv/dℓ_loc` of a `C¹` function along null geodesics, with respect to
local static proper length. A phase-space point is `(x, Ω)` with `x` in the shell and `Ω` the unit
direction in the static frame, whose radial component is `μ = Ω·n`, `n = x/|x|`. In these
coordinates the geodesic generator is
`(μ/B) ∂_r + (1/r) (Ω - μ n)·∂_n + (κ - 1/r) (n - μ Ω)·∂_Ω`. It is the operator of the paper
(`theorem5_operator_in_angles`), and for `N = B = 1` it is `Ω·∇`. It is only used in the open shell. -/
def geodesicStream (v : E3 × E3 → ℝ) (q : E3 × S2) : ℝ :=
  fderiv ℝ v (q.1, (q.2 : E3))
    ((radialMu q.1 q.2 / G.B ‖q.1‖) • unitVec q.1
        + ((q.2 : E3) - radialMu q.1 q.2 • unitVec q.1),
      (G.kappa ‖q.1‖ - 1 / ‖q.1‖) • (unitVec q.1 - radialMu q.1 q.2 • (q.2 : E3)))

end StaticMetric

/-- The measure `dn/(4π) dΩ/(4π)` on a boundary sphere times the directions. -/
def sphereFaceProb : Measure (S2 × S2) := sphereProb.prod sphereProb

/-- The cosine `μ = n·Ω` on a boundary sphere. -/
def faceMu (q : S2 × S2) : ℝ := ⟪(q.1 : E3), (q.2 : E3)⟫

/-- The face measure with weight `|μ|`. -/
def sphereFace : Measure (S2 × S2) :=
  sphereFaceProb.withDensity fun q => ENNReal.ofReal |faceMu q|

/-- The curved transport trace space `W²_GR`: `Du` is the weak derivative of `u` along null
geodesics, `uin` and `uout` are the traces on `r = Rin` and `r = Rout`. Weak derivative and
traces are defined together, by testing against functions that are `C¹` up to the boundary. -/
structure StaticMetric.W2 (G : StaticMetric) (u Du : E3 × S2 → ℝ) (uin uout : S2 × S2 → ℝ) :
    Prop where
  memLp : MemLp u 2 G.phase
  memLp_deriv : MemLp Du 2 G.phase
  memLp_trace_in : MemLp uin 2 sphereFace
  memLp_trace_out : MemLp uout 2 sphereFace
  green : ∀ v : E3 × E3 → ℝ, ContDiff ℝ 1 v →
    ∫ q, (u q * G.geodesicStream v q + Du q * v (q.1, (q.2 : E3))) ∂G.phase =
      4 * Real.pi * G.bout ^ 2 *
          (∫ q, faceMu q * uout q * v (G.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb)
        - 4 * Real.pi * G.bin ^ 2 *
          ∫ q, faceMu q * uin q * v (G.Rin • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb

/-- An admissible solution of the Lindquist-Thorne equation `L_geo I + χ I = ω₀ χ S I` with unit
isotropic emission on `r = Rin` and vacuum outside `r = Rout`. The medium holds the static-frame
coefficients at the local frequency `E_∞/N(r)` of the fixed photon energy `E_∞`. -/
structure StaticMetric.IsSolution (G : StaticMetric) (M : Medium E3)
    (I DI : E3 × S2 → ℝ) (Iin Iout : S2 × S2 → ℝ) : Prop where
  mem_W2 : G.W2 I DI Iin Iout
  transfer : ∀ᵐ q ∂G.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q
  incoming_in : ∀ᵐ q ∂sphereFaceProb, 0 < faceMu q → Iin q = 1
  incoming_out : ∀ᵐ q ∂sphereFaceProb, faceMu q < 0 → Iout q = 0

/-- The returned fraction: the inward flux through `r = Rin` over the emitted flux. -/
def StaticMetric.returned (_ : StaticMetric) (Iin : S2 × S2 → ℝ) : ℝ :=
  4 * ∫ q, max (-faceMu q) 0 * Iin q ∂sphereFaceProb

/-- The escaped fraction: the outward flux through `r = Rout` over the emitted flux through
`r = Rin`. The redshifted photon-number flux through a sphere carries the factor `b(r)²`. -/
def StaticMetric.escaped (G : StaticMetric) (Iout : S2 × S2 → ℝ) : ℝ :=
  (G.bout / G.bin) ^ 2 * (4 * ∫ q, max (faceMu q) 0 * Iout q ∂sphereFaceProb)

/-- The streaming derivative `Ω·∇v` of a `C¹` function on the flat shell. -/
def flatStream (v : E3 × E3 → ℝ) (q : E3 × S2) : ℝ :=
  fderiv ℝ v (q.1, (q.2 : E3)) ((q.2 : E3), 0)

/-- Lebesgue measure on the shell times `dΩ/(4π)`. -/
def Shell.phase (D : Shell) : Measure (E3 × S2) :=
  ((volume : Measure E3).restrict D.region).prod sphereProb

/-- The transport space `W²(Ω × S²)` of the flat spherical shell. -/
structure Shell.W2 (D : Shell) (u Du : E3 × S2 → ℝ) (uin uout : S2 × S2 → ℝ) : Prop where
  memLp : MemLp u 2 D.phase
  memLp_deriv : MemLp Du 2 D.phase
  memLp_trace_in : MemLp uin 2 sphereFace
  memLp_trace_out : MemLp uout 2 sphereFace
  green : ∀ v : E3 × E3 → ℝ, ContDiff ℝ 1 v →
    ∫ q, (u q * flatStream v q + Du q * v (q.1, (q.2 : E3))) ∂D.phase =
      4 * Real.pi * D.Rout ^ 2 *
          (∫ q, faceMu q * uout q * v (D.Rout • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb)
        - 4 * Real.pi * D.Rin ^ 2 *
          ∫ q, faceMu q * uin q * v (D.Rin • (q.1 : E3), (q.2 : E3)) ∂sphereFaceProb

/-- An admissible solution of the transfer equation in the flat spherical shell, with unit
isotropic emission on `r = Rin` and vacuum outside `r = Rout`. -/
structure Shell.IsSolution (D : Shell) (M : Medium E3)
    (I DI : E3 × S2 → ℝ) (Iin Iout : S2 × S2 → ℝ) : Prop where
  mem_W2 : D.W2 I DI Iin Iout
  transfer : ∀ᵐ q ∂D.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q
  incoming_in : ∀ᵐ q ∂sphereFaceProb, 0 < faceMu q → Iin q = 1
  incoming_out : ∀ᵐ q ∂sphereFaceProb, faceMu q < 0 → Iout q = 0

/-- The returned fraction `F_ret/(4π² Rin²)` of the flat shell. -/
def Shell.returned (_ : Shell) (Iin : S2 × S2 → ℝ) : ℝ :=
  4 * ∫ q, max (-faceMu q) 0 * Iin q ∂sphereFaceProb

/-- The escape fraction `F_out/(4π² Rin²)` of the flat shell. -/
def Shell.escaped (D : Shell) (Iout : S2 × S2 → ℝ) : ℝ :=
  (D.Rout / D.Rin) ^ 2 * (4 * ∫ q, max (faceMu q) 0 * Iout q ∂sphereFaceProb)

/-- The mean `(1/4π) ∫ f(r n) dΩ_n` over a sphere. -/
def shellMean (f : E3 → ℝ) (r : ℝ) : ℝ := ∫ n : S2, f (r • (n : E3)) ∂sphereProb

/-- Shell-harmonic mean `⟨f(r ·)⁻¹⟩⁻¹`, equal to `0` when `f⁻¹` is not integrable. -/
def shellHarmonic (f : E3 → ℝ) (r : ℝ) : ℝ :=
  (∫⁻ n : S2, (ENNReal.ofReal (f (r • (n : E3))))⁻¹ ∂sphereProb)⁻¹.toReal

namespace Slab

variable (D : Slab) (M : Medium SlabPos)

/-- Mean optical depth `τ = ∫₀ᴸ ⟨χ⟩_⊥ dz`. -/
def tau : ℝ := D.depth M.χ

/-- Absorption optical depth `τ_a = ∫₀ᴸ ⟨χ_a⟩_⊥ dz`. -/
def tauAbs : ℝ := D.depth M.χa

/-- Mean transport optical depth `τ_tr = ∫₀ᴸ ⟨χ_tr⟩_⊥ dz`. -/
def tauTr : ℝ := D.depth M.χtr

/-- `τ_* = ∫₀ᴸ ⟨χ (1 - ω₀ min(0, inf_{ℓ ≥ 3 odd} g_ℓ))⟩_⊥ dz`. -/
def tauStar : ℝ := D.depth fun x => M.χ x * (1 - M.ω₀ x * M.gMinOdd3 x)

/-- Harmonic transport optical depth `τ_{tr,H} = ∫₀ᴸ ⟨χ_tr⁻¹⟩_⊥⁻¹ dz`. -/
def tauH : ℝ := ∫ z in (0 : ℝ)..D.L, layerHarmonic D.Lx D.Ly M.χtr z

/-- The horizontally periodic Sobolev space `H¹` of the slab: `du` is the weak gradient of `u`,
and `u0`, `uL` are its traces on `z = 0` and `z = L`. -/
structure H1 (u : SlabPos → ℝ) (du : SlabPos → E3) (u0 uL : ℝ × ℝ → ℝ) : Prop where
  memLp : MemLp u 2 D.posMeasure
  memLp_grad : MemLp du 2 D.posMeasure
  memLp_trace0 : MemLp u0 2 (cellProb D.Lx D.Ly)
  memLp_traceL : MemLp uL 2 (cellProb D.Lx D.Ly)
  green : ∀ v : SlabPos → ℝ, ContDiff ℝ 1 v →
    (∀ x y z, v ((x + D.Lx, y), z) = v ((x, y), z)) →
    (∀ x y z, v ((x, y + D.Ly), z) = v ((x, y), z)) → ∀ e : E3,
    ∫ x, (u x * fderiv ℝ v x (slabDir e) + ⟪du x, e⟫ * v x) ∂D.posMeasure =
      e 2 * ((∫ y, uL y * v (y, D.L) ∂cellProb D.Lx D.Ly)
        - ∫ y, u0 y * v (y, 0) ∂cellProb D.Lx D.Ly)

/-- The energy `E[u] = ∫₀ᴸ ⟨|∇u|²/χ_tr⟩_⊥ dz`, with `0/0 = 0`. It is only used for the potentials
below, whose gradient vanishes where `χ_tr = 0` and whose integrand is integrable. -/
def gradEnergy (du : SlabPos → E3) : ℝ := ∫ x, ‖du x‖ ^ 2 / M.χtr x ∂D.posMeasure

/-- The finite-energy admissible class `𝒰(χ_tr)`: `u ∈ H¹` with `u = 0` on `z = 0`, `u = 1` on
`z = L`, `∇u = 0` almost everywhere on `{χ_tr = 0}`, and `E[u] < ∞`. -/
structure Potential (u : SlabPos → ℝ) (du : SlabPos → E3) : Prop where
  mem_H1 : D.H1 u du (fun _ => 0) (fun _ => 1)
  void : ∀ᵐ x ∂D.posMeasure, M.χtr x = 0 → du x = 0
  finite : Integrable (fun x => ‖du x‖ ^ 2 / M.χtr x) D.posMeasure

/-- The homogenized diffusion resistance `τ_tr^eff = (inf_{𝒰} E)⁻¹`. If `𝒰` is empty it is `0`,
because the infimum of the empty set of reals is `0` and `0⁻¹ = 0`. -/
def tauEff : ℝ := (sInf {e | ∃ u du, D.Potential M u du ∧ e = D.gradEnergy M du})⁻¹

end Slab

/-- The coefficient `χ (1 - ω₀ min(0, inf_{ℓ odd} g_ℓ))`, averaged over spheres. -/
def shellChiStar (M : Medium E3) (r : ℝ) : ℝ :=
  shellMean (fun x => M.χ x * (1 - M.ω₀ x * M.gMinOdd1 x)) r

/-- Slant optical depth `τ_ray(b) = ∫ χ_*(r)/√(1 - b²/r²) dr` of a flat shell, for `0 ≤ b <
Rin`. -/
def Shell.tauRay (D : Shell) (χs : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ r in D.Rin..D.Rout, χs r / √(1 - b ^ 2 / r ^ 2)

/-- Slant optical depth `τ_GR(b) = ∫ χ_*(r) B(r)/√(1 - N(r)² b²/r²) dr` along null geodesics, for
`0 ≤ b < b_esc`. -/
def StaticMetric.tauGR (G : StaticMetric) (χs : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ r in G.Rin..G.Rout, χs r * G.B r / √(1 - G.N r ^ 2 * b ^ 2 / r ^ 2)

/-- `R` is the positive self-adjoint square root of the collision operator `K` on `L²`. On even
functions it is the paper's `K₊^{1/2}`, on odd functions `K₋^{1/2}`. -/
structure IsCollisionSqrt {X : Type*} [MeasurableSpace X] (M : Medium X) (P : Measure (X × S2))
    (R : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P) : Prop where
  positive : R.IsPositive
  sq : ∀ f : Lp ℝ 2 P, R (R f) =ᵐ[P] M.collision f

section

variable (D : Slab) (M : Medium SlabPos)

/-- The half-range face average `2 ⟨∫_{μ>0} μ h dΩ/(4π)⟩_⊥`. -/
def faceHalf (h : (ℝ × ℝ) × S2 → ℝ) : ℝ :=
  2 * ∫ q, max (mu q.2) 0 * h q ∂((cellProb D.Lx D.Ly).prod sphereProb)

/-- The collision energy `⟨⟨f, K f⟩⟩` of the slab. -/
def slabEnergy (f : SlabPos × S2 → ℝ) : ℝ := ∫ q, f q * M.collision f q ∂D.phase

end

/-- The unit slab. -/
def unitSlab : Slab := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

/-- The vacuum octants `(0, 1/2)³` and `(1/2, 1)³` of the unit slab, continued with period `1` in both
horizontal directions. Their closures touch only at isolated points of the plane `z = 1/2`. -/
def octantVoids : Set SlabPos :=
  {p | (Int.fract p.1.1 < 1 / 2 ∧ Int.fract p.1.2 < 1 / 2 ∧ p.2 < 1 / 2) ∨
    (1 / 2 < Int.fract p.1.1 ∧ 1 / 2 < Int.fract p.1.2 ∧ 1 / 2 < p.2)}

/-- The Rayleigh phase function. -/
def rayleighPhase (t : ℝ) : ℝ := 3 / 4 * (1 + t ^ 2)

/-- The linear-anisotropic (Eddington) phase function. -/
def eddingtonPhase (g t : ℝ) : ℝ := 1 + 3 * g * t

/-- The Henyey-Greenstein phase function. -/
def henyeyGreensteinPhase (g t : ℝ) : ℝ := (1 - g ^ 2) / (1 + g ^ 2 - 2 * g * t) ^ (3 / 2 : ℝ)

/-- The two hemispherical problems of a slab: `I` is illuminated from `z = 0`, `J` from
`z = L`. -/
structure SlabPair (D : Slab) (M : Medium SlabPos) where
  /-- solution illuminated from `z = 0`, its derivative and its traces -/
  I : SlabPos × S2 → ℝ
  /-- streaming derivative of `I` -/
  DI : SlabPos × S2 → ℝ
  /-- trace of `I` on `z = 0` -/
  I0 : (ℝ × ℝ) × S2 → ℝ
  /-- trace of `I` on `z = L` -/
  IL : (ℝ × ℝ) × S2 → ℝ
  /-- solution illuminated from `z = L` -/
  J : SlabPos × S2 → ℝ
  /-- streaming derivative of `J` -/
  DJ : SlabPos × S2 → ℝ
  /-- trace of `J` on `z = 0` -/
  J0 : (ℝ × ℝ) × S2 → ℝ
  /-- trace of `J` on `z = L` -/
  JL : (ℝ × ℝ) × S2 → ℝ
  solI : D.IsSolution M 1 0 I DI I0 IL
  solJ : D.IsSolution M 0 1 J DJ J0 JL

namespace SlabPair

variable {D : Slab} {M : Medium SlabPos} (S : SlabPair D M)

/-- Reflectance `R₀` from `z = 0`. -/
def R0 : ℝ := fluxDown D.Lx D.Ly S.I0

/-- Transmittance `T_{0→L}`. -/
def T0L : ℝ := fluxUp D.Lx D.Ly S.IL

/-- Reflectance `R_L` from `z = L`. -/
def RL : ℝ := fluxUp D.Lx D.Ly S.JL

/-- Transmittance `T_{L→0}`. -/
def TL0 : ℝ := fluxDown D.Lx D.Ly S.J0

/-- Two-sided average reflectance. -/
def Rbar : ℝ := (S.R0 + S.RL) / 2

/-- Two-sided average absorptance `½ ((1 - R₀ - T_{0→L}) + (1 - R_L - T_{L→0}))`. -/
def Abar : ℝ := ((1 - S.R0 - S.T0L) + (1 - S.RL - S.TL0)) / 2

end SlabPair

/-- `B_c = (2/√3) √(χa/χH) tanh(κ L/2)` with `κ = √(3 χa χH)`. -/
def Bc (χa χH L : ℝ) : ℝ :=
  2 / √3 * √(χa / χH) * Real.tanh (√(3 * χa * χH) * L / 2)

/-- An isothermal slab that emits with source `χ_a B` and receives nothing from outside. -/
structure Slab.IsEmission (D : Slab) (M : Medium SlabPos) (B : ℝ)
    (E DE : SlabPos × S2 → ℝ) (E0 EL : (ℝ × ℝ) × S2 → ℝ) : Prop where
  mem_W2 : D.W2 E DE E0 EL
  transfer : ∀ᵐ q ∂D.phase, DE q + M.χ q.1 * E q = M.χs q.1 * M.scatter E q + M.χa q.1 * B
  incoming0 : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 < mu q.2 → E0 q = 0
  incomingL : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), mu q.2 < 0 → EL q = 0

/-- The layer bounds of Theorem 2 (3): `⟨χ_a⟩ ≤ χa`, `⟨χ_tr⁻¹⟩⁻¹ ≥ χtrH > 0`, `⟨χ_tr⟩ ≤ χtr`,
`⟨χ_a⁻¹⟩⁻¹ ≥ χaH > 0` and `⟨(χ(1 - ω₀ g₂))⁻¹⟩⁻¹ ≥ χ2H > 0` for almost every height. -/
structure LayerBounds (Lx Ly : ℝ) (M : Medium SlabPos) (χa χtrH χtr χaH χ2H : ℝ) : Prop where
  χtrH_pos : 0 < χtrH
  χaH_pos : 0 < χaH
  χ2H_pos : 0 < χ2H
  abs_le : ∀ᵐ z ∂volume.restrict (Ioi 0), ∫ y, M.χa (y, z) ∂cellProb Lx Ly ≤ χa
  le_trH : ∀ᵐ z ∂volume.restrict (Ioi 0), χtrH ≤ layerHarmonic Lx Ly M.χtr z
  tr_le : ∀ᵐ z ∂volume.restrict (Ioi 0), ∫ y, M.χtr (y, z) ∂cellProb Lx Ly ≤ χtr
  le_absH : ∀ᵐ z ∂volume.restrict (Ioi 0), χaH ≤ layerHarmonic Lx Ly M.χa z
  le_2H : ∀ᵐ z ∂volume.restrict (Ioi 0),
    χ2H ≤ layerHarmonic Lx Ly (fun x => M.χ x * (1 - M.ω₀ x * M.g 2 x)) z

/-- Lower end of the Bond-albedo sandwich. -/
def bondLower (χa χtrH : ℝ) : ℝ := (√3 - 2 * √(χa / χtrH)) / (√3 + 2 * √(χa / χtrH))

/-- Upper end of the Bond-albedo sandwich. -/
def bondUpper (χtr χaH χ2H : ℝ) : ℝ :=
  1 - 16 / (9 + 4 * √(3 * (χtr / χaH) + 12 / 5 * (χtr / χ2H)))

/-- A frequency-dependent medium in a slab with coherent scattering, whose extinction and albedo are
jointly measurable in frequency and position, and whose phase function is so in the angle as well. A
measurable spectral weight `w ≥ 0` with integral one over `(0, ∞)`. For almost every frequency an
admissible solution whose transmittance `T` and reflectance `A` depend measurably on the frequency. -/
structure SpectralSlab (D : Slab) where
  /-- the medium at frequency `ν` -/
  M : ℝ → Medium SlabPos
  measurable_χ : Measurable fun q : ℝ × SlabPos => (M q.1).χ q.2
  measurable_ω₀ : Measurable fun q : ℝ × SlabPos => (M q.1).ω₀ q.2
  measurable_p : Measurable fun q : (ℝ × SlabPos) × ℝ => (M q.1.1).p q.1.2 q.2
  /-- spectral weight -/
  w : ℝ → ℝ
  measurable_w : Measurable w
  w_nonneg : ∀ ν, 0 ≤ w ν
  w_normalized : ∫ ν in Ioi 0, w ν = 1
  /-- transmittance at frequency `ν` -/
  T : ℝ → ℝ
  /-- hemispherical reflectance at frequency `ν` -/
  A : ℝ → ℝ
  aemeasurable_T : AEMeasurable T (volume.restrict (Ioi 0))
  aemeasurable_A : AEMeasurable A (volume.restrict (Ioi 0))
  solution : ∀ᵐ ν ∂volume.restrict (Ioi 0), ∃ I DI I0 IL,
    D.IsSolution (M ν) 1 0 I DI I0 IL ∧
      T ν = fluxUp D.Lx D.Ly IL ∧ A ν = fluxDown D.Lx D.Ly I0

namespace SpectralSlab

variable {D : Slab} (S : SpectralSlab D)

/-- Bolometric transmittance. -/
def Tbol : ℝ := ∫ ν in Ioi 0, S.w ν * S.T ν

/-- Bolometric hemispherical reflectance. -/
def Abol : ℝ := ∫ ν in Ioi 0, S.w ν * S.A ν

/-- Planck-type mean depth `τ_P = ∫ w(ν) τ(ν) dν ∈ [0, ∞]`. -/
def tauP : ℝ≥0∞ := ∫⁻ ν in Ioi 0, ENNReal.ofReal (S.w ν) * ENNReal.ofReal (D.tau (S.M ν))

/-- Planck-type mean transport depth `τ_{P,tr} = ∫ w(ν) τ_tr(ν) dν ∈ [0, ∞]`. -/
def tauPtr : ℝ≥0∞ := ∫⁻ ν in Ioi 0, ENNReal.ofReal (S.w ν) * ENNReal.ofReal (D.tauTr (S.M ν))

/-- Rosseland-type mean depth `τ_{R,H} = (∫ w(ν) τ_{tr,H}(ν)⁻¹ dν)⁻¹`. It is `0` when
`τ_{tr,H} = 0` with positive weight or when the integral is infinite. -/
def tauRH : ℝ≥0∞ :=
  (∫⁻ ν in Ioi 0, ENNReal.ofReal (S.w ν) * (ENNReal.ofReal (D.tauH (S.M ν)))⁻¹)⁻¹

end SpectralSlab

/-- `L` on `[0, ∞]`, with `L(∞) = 0`. -/
def LfunTop (x : ℝ≥0∞) : ℝ := if x = ⊤ then 0 else Lfun x.toReal

/-- `4/(3x + 9/2)` on `[0, ∞]`, with value `0` at `∞`. -/
def P1Top (x : ℝ≥0∞) : ℝ := if x = ⊤ then 0 else 4 / (3 * x.toReal + 9 / 2)

/-- The Schwarzschild metric `N(r) = B(r)⁻¹ = √(1 - 2M/r)` over a shell with `Rin > 2M`. -/
def Shell.schwarzschild (D : Shell) (m : ℝ) (hin : 2 * m < D.Rin) : StaticMetric where
  toShell := D
  N := fun r => √(1 - 2 * m / r)
  B := fun r => (√(1 - 2 * m / r))⁻¹
  contDiffOn_N := by
    intro r hr
    have hr0 : r ≠ 0 := (D.Rin_pos.trans_le hr.1).ne'
    have hpos : 0 < 1 - 2 * m / r := by
      rw [sub_pos, div_lt_one (D.Rin_pos.trans_le hr.1)]; linarith [hr.1]
    exact ((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0)).sqrt
      hpos.ne').contDiffWithinAt
  contDiffOn_B := by
    intro r hr
    have hr0 : r ≠ 0 := (D.Rin_pos.trans_le hr.1).ne'
    have hpos : 0 < 1 - 2 * m / r := by
      rw [sub_pos, div_lt_one (D.Rin_pos.trans_le hr.1)]; linarith [hr.1]
    exact (((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr0)).sqrt
      hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').contDiffWithinAt
  N_pos := by
    intro r hr
    refine Real.sqrt_pos.2 ?_
    rw [sub_pos, div_lt_one (D.Rin_pos.trans_le hr.1)]; linarith [hr.1]
  B_pos := by
    intro r hr
    refine inv_pos.2 (Real.sqrt_pos.2 ?_)
    rw [sub_pos, div_lt_one (D.Rin_pos.trans_le hr.1)]; linarith [hr.1]

/-- The diffusive upper bound of Theorem 5 (3). -/
def StaticMetric.diffusiveBound (G : StaticMetric) (M : Medium E3) : ℝ :=
  4 / (2 + 2 * (G.bin / G.bout) ^ 2 + 3 * G.bin ^ 2 *
    ∫ r in G.Rin..G.Rout, G.N r ^ 2 * G.B r * shellHarmonic M.χtr r / r ^ 2)

/-- The radial unit vector `n` at the polar angles `θ` and `φ`. -/
def radialDir (θ φ : ℝ) : E3 :=
  !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The unit vector `e_θ`. -/
def polarDir (θ φ : ℝ) : E3 :=
  !₂[Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- The unit vector `e_φ`. -/
def azimuthDir (φ : ℝ) : E3 := !₂[-Real.sin φ, Real.cos φ, 0]

/-- The direction with the cosine `μ` to the radial vector and the azimuth `α` around it:
`Ω = μ n + √(1 - μ²) (cos α e_θ + sin α e_φ)`. -/
def localDir (θ φ μ α : ℝ) : E3 :=
  μ • radialDir θ φ + √(1 - μ ^ 2) • (Real.cos α • polarDir θ φ + Real.sin α • azimuthDir φ)

/-- A function of position and direction in the coordinates `r, θ, φ, μ, α`. -/
def inAngles (v : E3 × E3 → ℝ) (r θ φ μ α : ℝ) : ℝ := v (r • radialDir θ φ, localDir θ φ μ α)

end RadiativeBounds
