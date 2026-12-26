-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The compared statements

Bounds for the steady three-dimensional radiative transfer equation in clumpy media: Lemma 1 and
Theorems 1 to 5 of the paper, with the numbering of version 1. The file has first every definition
that the statements need, then the statements with open proofs, one for each theorem in
`CLAIM_MAP.tsv`. The library `RadiativeBounds` proves them without any assumed result.

* Slabs and half-spaces are periodic in the two horizontal directions. All media are bounded and
  measurable. The extinction may vanish on sets of positive measure (vacuum voids), except where
  Theorem 2 (2) and (3) ask for positive harmonic means in the layers.
* An admissible solution has a square integrable weak derivative along the rays and square integrable
  traces on the boundary. Derivative and traces are defined by testing with `C¹` functions. The first
  statements say that `C¹` functions have their ordinary derivatives and boundary values. No
  statement assumes that Green's identity holds for two weak functions.
* Unit isotropic illumination of `z = 0` in a slab means the incoming intensities `1` at `z = 0` and
  `0` at `z = L`. A pair of admissible solutions in Theorem 2 solves the two problems with the
  incoming intensities `(1, 0)` and `(0, 1)`. In shells the inner sphere emits the intensity `1`, and
  nothing comes in from outside.
* Slab fluxes are divided by `π`, the flux of unit isotropic illumination. Shell fluxes are total
  fluxes divided by the one that the inner sphere emits, in curved shells with the weight `r²/N(r)²`.
* `L(0) = 1`. The depths of a slab are horizontal averages of vertical columns.
* The last part shows that admissible solutions exist: in all slabs and shells, and in half-spaces
  whose absorption coefficient is bounded below by a positive constant.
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

section

/-- **Section 2.1, `C¹` functions in the slab.** A horizontally periodic function that is `C¹` up to
the boundary lies in the transport space of the slab. Its weak derivative is `Ω·∇v`, and its traces
are its boundary values. This is Green's identity for two such functions. -/
theorem slab_smooth_mem_W2 (D : Slab) {v : SlabPos × E3 → ℝ} (hv : SlabTest D.Lx D.Ly v) :
    D.W2 (fun q => v (q.1, (q.2 : E3))) (slabStream v)
      (fun q => v ((q.1, 0), (q.2 : E3))) (fun q => v ((q.1, D.L), (q.2 : E3))) := by
  sorry

/-- **Section 2.1, `C¹` functions in the half-space.** The same for the half-space, for functions
that vanish at large heights. -/
theorem halfSpace_smooth_mem_W2 {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {v : SlabPos × E3 → ℝ}
    (hv : SlabTest Lx Ly v) (hR : ∃ R, ∀ y z Ω, R ≤ z → v ((y, z), Ω) = 0) :
    HalfW2 Lx Ly (fun q => v (q.1, (q.2 : E3))) (slabStream v)
      (fun q => v ((q.1, 0), (q.2 : E3))) := by
  sorry

/-- **Section 2.1, `C¹` functions in the flat shell.** A function that is `C¹` up to the boundary
lies in the transport space of the flat shell, with the derivative `Ω·∇v` and with its boundary
values as traces. -/
theorem flatShell_smooth_mem_W2 (D : Shell) {v : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    D.W2 (fun q => v (q.1, (q.2 : E3))) (flatStream v)
      (fun q => v (D.Rin • (q.1 : E3), (q.2 : E3)))
      (fun q => v (D.Rout • (q.1 : E3), (q.2 : E3))) := by
  sorry

/-- **Theorem 5 (1), Green's identity for `C¹` functions.** For every static spherically symmetric
metric with positive `C²` functions `N`, `B`, a function that is `C¹` up to the boundary lies in the
curved transport space. Its weak derivative is the derivative along null geodesics, and its traces
are its boundary values. -/
theorem theorem5_part1_smooth (G : StaticMetric) {v : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    G.W2 (fun q => v (q.1, (q.2 : E3))) (G.geodesicStream v)
      (fun q => v (G.Rin • (q.1 : E3), (q.2 : E3)))
      (fun q => v (G.Rout • (q.1 : E3), (q.2 : E3))) := by
  sorry

/-- **Theorem 1, `C¹` functions in `H¹`.** A horizontally periodic `C¹` function lies in the space
`H¹` of the slab, with its ordinary gradient `du` and with its boundary values as traces. -/
theorem slab_smooth_mem_H1 (D : Slab) {u : SlabPos → ℝ} (hu : ContDiff ℝ 1 u)
    (hx : ∀ x y z, u ((x + D.Lx, y), z) = u ((x, y), z))
    (hy : ∀ x y z, u ((x, y + D.Ly), z) = u ((x, y), z)) {du : SlabPos → E3}
    (hdu : ∀ p e, ⟪du p, e⟫ = fderiv ℝ u p (slabDir e)) :
    D.H1 u du (fun y => u (y, 0)) (fun y => u (y, D.L)) := by
  sorry

end

section

/-- The positive square root of the collision operator on `L²` of positions times directions exists
and is unique, for every medium and every s-finite measure `m` on the positions. -/
theorem existsUnique_collisionSqrt {X : Type*} [MeasurableSpace X] (M : Medium X)
    (m : Measure X) [SFinite m] :
    ∃! R : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb),
      IsCollisionSqrt M (m.prod sphereProb) R := by
  sorry

/-- The square root commutes with parity, so it maps even functions to even ones and odd functions to
odd ones. The measure is an s-finite measure on the positions times the uniform one on the sphere. -/
theorem IsCollisionSqrt.parity_comm {X : Type*} [MeasurableSpace X] {M : Medium X}
    {m : Measure X} [SFinite m]
    {R : Lp ℝ 2 (m.prod sphereProb) →L[ℝ] Lp ℝ 2 (m.prod sphereProb)}
    (hR : IsCollisionSqrt M (m.prod sphereProb) R) (f h : Lp ℝ 2 (m.prod sphereProb))
    (hfh : h =ᵐ[m.prod sphereProb] parity f) :
    R h =ᵐ[m.prod sphereProb] parity (R f) := by
  sorry

variable (D : Slab) (M : Medium SlabPos) {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}

/-- **Lemma 1 (1), exact dissipation identity,** for every slab, every bounded measurable medium and
every admissible solution with the incoming intensities `1` and `0`. `A` is the reflectance, and
`(1 - A)/4` is the collision energy of the even and of the odd part plus the boundary term. -/
theorem lemma1_dissipation (hI : D.IsSolution M 1 0 I DI I0 IL) :
    (1 / 4) * (1 - fluxDown D.Lx D.Ly I0) =
      slabEnergy D M (evenPart I) + slabEnergy D M (oddPart I)
        + faceHalf D (fun q => oddPart I0 q ^ 2 + oddPart IL q ^ 2) := by
  sorry

/-- **Lemma 1 (2), void-safe dual lower bound**, for every odd trial function `t` of the transport
space with odd traces whose streaming derivative is `K₊^{1/2} q` with `q` even and square
integrable. The solution has the incoming intensities `1` and `0`. -/
theorem lemma1_dual (hI : D.IsSolution M 1 0 I DI I0 IL)
    {R : Lp ℝ 2 D.phase →L[ℝ] Lp ℝ 2 D.phase} (hR : IsCollisionSqrt M D.phase R)
    {t Dt : SlabPos × S2 → ℝ} {t0 tL : (ℝ × ℝ) × S2 → ℝ} (ht : D.W2 t Dt t0 tL)
    (hodd : parity t =ᵐ[D.phase] -t)
    (h0 : parity t0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -t0)
    (hL : parity tL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -tL)
    (q : Lp ℝ 2 D.phase) (hq : parity q =ᵐ[D.phase] q) (hRq : R q =ᵐ[D.phase] Dt) :
    2 * faceHalf D t0 - slabEnergy D M t - ‖q‖ ^ 2
        - faceHalf D (fun q => t0 q ^ 2 + tL q ^ 2) ≤
      (1 / 4) * (1 - fluxDown D.Lx D.Ly I0) := by
  sorry

/-- **Lemma 1 (3), void-safe primal upper bound**, for every even trial function `t` of the
transport space with even traces whose streaming derivative is `K₋^{1/2} r` with `r` odd and square
integrable. The solution has the incoming intensities `1` and `0`. -/
theorem lemma1_primal (hI : D.IsSolution M 1 0 I DI I0 IL)
    {R : Lp ℝ 2 D.phase →L[ℝ] Lp ℝ 2 D.phase} (hR : IsCollisionSqrt M D.phase R)
    {t Dt : SlabPos × S2 → ℝ} {t0 tL : (ℝ × ℝ) × S2 → ℝ} (ht : D.W2 t Dt t0 tL)
    (heven : parity t =ᵐ[D.phase] t)
    (h0 : parity t0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] t0)
    (hL : parity tL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] tL)
    (r : Lp ℝ 2 D.phase) (hr : parity r =ᵐ[D.phase] -r) (hRr : R r =ᵐ[D.phase] Dt) :
    (1 / 4) * (1 - fluxDown D.Lx D.Ly I0) ≤
      slabEnergy D M t + ‖r‖ ^ 2 + faceHalf D (fun q => (1 - t0 q) ^ 2 + tL q ^ 2) := by
  sorry

/-- **Lemma 1, the traces of even and odd functions.** If a function in the transport space of the
slab is even, so are its traces, and if it is odd, so are its traces. So the conditions on the traces
in `lemma1_dual` and `lemma1_primal` follow from the parity of the trial function. -/
theorem lemma1_trace_parity {u Du : SlabPos × S2 → ℝ} {u0 uL : (ℝ × ℝ) × S2 → ℝ}
    (hu : D.W2 u Du u0 uL) :
    (parity u =ᵐ[D.phase] u →
      parity u0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] u0 ∧
        parity uL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] uL) ∧
    (parity u =ᵐ[D.phase] -u →
      parity u0 =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -u0 ∧
        parity uL =ᵐ[(cellProb D.Lx D.Ly).prod sphereProb] -uL) := by
  sorry

/-- Flux conservation in a conservative slab with the incoming intensities `1` and `0`: `T + A =
1`. -/
theorem slab_flux_conservation (hc : M.Conservative) (hI : D.IsSolution M 1 0 I DI I0 IL) :
    fluxUp D.Lx D.Ly IL + fluxDown D.Lx D.Ly I0 = 1 := by
  sorry

/-- With the incoming intensities `1` and `0` the flux fractions of a slab lie between `0` and `1`,
and `A + T ≤ 1`. -/
theorem slab_flux_bounds (hI : D.IsSolution M 1 0 I DI I0 IL) :
    0 ≤ fluxDown D.Lx D.Ly I0 ∧ 0 ≤ fluxUp D.Lx D.Ly IL ∧
      fluxDown D.Lx D.Ly I0 + fluxUp D.Lx D.Ly IL ≤ 1 := by
  sorry

/-- **Positivity in the flat spherical shell.** For every bounded measurable medium, every admissible
solution with unit isotropic emission at `r = Rin` and nothing incoming at `r = Rout` is non-negative
almost everywhere. -/
theorem flatShell_positivity (D : Shell) (M : Medium E3) {I DI : E3 × S2 → ℝ}
    {Iin Iout : S2 × S2 → ℝ} (hI : D.IsSolution M I DI Iin Iout) :
    ∀ᵐ q ∂D.phase, 0 ≤ I q := by
  sorry

end

section

/-- `L(x) = 4 ∫₀¹ μ²/(2μ + x) dμ` for `x > 0`. -/
theorem Lfun_eq_integral {x : ℝ} (hx : 0 < x) :
    Lfun x = 4 * ∫ t in (0 : ℝ)..1, t ^ 2 / (2 * t + x) := by
  sorry

variable (D : Slab) (M : Medium SlabPos) {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}

/-- **Theorem 1 (1), the `P₁` lower bound.** For every slab, every bounded measurable medium (any
phase function, any absorption, arbitrary vacuum voids) and every admissible solution with unit
isotropic illumination of `z = 0`, the reflectance `A` satisfies `1 - A ≥ 4/(3 τ_tr + 9/2)`. -/
theorem theorem1_part1 (hI : D.IsSolution M 1 0 I DI I0 IL) :
    4 / (3 * D.tauTr M + 9 / 2) ≤ 1 - fluxDown D.Lx D.Ly I0 := by
  sorry

/-- **Theorem 1 (2), the anisotropic lower bound.** For every slab, every bounded measurable medium
(any phase function, any absorption, arbitrary vacuum voids) and every admissible solution with unit
isotropic illumination of `z = 0`, the reflectance `A` satisfies `1 - A ≥ L_*(τ_*, τ_tr)`, and the
denominator of `L_*` is positive. -/
theorem theorem1_part2 (hI : D.IsSolution M 1 0 I DI I0 IL) :
    0 < 1 - 3 / 4 * (D.tauStar M - D.tauTr M) * Lfun (D.tauStar M) ∧
      Lstar (D.tauStar M) (D.tauTr M) ≤ 1 - fluxDown D.Lx D.Ly I0 := by
  sorry

/-- `τ_* ≥ τ`, with equality when all odd moments `g_ℓ`, `ℓ ≥ 3`, are non-negative. -/
theorem tau_le_tauStar :
    D.tau M ≤ D.tauStar M ∧
      ((∀ k x, 0 ≤ M.g (2 * k + 3) x) → D.tauStar M = D.tau M) := by
  sorry

/-- **Theorem 1 (2), conservative isotropic scattering.** For `ω₀ ≡ 1` and `g_ℓ ≡ 0` for all
`ℓ ≥ 1`, with arbitrary vacuum voids and for every admissible solution with unit isotropic
illumination of `z = 0`, the transmittance is at least `L(τ)` and the reflectance at most
`1 - L(τ)`, where `τ` is the mean optical depth. -/
theorem theorem1_isotropic (hc : M.Conservative) (hiso : M.IsotropicScattering)
    (hI : D.IsSolution M 1 0 I DI I0 IL) :
    Lfun (D.tau M) ≤ fluxUp D.Lx D.Ly IL ∧ fluxDown D.Lx D.Ly I0 ≤ 1 - Lfun (D.tau M) := by
  sorry

/-- The homogenized resistance lies between the harmonic and the mean transport depth. -/
theorem tauH_le_tauEff_le_tauTr :
    0 ≤ D.tauH M ∧ D.tauH M ≤ D.tauEff M ∧ D.tauEff M ≤ D.tauTr M := by
  sorry

/-- `τ_tr^eff > 0` if and only if the admissible class `𝒰(χ_tr)` is not empty. -/
theorem tauEff_pos_iff : 0 < D.tauEff M ↔ ∃ u du, D.Potential M u du := by
  sorry

/-- **Theorem 1 (3), the diffusion upper bound.** For conservative media (`ω₀ ≡ 1`) and every
admissible solution with unit isotropic illumination of `z = 0`:
`T ≤ 4/(3 τ_tr^eff + 4) ≤ 4/(3 τ_{tr,H} + 4)` and `A ≥ 3 τ_tr^eff/(3 τ_tr^eff + 4)`. -/
theorem theorem1_part3 (hc : M.Conservative) (hI : D.IsSolution M 1 0 I DI I0 IL) :
    fluxUp D.Lx D.Ly IL ≤ 4 / (3 * D.tauEff M + 4) ∧
      4 / (3 * D.tauEff M + 4) ≤ 4 / (3 * D.tauH M + 4) ∧
      3 * D.tauEff M / (3 * D.tauEff M + 4) ≤ fluxDown D.Lx D.Ly I0 := by
  sorry

/-- **Theorem 1 (4), horizontally uniform slabs.** All three transport depths agree. -/
theorem theorem1_uniform_depths (hu : ∀ y y' z, M.χtr (y, z) = M.χtr (y', z)) :
    D.tauEff M = D.tauTr M ∧ D.tauH M = D.tauTr M := by
  sorry

/-- **Theorem 1 (4a), expansion of the bound.** For `τ_* = τ` and `τ_tr = (1 - g) τ`, `L_* = 1 - (1
- ¾ g) τ + O(τ² ln τ)` as `τ → 0⁺`, uniformly for `g ∈ [-1, 1]`. -/
theorem theorem1_thin_bound :
    ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ τ ∈ Ioo 0 δ, ∀ g ∈ Icc (-1 : ℝ) 1,
      |Lstar τ ((1 - g) * τ) - (1 - (1 - 3 / 4 * g) * τ)| ≤ C * τ ^ 2 * |Real.log τ| := by
  sorry

/-- **Theorem 1 (4a), exact slope.** For horizontally uniform conservative slabs with the
linear-anisotropic phase function `p(t) = 1 + 3 g₁ t`, `|g₁| ≤ 1/3`, the transmittance is
`T = 1 - (1 - ¾ g₁) τ + o(τ)` as `τ → 0⁺`. For fixed `g₁` and `ε > 0` one `δ` serves all slabs,
media and admissible solutions of this kind. -/
theorem theorem1_thin_exact {g₁ : ℝ} (hg : |g₁| ≤ 1 / 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Slab) (M : Medium SlabPos), M.Conservative →
      (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = 1 + 3 * g₁ * t) →
      (∀ y y' z, M.χ (y, z) = M.χ (y', z)) → D.tau M < δ →
      ∀ I DI I0 IL, D.IsSolution M 1 0 I DI I0 IL →
        |fluxUp D.Lx D.Ly IL - (1 - (1 - 3 / 4 * g₁) * D.tau M)| ≤ ε * D.tau M := by
  sorry

/-- **Theorem 1 (4a), isotropic scattering.** For horizontally uniform conservative slabs whose
moments `g_ℓ`, `ℓ ≥ 1`, all vanish, `T = 1 - τ + o(τ)` as `τ → 0⁺`. -/
theorem theorem1_thin_isotropic {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Slab) (M : Medium SlabPos), M.Conservative →
      M.IsotropicScattering →
      (∀ y y' z, M.χ (y, z) = M.χ (y', z)) → D.tau M < δ →
      ∀ I DI I0 IL, D.IsSolution M 1 0 I DI I0 IL →
        |fluxUp D.Lx D.Ly IL - (1 - D.tau M)| ≤ ε * D.tau M := by
  sorry

/-- **Theorem 1 (4a), a vanishing `g₁` alone is not sufficient.** For horizontally uniform
conservative slabs with `p(t) = 1 + a P₃(t)`, `0 < a ≤ 1`, and small `τ`, one has `g₁ = 0`, `g₃ = a/7` and
`τ_* = τ_tr = τ`, but `T = 1 - (1 - a/64) τ + o(τ)` as `τ → 0⁺`. For `p ≡ 1`, which has `g₁ = 0` as
well, `theorem1_thin_exact` gives `T = 1 - τ + o(τ)`. -/
theorem theorem1_thin_P3 {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Slab) (M : Medium SlabPos), M.Conservative →
      (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = 1 + a * (legendreP 3).eval t) →
      (∀ y y' z, M.χ (y, z) = M.χ (y', z)) → D.tau M < δ →
      (∀ x, M.g 1 x = 0) ∧ (∀ x, M.g 3 x = a / 7) ∧
        D.tauStar M = D.tau M ∧ D.tauTr M = D.tau M ∧
        ∀ I DI I0 IL, D.IsSolution M 1 0 I DI I0 IL →
          |fluxUp D.Lx D.Ly IL - (1 - (1 - a / 64) * D.tau M)| ≤ ε * D.tau M := by
  sorry

/-- **Theorem 1 (4a), the vacuum slab.** At `τ = 0` the transmittance is `1`. -/
theorem theorem1_vacuum (h0 : D.tau M = 0) (hI : D.IsSolution M 1 0 I DI I0 IL) :
    fluxUp D.Lx D.Ly IL = 1 := by
  sorry

/-- **Theorem 1 (4b), expansion of the bound.** `L_* = 4/(3 τ_tr + 9/2) + O(τ_tr⁻³)` as `τ_tr → ∞`,
uniformly for `τ_* ≥ τ_tr/2`. Every medium satisfies this condition (`tauTr_le_two_mul`). -/
theorem theorem1_thick_bound :
    ∃ C K : ℝ, 0 < K ∧ ∀ τs τtr : ℝ, K ≤ τtr → τtr ≤ 2 * τs →
      |Lstar τs τtr - 4 / (3 * τtr + 9 / 2)| ≤ C / τtr ^ 3 := by
  sorry

/-- **Theorem 1 (4), the depths of a medium.** For every slab and every bounded measurable medium,
`τ_tr ≤ 2 τ` and `τ_tr ≤ 2 τ_*`. -/
theorem tauTr_le_two_mul (D : Slab) (M : Medium SlabPos) :
    D.tauTr M ≤ 2 * D.tau M ∧ D.tauTr M ≤ 2 * D.tauStar M := by
  sorry

/-- **Theorem 1 (4a), expansion of the bound for media.** Let `τ_* = τ` and `ḡ = 1 - τ_tr/τ`. Then
`L_*(τ_*, τ_tr) = 1 - (1 - ¾ ḡ) τ + O(τ² ln τ)` as `τ → 0⁺`, uniformly for all slabs and all bounded
measurable media of this kind. -/
theorem theorem1_thin_medium :
    ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (D : Slab) (M : Medium SlabPos), D.tauStar M = D.tau M →
      0 < D.tau M → D.tau M < δ →
        |Lstar (D.tauStar M) (D.tauTr M) -
            (1 - (1 - 3 / 4 * (1 - D.tauTr M / D.tau M)) * D.tau M)| ≤
          C * D.tau M ^ 2 * |Real.log (D.tau M)| := by
  sorry

/-- **Theorem 1 (4b), expansion of the bound for media.** `L_*(τ_*, τ_tr) = 4/(3 τ_tr + 9/2) +
O(τ_tr⁻³)` as `τ_tr → ∞`, uniformly for all slabs and all bounded measurable media. -/
theorem theorem1_thick_medium :
    ∃ C K : ℝ, 0 < K ∧ ∀ (D : Slab) (M : Medium SlabPos), K ≤ D.tauTr M →
      |Lstar (D.tauStar M) (D.tauTr M) - 4 / (3 * D.tauTr M + 9 / 2)| ≤ C / D.tauTr M ^ 3 := by
  sorry

/-- **Theorem 1 (4b), the diffusion law.** For conservative slabs with horizontally uniform
transport extinction and `τ_tr > 0`, every admissible solution with unit isotropic illumination of
`z = 0` satisfies `|T/(4/(3 τ_tr)) - 1| ≤ (3/2)/τ_tr`. So `T = (4/(3 τ_tr)) (1 + O(τ_tr⁻¹))` as
`τ_tr → ∞`. -/
theorem theorem1_thick_exact (hc : M.Conservative)
    (hu : ∀ y y' z, M.χtr (y, z) = M.χtr (y', z)) (hτ : 0 < D.tauTr M)
    (hI : D.IsSolution M 1 0 I DI I0 IL) :
    |fluxUp D.Lx D.Ly IL / (4 / (3 * D.tauTr M)) - 1| ≤ (3 / 2) / D.tauTr M := by
  sorry

end

section

/-- **Lemma 1 (3), the witness of an isotropic trial function.** Let `w` be a square integrable
vector field, for example a gradient `∇ψ`, with `w = 0` almost everywhere on `{χ_tr = 0}` and
finite energy `∫ |w|²/χ_tr`. Then `Ω·w = K₋^{1/2} r` with an odd square integrable `r` that
vanishes on `{χ_tr = 0}`, and `‖r‖²` is one third of the energy. -/
theorem lemma1_primal_witness (D : Slab) (M : Medium SlabPos)
    {R : Lp ℝ 2 D.phase →L[ℝ] Lp ℝ 2 D.phase} (hR : IsCollisionSqrt M D.phase R)
    {du : SlabPos → E3} (hdu : MemLp du 2 D.posMeasure)
    (hvoid : ∀ᵐ x ∂D.posMeasure, M.χtr x = 0 → du x = 0)
    (hfin : Integrable (fun x => ‖du x‖ ^ 2 / M.χtr x) D.posMeasure) :
    ∃ r : Lp ℝ 2 D.phase, parity r =ᵐ[D.phase] -r ∧
      R r =ᵐ[D.phase] (fun q => ⟪du q.1, (q.2 : E3)⟫) ∧
      (∀ᵐ q ∂D.phase, M.χtr q.1 = 0 → r q = 0) ∧
      ‖r‖ ^ 2 = 1 / 3 * D.gradEnergy M du := by
  sorry

/-- **Theorem 1, no vacuum is not sufficient for `τ_tr^eff > 0`.** There is a conservative
medium with `χ_tr = x` on the open unit cube, so positive there and almost everywhere on the periodic
slab, whose admissible class is empty, and `τ_tr^eff = 0`. -/
theorem linear_opacity_no_potential :
    ∃ M : Medium SlabPos, M.Conservative ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y z, M.χtr ((x, y), z) = x) ∧
      (∀ᵐ x ∂unitSlab.posMeasure, M.χtr x ≠ 0) ∧
      (¬ ∃ u du, unitSlab.Potential M u du) ∧ unitSlab.tauEff M = 0 := by
  sorry

/-- **Theorem 1, a sufficient condition for `τ_tr^eff > 0`.** `χ_tr ≥ χmin > 0` outside inclusions
`V`, for example vacuum, that have an `H¹` potential with trace `0` on `z = 0`, trace `1` on `z =
L` and `∇u = 0` almost everywhere on `V`. -/
theorem tauEff_pos_of_inclusions (D : Slab) (M : Medium SlabPos) {V : Set SlabPos} {χmin : ℝ}
    (h0 : 0 < χmin) (hV : ∀ᵐ x ∂D.posMeasure, x ∉ V → χmin ≤ M.χtr x)
    {u : SlabPos → ℝ} {du : SlabPos → E3} (hu : D.H1 u du (fun _ => 0) (fun _ => 1))
    (hdu : ∀ᵐ x ∂D.posMeasure, x ∈ V → du x = 0) : 0 < D.tauEff M := by
  sorry

/-- **Theorem 1, `τ_tr^eff > 0` with `τ_{tr,H} = 0`.** In the unit slab there is a conservative
medium for which every layer except possibly `z = 1/2` meets the vacuum in a set of positive
measure, so that the harmonic depth is `0`, but the homogenized resistance is positive. -/
theorem exists_tauH_eq_zero_tauEff_pos :
    ∃ M : Medium SlabPos, M.Conservative ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, z ≠ 1 / 2 → 0 < cellProb 1 1 {y | M.χtr (y, z) = 0}) ∧
      unitSlab.tauH M = 0 ∧ 0 < unitSlab.tauEff M := by
  sorry

/-- The Legendre moments of the Henyey-Greenstein phase function are `g_ℓ = g^ℓ`, for `|g| < 1`. -/
theorem henyeyGreenstein_moment {g : ℝ} (hg : |g| < 1) (l : ℕ) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, henyeyGreensteinPhase g t * (legendreP l).eval t = g ^ l := by
  sorry

/-- **Theorem 1 (2), named phase functions.** `τ_* = τ` if at every position the phase function is
one of these: isotropic, Rayleigh, Eddington, or Henyey-Greenstein with `0 ≤ g < 1`. -/
theorem tauStar_eq_tau_of_named (D : Slab) (M : Medium SlabPos)
    (hp : ∀ x, (∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = 1) ∨
      (∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = rayleighPhase t) ∨
      (∃ g, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = eddingtonPhase g t) ∨
      ∃ g ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, M.p x t = henyeyGreensteinPhase g t) :
    D.tauStar M = D.tau M := by
  sorry

end

section

/-- **Theorem 1, separated inclusions.** Let the transport extinction be at least `χmin > 0` outside
a family of inclusions `V i`. Every `V i` is horizontally periodic, so it holds all periodic copies of
one inclusion. Different `V i` have at least the distance `δ > 0`, and every `V i` keeps the distance
`δ` from at least one face of the slab. Then `τ_tr^eff > 0`. -/
theorem tauEff_pos_of_separated (D : Slab) (M : Medium SlabPos) {χmin δ : ℝ} (h0 : 0 < χmin)
    (hδ : 0 < δ) {ι : Type*} (V : ι → Set SlabPos)
    (hx : ∀ i x y z, ((x + D.Lx, y), z) ∈ V i ↔ ((x, y), z) ∈ V i)
    (hy : ∀ i x y z, ((x, y + D.Ly), z) ∈ V i ↔ ((x, y), z) ∈ V i)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ V i, ∀ q ∈ V j, δ ≤ dist p q)
    (hface : ∀ i, (∀ p ∈ V i, δ ≤ p.2) ∨ ∀ p ∈ V i, p.2 ≤ D.L - δ)
    (hM : ∀ᵐ x ∂D.posMeasure, (∀ i, x ∉ V i) → χmin ≤ M.χtr x) : 0 < D.tauEff M := by
  sorry

end

section

/-- **Theorem 1, vacuum blocks that touch only at isolated points.** If the transport extinction of a
medium in the unit slab is at least `χmin > 0` outside the two octants, then `τ_tr^eff > 0`. -/
theorem octants_tauEff_pos (M : Medium SlabPos) {χmin : ℝ} (h0 : 0 < χmin)
    (hM : ∀ᵐ x ∂unitSlab.posMeasure, x ∉ octantVoids → χmin ≤ M.χtr x) : 0 < unitSlab.tauEff M := by
  sorry

/-- **Theorem 1, vacuum blocks that touch only at isolated points.** If the transport extinction of a
medium in the unit slab vanishes in the two octants, then `τ_{tr,H} = 0`. -/
theorem octants_tauH_eq_zero (M : Medium SlabPos)
    (hM : ∀ᵐ x ∂unitSlab.posMeasure, x ∈ octantVoids → M.χtr x = 0) : unitSlab.tauH M = 0 := by
  sorry

end

section

variable {D : Slab} {M : Medium SlabPos}

/-- **Theorem 2, hemispherical reciprocity.** For every slab, every bounded measurable medium and
every pair of admissible solutions with the incoming intensities `(1, 0)` and `(0, 1)`,
`T_{0→L} = T_{L→0}`. -/
theorem theorem2_reciprocity (S : SlabPair D M) : S.T0L = S.TL0 := by
  sorry

/-- **Theorem 2 (1), the absorptance ceiling.** For every slab, every bounded measurable medium
(any phase function, any albedo, arbitrary vacuum voids) and every pair of admissible solutions with
unit isotropic illumination of `z = 0` and of `z = L`, the absorptance averaged over the two sides is
at most `1 - e^{-2 τ_a} ≤ min(1, 2 τ_a/(1 + τ_a))`. -/
theorem theorem2_part1 (S : SlabPair D M) :
    S.Abar ≤ 1 - Real.exp (-2 * D.tauAbs M) ∧
      1 - Real.exp (-2 * D.tauAbs M) ≤ min 1 (2 * D.tauAbs M / (1 + D.tauAbs M)) := by
  sorry

/-- The exponential ceiling is strictly sharper than the rational one for `x > 0`, and stays
below `1`. -/
theorem theorem2_exp_strict {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-2 * x) < min 1 (2 * x / (1 + x)) := by
  sorry

/-- The classical pure-absorption bound: `1 - 2 E₃(x) ≤ 1 - e^{-2x}` for `x ≥ 0`, with `E₃(x) = ∫₀¹
μ e^{-x/μ} dμ`. -/
theorem theorem2_pure_absorption {x : ℝ} (hx : 0 ≤ x) :
    1 - 2 * (∫ t in (0 : ℝ)..1, t * Real.exp (-x / t)) ≤ 1 - Real.exp (-2 * x) := by
  sorry

/-- **Theorem 2 (1), Kirchhoff's law.** The face-averaged emitted flux of an isothermal slab with
source `χ_a B`, `B ≥ 0`, is `π B` times the average absorptance, so it is at most `π B (1 -
e^{-2τ_a})`. The function `B (1 - I_S)` with `I_S = I + J` is such an emission. -/
theorem theorem2_kirchhoff (S : SlabPair D M) {B : ℝ} (hB : 0 ≤ B) :
    D.IsEmission M B (fun q => B * (1 - (S.I q + S.J q))) (fun q => -B * (S.DI q + S.DJ q))
        (fun q => B * (1 - (S.I0 q + S.J0 q))) (fun q => B * (1 - (S.IL q + S.JL q))) ∧
      ∀ E DE E0 EL, D.IsEmission M B E DE E0 EL →
        (Real.pi * fluxDown D.Lx D.Ly E0 + Real.pi * fluxUp D.Lx D.Ly EL) / 2 =
            Real.pi * B * S.Abar ∧
          Real.pi * B * S.Abar ≤ Real.pi * B * (1 - Real.exp (-2 * D.tauAbs M)) := by
  sorry

/-- The emission ceiling matches `2 π B τ_a` with asymptotic ratio `1` as `τ_a → 0⁺`, for `B >
0`. -/
theorem theorem2_emission_asymptotic {B : ℝ} (hB : 0 < B) :
    Tendsto (fun x : ℝ => Real.pi * B * (1 - Real.exp (-2 * x)) / (2 * Real.pi * B * x))
      (𝓝[>] 0) (𝓝 1) := by
  sorry

/-- **Theorem 2 (2), the diffusive ceiling.** Suppose `⟨χ_a⟩ ≤ χa` and `⟨χ_tr⁻¹⟩⁻¹ ≥ χH > 0` in
almost every layer. Then for every pair of admissible solutions the two-sided absorptance is at most
`min(1 - e^{-2 τ_a}, 2 B_c/(1 + B_c))`, which is at most
`min(1, 2 B_c/(1 + B_c), 2 τ_a/(1 + τ_a))`. -/
theorem theorem2_part2_diffusive (S : SlabPair D M) {χa χH : ℝ} (hχa : 0 ≤ χa) (hχH : 0 < χH)
    (ha : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), ∫ y, M.χa (y, z) ∂cellProb D.Lx D.Ly ≤ χa)
    (hH : ∀ᵐ z ∂volume.restrict (Ioo 0 D.L), χH ≤ layerHarmonic D.Lx D.Ly M.χtr z) :
    S.Abar ≤ min (1 - Real.exp (-2 * D.tauAbs M)) (2 * Bc χa χH D.L / (1 + Bc χa χH D.L)) ∧
      min (1 - Real.exp (-2 * D.tauAbs M)) (2 * Bc χa χH D.L / (1 + Bc χa χH D.L)) ≤
        min (min 1 (2 * Bc χa χH D.L / (1 + Bc χa χH D.L)))
          (2 * D.tauAbs M / (1 + D.tauAbs M)) := by
  sorry

/-- **Theorem 2 (2), the antisymmetric bound.** For every bounded measurable medium, vacuum voids
included, and every pair of admissible solutions: `1 - R + T ≥ 2 L_*(τ_*, τ_tr)`, where `R` is the
two-sided average reflectance and `T` the transmittance. -/
theorem theorem2_part2_antisymmetric (S : SlabPair D M) :
    2 * Lstar (D.tauStar M) (D.tauTr M) ≤ 1 - S.Rbar + S.T0L := by
  sorry

/-- **Theorem 2 (2), separate bounds.** Let `Aub` be any upper bound of the average absorptance,
for example `1 - e^{-2τ_a}` or the diffusive one. Then `T ≥ max(0, L_* - Aub/2)`, and the average
reflectance is at most `1 - L_*` minus half of the average absorptance. -/
theorem theorem2_part2_separate (S : SlabPair D M) {Aub : ℝ} (hA : S.Abar ≤ Aub) :
    max 0 (Lstar (D.tauStar M) (D.tauTr M) - Aub / 2) ≤ S.T0L ∧
      S.Rbar ≤ 1 - Lstar (D.tauStar M) (D.tauTr M) - S.Abar / 2 ∧
      1 - Lstar (D.tauStar M) (D.tauTr M) - S.Abar / 2 ≤
        1 - Lstar (D.tauStar M) (D.tauTr M) := by
  sorry

/-- The layer bounds exclude vacuum voids and conservative regions: `χ_a > 0`, so `χ > 0` and
`ω₀ < 1`, almost everywhere. -/
theorem LayerBounds.abs_pos {Lx Ly : ℝ} {M : Medium SlabPos} {χa χtrH χtr χaH χ2H : ℝ}
    (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H) :
    ∀ᵐ x ∂halfPos Lx Ly, 0 < M.χa x ∧ 0 < M.χ x ∧ M.ω₀ x < 1 := by
  sorry

/-- The layer-harmonic mean of `χ (1 - ω₀ g₂)` is at least the one of `χ_a`, so the bound `χ2H`
can always be chosen at least as large as `χaH`. -/
theorem layerHarmonic_abs_le {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (M : Medium SlabPos)
    (z : ℝ) :
    layerHarmonic Lx Ly M.χa z ≤
      layerHarmonic Lx Ly (fun x => M.χ x * (1 - M.ω₀ x * M.g 2 x)) z := by
  sorry

/-- **Theorem 2 (3), the zero floor.** For every bounded measurable medium, vacuum voids included, the
Bond albedo of every admissible solution in the half-space with unit isotropic illumination of
`z = 0` is non-negative. The layer bounds are not needed. -/
theorem theorem2_part3_nonneg {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {I DI : SlabPos × S2 → ℝ} {I0 : (ℝ × ℝ) × S2 → ℝ} (hI : IsHalfSolution Lx Ly M I DI I0) :
    0 ≤ fluxDown Lx Ly I0 := by
  sorry

/-- **Theorem 2 (3), half-space solutions.** If the layer means of the medium satisfy the bounds
`LayerBounds` (with positive lower bounds `χtrH`, `χaH`, `χ2H`), then the Bond albedo of every
admissible solution in the half-space `T² × (0, ∞)` with unit isotropic illumination of `z = 0` lies
between `max(0, bondLower)` and `bondUpper`. -/
theorem theorem2_part3_halfspace {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {χa χtrH χtr χaH χ2H : ℝ} (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H)
    {I DI : SlabPos × S2 → ℝ} {I0 : (ℝ × ℝ) × S2 → ℝ} (hI : IsHalfSolution Lx Ly M I DI I0) :
    max 0 (bondLower χa χtrH) ≤ fluxDown Lx Ly I0 ∧
      fluxDown Lx Ly I0 ≤ bondUpper χtr χaH χ2H := by
  sorry

/-- **Theorem 2 (3), `T = 0` for a half-space solution.** Every admissible half-space solution `I` has
a trace on each section `z = H`: the trace on the upper face of the slab `0 < z < H`, in whose
transport space the restriction of `I` lies. The upward flux of these traces tends to `0` as `H → ∞`.
The layer bounds are not needed, and vacuum voids are allowed. -/
theorem theorem2_part3_zero_transmittance {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    {M : Medium SlabPos} {I DI : SlabPos × S2 → ℝ} {I0 : (ℝ × ℝ) × S2 → ℝ}
    (hI : IsHalfSolution Lx Ly M I DI I0) :
    (∀ H, ∀ hH : 0 < H, ∃ J, (⟨Lx, Ly, H, hx, hy, hH⟩ : Slab).W2 I DI I0 J) ∧
      ∀ J : ℝ → (ℝ × ℝ) × S2 → ℝ,
        (∀ H, ∀ hH : 0 < H, (⟨Lx, Ly, H, hx, hy, hH⟩ : Slab).W2 I DI I0 (J H)) →
          Tendsto (fun H => fluxUp Lx Ly (J H)) atTop (𝓝 0) := by
  sorry

/-- **Theorem 2 (3), the transmittances tend to `0`.** `T n` is the transmittance of an admissible
solution with the incoming intensities `1` and `0` in a slab of thickness `L n → ∞`. All slabs are
cut out of the same half-space, whose layer means satisfy the bounds `LayerBounds`. Then `T n → 0`.
Convergence of the reflectances is not assumed. -/
theorem theorem2_part3_transmittance {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {χa χtrH χtr χaH χ2H : ℝ} (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H)
    {L T : ℕ → ℝ} (hL : ∀ n, 0 < L n) (hlim : Tendsto L atTop atTop)
    (hsol : ∀ n, ∃ I DI I0 IL, (⟨Lx, Ly, L n, hx, hy, hL n⟩ : Slab).IsSolution M 1 0 I DI I0 IL ∧
      T n = fluxUp Lx Ly IL) :
    Tendsto T atTop (𝓝 0) := by
  sorry

/-- **Theorem 2 (3), limits of finite slabs.** `A n` and `T n` are the reflectance and the
transmittance of admissible solutions with the incoming intensities `1` and `0` in slabs of thickness
`L n → ∞` cut out of the same half-space,
whose layer means satisfy the bounds `LayerBounds`. If `A n` converges, then its limit satisfies the
same two bounds as the albedo of a half-space solution. The transmittances tend to `0`, also without
this condition (`theorem2_part3_transmittance`). -/
theorem theorem2_part3_limit {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) {M : Medium SlabPos}
    {χa χtrH χtr χaH χ2H : ℝ} (hb : LayerBounds Lx Ly M χa χtrH χtr χaH χ2H)
    {L A T : ℕ → ℝ} (hL : ∀ n, 0 < L n) (hlim : Tendsto L atTop atTop)
    (hsol : ∀ n, ∃ I DI I0 IL, (⟨Lx, Ly, L n, hx, hy, hL n⟩ : Slab).IsSolution M 1 0 I DI I0 IL ∧
      A n = fluxDown Lx Ly I0 ∧ T n = fluxUp Lx Ly IL)
    {Ainf : ℝ} (hA : Tendsto A atTop (𝓝 Ainf)) :
    max 0 (bondLower χa χtrH) ≤ Ainf ∧ Ainf ≤ bondUpper χtr χaH χ2H ∧
      Tendsto T atTop (𝓝 0) := by
  sorry

/-- **Theorem 2 (3), asymptotic ratio one.** For homogeneous half-spaces with extinction `c > 0`,
albedo `ω₀ < 1` and constant moments `g₁`, `g₂`, put `ε₁ = (1-ω₀)/(1-ω₀g₁)` and
`ε₂ = (1-ω₀)/(1-ω₀g₂)`. Then `1 - A = (4/√3) √ε₁ (1 + o(1))` as `ε₁, ε₂ → 0`, for every admissible
solution with unit isotropic illumination of `z = 0`. -/
theorem theorem2_part3_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Lx Ly : ℝ), 0 < Lx → 0 < Ly → ∀ (M : Medium SlabPos) (c w g₁ g₂ : ℝ),
      0 < c → w < 1 → (∀ x, M.χ x = c) → (∀ x, M.ω₀ x = w) → (∀ x, M.g 1 x = g₁) →
      (∀ x, M.g 2 x = g₂) → (1 - w) / (1 - w * g₁) < δ → (1 - w) / (1 - w * g₂) < δ →
      ∀ I DI I0, IsHalfSolution Lx Ly M I DI I0 →
        |(1 - fluxDown Lx Ly I0) / (4 / √3 * √((1 - w) / (1 - w * g₁))) - 1| ≤ η := by
  sorry

/-- **Theorem 2 (3), asymptotics of both bounds.** For a homogeneous half-space, with its positive
opacities as the layer bounds, the two ends of the sandwich depend only on `ε₁ = χ_a/χ_tr` and `ε₂ = χ_a/(χ (1 - ω₀
g₂))`. Both give `1 - A = (4/√3) √ε₁ (1 + o(1))` as `ε₁, ε₂ → 0`. -/
theorem theorem2_part3_bounds_asymptotic {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χa χtr χ2 : ℝ, 0 < χa → 0 < χtr → 0 < χ2 →
      χa / χtr < δ → χa / χ2 < δ →
        |(1 - bondLower χa χtr) / (4 / √3 * √(χa / χtr)) - 1| ≤ η ∧
          |(1 - bondUpper χtr χa χ2) / (4 / √3 * √(χa / χtr)) - 1| ≤ η := by
  sorry

/-- **Theorem 2 (3), asymptotic ratio one in the finite-slab limit convention.** The medium is
homogeneous as in `theorem2_part3_asymptotic`, and the reflectances of the slabs are assumed to
converge. -/
theorem theorem2_part3_asymptotic_limit {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Lx Ly : ℝ) (hx : 0 < Lx) (hy : 0 < Ly) (M : Medium SlabPos)
      (c w g₁ g₂ : ℝ), 0 < c → w < 1 → (∀ x, M.χ x = c) → (∀ x, M.ω₀ x = w) →
      (∀ x, M.g 1 x = g₁) → (∀ x, M.g 2 x = g₂) →
      (1 - w) / (1 - w * g₁) < δ → (1 - w) / (1 - w * g₂) < δ →
      ∀ (L A : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        (∀ n, ∃ I DI I0 IL, (⟨Lx, Ly, L n, hx, hy, hL n⟩ : Slab).IsSolution M 1 0 I DI I0 IL ∧
          A n = fluxDown Lx Ly I0) →
        ∀ Ainf, Tendsto A atTop (𝓝 Ainf) →
          |(1 - Ainf) / (4 / √3 * √((1 - w) / (1 - w * g₁))) - 1| ≤ η := by
  sorry

/-- For a fixed phase function `p ∈ L¹` the moments satisfy `g_ℓ < 1` for `ℓ ≥ 1`, so
`(1-ω₀)/(1-ω₀g_ℓ) → 0` as `ω₀ → 1⁻`. -/
theorem theorem2_part3_nondegenerate {X : Type*} [MeasurableSpace X] (M : Medium X) {l : ℕ}
    (hl : 1 ≤ l) (x : X) :
    |M.g l x| < 1 ∧
      Tendsto (fun w : ℝ => (1 - w) / (1 - w * M.g l x)) (𝓝[<] 1) (𝓝 0) := by
  sorry

end

section

variable (D : Shell) (M : Medium E3) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}

/-- `χ_*` is the plain spherical mean of `χ` when all odd moments are non-negative. -/
theorem shellChiStar_eq_mean (h : ∀ k x, 0 ≤ M.g (2 * k + 1) x) (r : ℝ) :
    shellChiStar M r = shellMean M.χ r := by
  sorry

/-- **Theorem 3 (1), void-safe escape lower bound,** in both printed forms. For every flat shell,
every bounded measurable medium, vacuum voids included, and every admissible solution with unit
isotropic emission at `r = Rin`, the returned fraction `A` satisfies
`1 - A ≥ (4/Rin²) ∫₀^Rin b db/(2 + τ_ray(b)) = ∫₀¹ 2 du/(2 + τ_ray(Rin √u))`. -/
theorem theorem3_part1 (hI : D.IsSolution M I DI Iin Iout) :
    4 / D.Rin ^ 2 * (∫ b in (0 : ℝ)..D.Rin, b / (2 + D.tauRay (shellChiStar M) b)) ≤
        1 - D.returned Iin ∧
      4 / D.Rin ^ 2 * (∫ b in (0 : ℝ)..D.Rin, b / (2 + D.tauRay (shellChiStar M) b)) =
        ∫ u in (0 : ℝ)..1, 2 / (2 + D.tauRay (shellChiStar M) (D.Rin * √u)) := by
  sorry

/-- **Theorem 3 (1), thin-shell limit.** Let the profiles be non-negative and integrable with the
same radial depth `τ`. If `Rin/Rout → 1`, the bound converges to `L(τ)`. -/
theorem theorem3_part1_thin {τ : ℝ} (D : ℕ → Shell) (χs : ℕ → ℝ → ℝ)
    (hχ : ∀ n r, 0 ≤ χs n r)
    (hint : ∀ n, IntervalIntegrable (χs n) volume (D n).Rin (D n).Rout)
    (hτ : ∀ n, ∫ r in (D n).Rin..(D n).Rout, χs n r = τ)
    (hthin : Tendsto (fun n => (D n).Rin / (D n).Rout) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, 2 / (2 + (D n).tauRay (χs n) ((D n).Rin * √u)))
      atTop (𝓝 (Lfun τ)) := by
  sorry

/-- **Theorem 3 (1), thin-shell limit for media.** Flat shells with bounded measurable media whose
profiles `χ_*(r)` have the same radial depth `τ`. If `Rin/Rout → 1`, the lower bound of part (1)
converges to `L(τ)`. -/
theorem theorem3_part1_thin_medium {τ : ℝ} (D : ℕ → Shell) (M : ℕ → Medium E3)
    (hτ : ∀ n, ∫ r in (D n).Rin..(D n).Rout, shellChiStar (M n) r = τ)
    (hthin : Tendsto (fun n => (D n).Rin / (D n).Rout) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1,
      2 / (2 + (D n).tauRay (shellChiStar (M n)) ((D n).Rin * √u))) atTop (𝓝 (Lfun τ)) := by
  sorry

/-- **Theorem 3 (1), `r⁻²` winds.** The slant depth in closed form for `0 < b < Rin`, and its limit
as `b → 0⁺`. -/
theorem theorem3_part1_wind (τr : ℝ) :
    (∀ b ∈ Ioo 0 D.Rin,
      D.tauRay (fun r => τr * (D.Rin * D.Rout / (D.Rout - D.Rin)) / r ^ 2) b =
        τr * (D.Rin * D.Rout / (D.Rout - D.Rin)) *
          ((Real.arcsin (b / D.Rin) - Real.arcsin (b / D.Rout)) / b)) ∧
      Tendsto (D.tauRay fun r => τr * (D.Rin * D.Rout / (D.Rout - D.Rin)) / r ^ 2)
        (𝓝[>] 0) (𝓝 τr) := by
  sorry

/-- **Theorem 3 (2), upper bound for conservative media.** For `ω₀ ≡ 1` and every admissible solution
in a flat shell with unit isotropic emission at `r = Rin`, the escaped fraction is `T = 1 - A`, and it
is at most `1` and at most `4/(2 + 2 (Rin/Rout)² + 3 Rin² ∫ χ_{tr,H}/r² dr)`. -/
theorem theorem3_part2 (hc : M.Conservative) (hI : D.IsSolution M I DI Iin Iout) :
    D.escaped Iout = 1 - D.returned Iin ∧
      D.escaped Iout ≤ min 1 (4 / (2 + 2 * (D.Rin / D.Rout) ^ 2 + 3 * D.Rin ^ 2 *
        ∫ r in D.Rin..D.Rout, shellHarmonic M.χtr r / r ^ 2)) := by
  sorry

/-- **Theorem 3 (3), the effective opacity is well defined.** For a conservative slab and a mean
column `Σ > 0` the equation `T = 4/(3 κ Σ + 4)` has exactly one solution `κ`. -/
theorem theorem3_part3_opacity_exists (S : Slab) (M : Medium SlabPos)
    (hc : M.Conservative) {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ}
    (hI : S.IsSolution M 1 0 I DI I0 IL) {column : ℝ} (hcol : 0 < column) :
    ∃! κ : ℝ, fluxUp S.Lx S.Ly IL = 4 / (3 * κ * column + 4) := by
  sorry

/-- **Theorem 3 (3), porous effective opacity of a planar slab.** The slab is conservative with
`τ_tr > 0`, and `ρ ≥ 0` is the integrable mass density with mean column `Σ > 0`. If `κ` is the
effective opacity defined by `T = 4/(3 κ Σ + 4)`, then `τ_tr^eff/Σ ≤ κ ≤ 4 (1 - L_*)/(3 Σ L_*) ≤
τ_tr/Σ + 1/(6 Σ)`. -/
theorem theorem3_part3 (S : Slab) (M : Medium SlabPos) (hc : M.Conservative)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : S.IsSolution M 1 0 I DI I0 IL)
    {ρ : SlabPos → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ S.posMeasure)
    (hcol : 0 < S.depth ρ) (hτ : 0 < S.tauTr M)
    {κ : ℝ} (hκ : fluxUp S.Lx S.Ly IL = 4 / (3 * κ * S.depth ρ + 4)) :
    S.tauEff M / S.depth ρ ≤ κ ∧
      κ ≤ 4 * (1 - Lstar (S.tauStar M) (S.tauTr M)) /
        (3 * S.depth ρ * Lstar (S.tauStar M) (S.tauTr M)) ∧
      4 * (1 - Lstar (S.tauStar M) (S.tauTr M)) /
          (3 * S.depth ρ * Lstar (S.tauStar M) (S.tauTr M)) ≤
        S.tauTr M / S.depth ρ + 1 / (6 * S.depth ρ) := by
  sorry

/-- **Theorem 3 (3), relative form.** Under the hypotheses of `theorem3_part3`, `κ/κ_tr` lies
between `τ_tr^eff/τ_tr` and `1 + 1/(6 τ_tr)`, with `κ_tr = τ_tr/Σ`. -/
theorem theorem3_part3_relative (S : Slab) (M : Medium SlabPos) (hc : M.Conservative)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : S.IsSolution M 1 0 I DI I0 IL)
    {ρ : SlabPos → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ S.posMeasure)
    (hcol : 0 < S.depth ρ) (hτ : 0 < S.tauTr M)
    {κ : ℝ} (hκ : fluxUp S.Lx S.Ly IL = 4 / (3 * κ * S.depth ρ + 4)) :
    S.tauEff M / S.tauTr M ≤ κ / (S.tauTr M / S.depth ρ) ∧
      κ / (S.tauTr M / S.depth ρ) ≤ 1 + 1 / (6 * S.tauTr M) := by
  sorry

end

section

/-- `L` is strictly convex and strictly decreasing on `[0, ∞)`. -/
theorem Lfun_convex : StrictConvexOn ℝ (Ici 0) Lfun ∧ StrictAntiOn Lfun (Ici 0) := by
  sorry

variable {D : Slab} (S : SpectralSlab D)

/-- **Theorem 4, measurability of `ν ↦ τ_tr^eff(ν)`,** and of the other depths, for a
frequency-dependent medium as in `SpectralSlab`: its three coefficients are jointly measurable in
frequency and position. -/
theorem theorem4_measurable :
    Measurable (fun ν => D.tauEff (S.M ν)) ∧ Measurable (fun ν => D.tau (S.M ν)) ∧
      Measurable (fun ν => D.tauTr (S.M ν)) ∧ Measurable (fun ν => D.tauStar (S.M ν)) ∧
      Measurable fun ν => D.tauH (S.M ν) := by
  sorry

/-- **Theorem 4 (1), lower half of the frequency-integrated sandwich.** For every frequency-dependent
slab as in `SpectralSlab` (coherent scattering, jointly measurable coefficients, a normalized
measurable weight `w ≥ 0`, admissible solutions for almost every frequency, measurable `T` and `A`),
`1 - A_bol` is at least the weighted integral of `L_*(τ_*(ν), τ_tr(ν))`. The integrand is
integrable. -/
theorem theorem4_part1_lower :
    IntegrableOn (fun ν => S.w ν * Lstar (D.tauStar (S.M ν)) (D.tauTr (S.M ν))) (Ioi 0) ∧
      ∫ ν in Ioi 0, S.w ν * Lstar (D.tauStar (S.M ν)) (D.tauTr (S.M ν)) ≤ 1 - S.Abol := by
  sorry

/-- **Theorem 4 (1), upper half.** For a frequency-dependent slab as in `SpectralSlab` that is
conservative for almost every frequency, `T_bol` is at most the weighted integral of
`4/(3 τ_tr^eff(ν) + 4)`. The integrand is integrable. -/
theorem theorem4_part1_upper (hc : ∀ᵐ ν ∂volume.restrict (Ioi 0), (S.M ν).Conservative) :
    IntegrableOn (fun ν => S.w ν * (4 / (3 * D.tauEff (S.M ν) + 4))) (Ioi 0) ∧
      S.Tbol ≤ ∫ ν in Ioi 0, S.w ν * (4 / (3 * D.tauEff (S.M ν) + 4)) := by
  sorry

/-- **Theorem 4 (2), Planck-type floors.** For every frequency-dependent slab as in `SpectralSlab`:
`1 - A_bol ≥ 4/(3 τ_{P,tr} + 9/2)`, and `1 - A_bol ≥ L(τ_P)` if the scattering is isotropic for almost
every frequency. The floors are `0` when the mean depth is infinite. -/
theorem theorem4_part2_planck :
    P1Top S.tauPtr ≤ 1 - S.Abol ∧
      ((∀ᵐ ν ∂volume.restrict (Ioi 0), (S.M ν).IsotropicScattering) → LfunTop S.tauP ≤ 1 - S.Abol) := by
  sorry

/-- **Theorem 4 (2), Rosseland-type ceiling.** For a frequency-dependent slab as in `SpectralSlab` that
is conservative for almost every frequency, `T_bol` is at most the weighted integral of
`4/(3 τ_{tr,H}(ν) + 4)`, which is at most `4/(3 τ_{R,H} + 4) ≤ 1`. For `τ_{R,H} > 0` this is at most
`4/(3 τ_{R,H})`. -/
theorem theorem4_part2_rosseland (hc : ∀ᵐ ν ∂volume.restrict (Ioi 0), (S.M ν).Conservative) :
    S.Tbol ≤ ∫ ν in Ioi 0, S.w ν * (4 / (3 * D.tauH (S.M ν) + 4)) ∧
      ∫ ν in Ioi 0, S.w ν * (4 / (3 * D.tauH (S.M ν) + 4)) ≤ 4 / (3 * S.tauRH.toReal + 4) ∧
      4 / (3 * S.tauRH.toReal + 4) ≤ 1 ∧
      (0 < S.tauRH.toReal → 4 / (3 * S.tauRH.toReal + 4) ≤ 4 / (3 * S.tauRH.toReal)) := by
  sorry

/-- **Theorem 4 (2), order of the means.** For every frequency-dependent slab as in `SpectralSlab`,
`τ_{R,H} < ∞` and `τ_{R,H} ≤ τ_{P,tr}`. -/
theorem theorem4_part2_order : S.tauRH < ⊤ ∧ S.tauRH ≤ S.tauPtr := by
  sorry

end

section

/-- The metric functions of the Schwarzschild shell with `Rin > 2M` are smooth on `[Rin, Rout]`. -/
theorem schwarzschild_smooth (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) :
    ContDiffOn ℝ (⊤ : ℕ∞) (D.schwarzschild m hin).N (Icc D.Rin D.Rout) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (D.schwarzschild m hin).B (Icc D.Rin D.Rout) := by
  sorry

/-- **Theorem 5 (1), Green's identity.** For every static spherically symmetric metric with
positive `C²` functions `N`, `B`, and all `f`, `g` in the curved transport space with their
derivatives and traces. With vanishing traces it says that the geodesic derivative is
skew-symmetric. -/
theorem theorem5_part1 (G : StaticMetric) {f Df g Dg : E3 × S2 → ℝ}
    {fin fout gin gout : S2 × S2 → ℝ} (hf : G.W2 f Df fin fout) (hg : G.W2 g Dg gin gout) :
    ∫ q, (f q * Dg q + g q * Df q) ∂G.phase =
      4 * Real.pi * G.bout ^ 2 * (∫ q, faceMu q * fout q * gout q ∂sphereFaceProb)
        - 4 * Real.pi * G.bin ^ 2 * ∫ q, faceMu q * fin q * gin q ∂sphereFaceProb := by
  sorry

/-- **Theorem 5 (1), even and odd functions.** The printed form with integrals over `μ > 0`, for an
even `f` and an odd `g` in the curved transport space. The measure `dΩ_x dΩ_loc/(4π)` is `4π` times
the product of the normalized measures. -/
theorem theorem5_part1_parity (G : StaticMetric) {f Df g Dg : E3 × S2 → ℝ}
    {fin fout gin gout : S2 × S2 → ℝ} (hf : G.W2 f Df fin fout) (hg : G.W2 g Dg gin gout)
    (hfe : parity f =ᵐ[G.phase] f) (hgo : parity g =ᵐ[G.phase] -g) :
    ∫ q, (f q * Dg q + g q * Df q) ∂G.phase =
      2 * (G.bout ^ 2 * (4 * Real.pi * ∫ q, max (faceMu q) 0 * (fout q * gout q) ∂sphereFaceProb)
        - G.bin ^ 2 * (4 * Real.pi * ∫ q, max (faceMu q) 0 * (fin q * gin q) ∂sphereFaceProb)) := by
  sorry

variable (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}

/-- `0 < b_esc ≤ b_in, b_out`, and the infimum is attained. -/
theorem besc_facts :
    0 < G.besc ∧ G.besc ≤ G.bin ∧ G.besc ≤ G.bout ∧ ∃ r ∈ Icc G.Rin G.Rout, G.b r = G.besc := by
  sorry

/-- **Theorem 5 (2), the lower bound on the light that does not return.** For every static
spherically symmetric metric with positive `C²` functions `N`, `B` on `[Rin, Rout]`, every bounded
measurable medium, vacuum voids included, and every admissible solution, the returned fraction `A`
satisfies `1 - A ≥ (b_esc/b_in)² ∫₀¹ 2 du/(2 + τ_GR(b_esc √u))`. -/
theorem theorem5_part2 (hI : G.IsSolution M I DI Iin Iout) :
    (G.besc / G.bin) ^ 2 *
        (∫ u in (0 : ℝ)..1, 2 / (2 + G.tauGR (shellChiStar M) (G.besc * √u))) ≤
      1 - G.returned Iin := by
  sorry

/-- **Theorem 5 (2), vacuum.** Without matter the bound is `(b_esc/b_in)²`. -/
theorem theorem5_part2_vacuum (hvac : ∀ x, M.χ x = 0) (hI : G.IsSolution M I DI Iin Iout) :
    (G.besc / G.bin) ^ 2 ≤ 1 - G.returned Iin := by
  sorry

/-- The vacuum bound is the flux-weighted fraction `sin² θ` of the escape cone with half-angle
`θ = arcsin (b_esc/b_in)`. -/
theorem escape_cone_fraction :
    (∫ t in Real.cos (Real.arcsin (G.besc / G.bin))..1, 2 * t) = (G.besc / G.bin) ^ 2 := by
  sorry

/-- The unweighted solid-angle fraction of a cone with half-angle `θ ∈ [0, π]` is `(1 - cos θ)/2`. -/
theorem cone_solid_angle (n : S2) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    sphereProb.real {Ω : S2 | Real.cos θ < ⟪(n : E3), (Ω : E3)⟫} = (1 - Real.cos θ) / 2 := by
  sorry

/-- **Theorem 5 (2), Schwarzschild.** The three cases of the escape impact parameter, for
`Rin > 2M`. -/
theorem schwarzschild_besc (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) :
    (D.Rout < 3 * m →
        (D.schwarzschild m hin).besc = (D.schwarzschild m hin).bout) ∧
      (D.Rin < 3 * m → 3 * m ≤ D.Rout → (D.schwarzschild m hin).besc = 3 * √3 * m) ∧
      (3 * m ≤ D.Rin → (D.schwarzschild m hin).besc = (D.schwarzschild m hin).bin) := by
  sorry

/-- **Theorem 5 (2), Synge's escape cone,** for `Rin > 2M`. For `2M < Rin < 3M ≤ Rout` the vacuum
fraction is `(27 M²/Rin²) (1 - 2M/Rin)`, for `Rin ≥ 3M` it is `1`, and for a shell inside the
photon sphere it is `(b_out/b_in)²`. -/
theorem schwarzschild_vacuum_fraction (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) :
    (D.Rin < 3 * m → 3 * m ≤ D.Rout →
        ((D.schwarzschild m hin).besc / (D.schwarzschild m hin).bin) ^ 2 =
          27 * m ^ 2 / D.Rin ^ 2 * (1 - 2 * m / D.Rin)) ∧
      (3 * m ≤ D.Rin →
        ((D.schwarzschild m hin).besc / (D.schwarzschild m hin).bin) ^ 2 = 1) ∧
      (D.Rout < 3 * m →
        ((D.schwarzschild m hin).besc / (D.schwarzschild m hin).bin) ^ 2 =
          ((D.schwarzschild m hin).bout / (D.schwarzschild m hin).bin) ^ 2) := by
  sorry

/-- **Theorem 5 (3), the diffusive upper bound.** For conservative scattering (`ω₀ ≡ 1`) and every
admissible solution, the escaped fraction is `T = 1 - A`, and it is at most `1` and at most
`4/(2 + 2 (b_in/b_out)² + 3 b_in² ∫ N² B χ_{tr,H}/r² dr)`. -/
theorem theorem5_part3 (hc : M.Conservative) (hI : G.IsSolution M I DI Iin Iout) :
    G.escaped Iout = 1 - G.returned Iin ∧ G.escaped Iout ≤ min 1 (G.diffusiveBound M) := by
  sorry

/-- In the Schwarzschild metric with `Rin > 2M`, `N² B = √(1 - 2M/r)` on the shell. -/
theorem schwarzschild_N_sq_B (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin) {r : ℝ}
    (hr : r ∈ Icc D.Rin D.Rout) :
    (D.schwarzschild m hin).N r ^ 2 * (D.schwarzschild m hin).B r = √(1 - 2 * m / r) := by
  sorry

/-- **Theorem 5 (4), phase-space ceiling,** as printed, for solutions with `0 ≤ I ≤ 1`. No passive
medium exceeds the vacuum escape fraction. -/
theorem theorem5_part4 (hI : G.IsSolution M I DI Iin Iout)
    (h01 : ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1) :
    G.escaped Iout ≤ (G.besc / G.bin) ^ 2 := by
  sorry

/-- **Interior positivity in the Schwarzschild metric** with `Rin > 2M`. For every
bounded measurable medium, every admissible solution with unit isotropic emission at `r = Rin` and
nothing incoming at `r = Rout` is non-negative almost everywhere. -/
theorem schwarzschild_positivity (D : Shell) {m : ℝ} (hin : 2 * m < D.Rin)
    (hI : (D.schwarzschild m hin).IsSolution M I DI Iin Iout) :
    ∀ᵐ q ∂(D.schwarzschild m hin).phase, 0 ≤ I q := by
  sorry

end

section

/-- **Theorem 5 (1), the derivative along null geodesics in angles.** At the position with the radius
`r` and the polar angles `θ`, `φ`, and at the direction with the cosine `μ` and the azimuth `α`, the
derivative `G.geodesicStream v` is the formula of the paper: `(μ/B) ∂_r + ((1 - μ²)/B) (1/r - N'/N) ∂_μ
+ (√(1 - μ²)/r) (cos α ∂_θ + (sin α/sin θ) ∂_φ - sin α cot θ ∂_α)`. The angles are regular for
`sin θ ≠ 0` and `|μ| < 1`. -/
theorem theorem5_operator_in_angles (G : StaticMetric) {v : E3 × E3 → ℝ} (hv : ContDiff ℝ 1 v)
    {r θ φ μ α : ℝ} (hr : r ∈ Ioo G.Rin G.Rout) (hθ : Real.sin θ ≠ 0) (hμ : |μ| < 1) {Ω : S2}
    (hΩ : (Ω : E3) = localDir θ φ μ α) :
    G.geodesicStream v (r • radialDir θ φ, Ω) =
      μ / G.B r * deriv (fun t => inAngles v t θ φ μ α) r
        + (1 - μ ^ 2) / G.B r * (1 / r - deriv G.N r / G.N r) *
            deriv (fun t => inAngles v r θ φ t α) μ
        + √(1 - μ ^ 2) / r * (Real.cos α * deriv (fun t => inAngles v r t φ μ α) θ
            + Real.sin α / Real.sin θ * deriv (fun t => inAngles v r θ t μ α) φ
            - Real.sin α * (Real.cos θ / Real.sin θ) *
                deriv (fun t => inAngles v r θ φ μ t) α) := by
  sorry

/-- **Theorem 5, the redshifted measure in the radius and the angles.** The position part of the
redshifted Liouville measure is `(B r²/N²) dr dΩ_x`, with the surface measure `dΩ_x`, which is `4π`
times the normalized measure `sphereProb`. The directions carry `dΩ/(4π)` by definition. -/
theorem theorem5_measure_in_shells (G : StaticMetric) {f : E3 → ℝ}
    (hf : Integrable f G.posMeasure) :
    ∫ x, f x ∂G.posMeasure =
      ∫ r in Ioo G.Rin G.Rout,
        G.B r * r ^ 2 / G.N r ^ 2 * (4 * Real.pi * ∫ n : S2, f (r • (n : E3)) ∂sphereProb) := by
  sorry

end

section

/-- **Existence in the slab.** For every bounded medium and constant incoming intensities in
`[0, 1]` there is an admissible solution, and it takes values in `[0, 1]`. -/
theorem slab_solution_exists (D : Slab) (M : Medium SlabPos) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ I DI I0 IL, D.IsSolution M a b I DI I0 IL ∧ ∀ᵐ q ∂D.phase, I q ∈ Icc (0 : ℝ) 1 := by
  sorry

/-- **Uniqueness in the slab.** Two admissible solutions with the same constant incoming
intensities agree almost everywhere. -/
theorem slab_solution_unique (D : Slab) (M : Medium SlabPos) {a b : ℝ}
    {I DI J DJ : SlabPos × S2 → ℝ} {I0 IL J0 JL : (ℝ × ℝ) × S2 → ℝ}
    (hI : D.IsSolution M a b I DI I0 IL) (hJ : D.IsSolution M a b J DJ J0 JL) :
    I =ᵐ[D.phase] J := by
  sorry

/-- **Maximum principle in the slab.** Every admissible solution with constant incoming intensities in
`[0, 1]` has values in `[0, 1]`. -/
theorem slab_maximum_principle (D : Slab) (M : Medium SlabPos) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hI : D.IsSolution M a b I DI I0 IL) :
    ∀ᵐ q ∂D.phase, I q ∈ Icc (0 : ℝ) 1 := by
  sorry

/-- **Positivity in the slab for arbitrary non-negative incoming data.** Interior and outgoing
traces are non-negative, vacuum voids and conservative regions included. -/
theorem slab_positivity_of_nonneg_data (D : Slab) (M : Medium SlabPos)
    {I DI : SlabPos × S2 → ℝ} {I0 IL : (ℝ × ℝ) × S2 → ℝ} (hW : D.W2 I DI I0 IL)
    (heq : ∀ᵐ q ∂D.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q)
    (h0 : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 < mu q.2 → 0 ≤ I0 q)
    (hL : ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), mu q.2 < 0 → 0 ≤ IL q) :
    (∀ᵐ q ∂D.phase, 0 ≤ I q) ∧
      (∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 ≤ I0 q) ∧
      ∀ᵐ q ∂((cellProb D.Lx D.Ly).prod sphereProb), 0 ≤ IL q := by
  sorry

/-- The pair of hemispherical problems of Theorem 2 has a solution for every bounded medium. -/
theorem slabPair_nonempty (D : Slab) (M : Medium SlabPos) : Nonempty (SlabPair D M) := by
  sorry

/-- The frequency-dependent problem of Theorem 4 has a solution when the medium is the same at all
frequencies, for every measurable weight `w ≥ 0` with integral one over `(0, ∞)`. -/
theorem spectralSlab_exists (D : Slab) (M : Medium SlabPos) {w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ ν, 0 ≤ w ν) (hw1 : ∫ ν in Ioi 0, w ν = 1) :
    ∃ S : SpectralSlab D, S.w = w ∧ ∀ ν, S.M ν = M := by
  sorry

/-- **Existence in the half-space,** when the absorption coefficient is at least `κ > 0`
everywhere. This covers all homogeneous atmospheres with `χ > 0` and `ω₀ < 1`. -/
theorem halfSpace_solution_exists {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly) (M : Medium SlabPos)
    {κ : ℝ} (hκ : 0 < κ) (hM : ∀ x, κ ≤ M.χa x) : ∃ I DI I0, IsHalfSolution Lx Ly M I DI I0 := by
  sorry

/-- **Existence in the curved shell.** For every bounded medium and every static spherically
symmetric metric there is an admissible solution with values in `[0, 1]`, also when null geodesics
are trapped. So the passive solutions of Theorem 5 (4) exist. -/
theorem shell_solution_exists (G : StaticMetric) (M : Medium E3) :
    ∃ I DI Iin Iout, G.IsSolution M I DI Iin Iout ∧
      ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1 := by
  sorry

/-- **Existence in the flat shell.** For every flat shell and every bounded medium there is an
admissible solution with values in `[0, 1]`. -/
theorem flatShell_solution_exists (D : Shell) (M : Medium E3) :
    ∃ I DI Iin Iout, D.IsSolution M I DI Iin Iout ∧
      ∀ᵐ q ∂D.phase, 0 ≤ I q ∧ I q ≤ 1 := by
  sorry

/-- **Uniqueness in the flat shell.** Two admissible solutions agree almost everywhere. -/
theorem flatShell_solution_unique (D : Shell) (M : Medium E3) {I DI J DJ : E3 × S2 → ℝ}
    {Iin Iout Jin Jout : S2 × S2 → ℝ} (hI : D.IsSolution M I DI Iin Iout)
    (hJ : D.IsSolution M J DJ Jin Jout) : I =ᵐ[D.phase] J := by
  sorry

/-- **The returned and the escaped fraction of a curved shell do not depend on the solution.** This
also holds when null geodesics are trapped. -/
theorem shell_fractions_unique (G : StaticMetric) (M : Medium E3) {I DI J DJ : E3 × S2 → ℝ}
    {Iin Iout Jin Jout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout)
    (hJ : G.IsSolution M J DJ Jin Jout) :
    G.returned Iin = G.returned Jin ∧ G.escaped Iout = G.escaped Jout := by
  sorry

/-- **Theorem 5 (4), the phase-space ceiling.** For every static spherically symmetric metric with
positive `C²` functions `N`, `B` on `[Rin, Rout]`, every bounded measurable medium and every
admissible solution, the escaped fraction is at most the vacuum value `(b_esc/b_in)²`. The paper
assumes `0 ≤ I ≤ 1`. This is not needed: there is always a solution with that property, and it has
the same escaped fraction. -/
theorem theorem5_part4_unconditional (G : StaticMetric) (M : Medium E3) {I DI : E3 × S2 → ℝ}
    {Iin Iout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout) :
    G.escaped Iout ≤ (G.besc / G.bin) ^ 2 := by
  sorry

/-- **Theorem 5 (4), vacuum equality.** For every static spherically symmetric metric and `χ ≡ 0`,
the escaped fraction of every admissible solution is `(b_esc/b_in)²`. -/
theorem theorem5_part4_vacuum_unconditional (G : StaticMetric) (M : Medium E3)
    (hvac : ∀ x, M.χ x = 0) {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ}
    (hI : G.IsSolution M I DI Iin Iout) : G.escaped Iout = (G.besc / G.bin) ^ 2 := by
  sorry

/-- **Theorem 5 (4), combined ceiling.** For every static spherically symmetric metric,
conservative scattering and every admissible solution, the escaped fraction is at most the minimum
of the vacuum value `(b_esc/b_in)²` and the diffusive bound of part (3). -/
theorem theorem5_combined_unconditional (G : StaticMetric) (M : Medium E3) (hc : M.Conservative)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout) :
    G.escaped Iout ≤ min ((G.besc / G.bin) ^ 2) (G.diffusiveBound M) := by
  sorry

end

section

/-- **Outgoing traces for arbitrary non-negative incoming data** are non-negative in every static
spherically symmetric metric, trapped null geodesics or not. -/
theorem shell_outgoing_nonneg_of_nonneg_data (G : StaticMetric) (M : Medium E3)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hW : G.W2 I DI Iin Iout)
    (heq : ∀ᵐ q ∂G.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q)
    (h0 : ∀ᵐ q ∂sphereFaceProb, 0 < faceMu q → 0 ≤ Iin q)
    (hL : ∀ᵐ q ∂sphereFaceProb, faceMu q < 0 → 0 ≤ Iout q) :
    (∀ᵐ q ∂sphereFaceProb, 0 ≤ Iin q) ∧ ∀ᵐ q ∂sphereFaceProb, 0 ≤ Iout q := by
  sorry

/-- **Interior positivity for arbitrary non-negative incoming data** in a non-trapping metric. -/
theorem nonTrapping_positivity (G : StaticMetric) (hG : G.NonTrapping) (M : Medium E3)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hW : G.W2 I DI Iin Iout)
    (heq : ∀ᵐ q ∂G.phase, DI q + M.χ q.1 * I q = M.χs q.1 * M.scatter I q)
    (h0 : ∀ᵐ q ∂sphereFaceProb, 0 < faceMu q → 0 ≤ Iin q)
    (hL : ∀ᵐ q ∂sphereFaceProb, faceMu q < 0 → 0 ≤ Iout q) :
    ∀ᵐ q ∂G.phase, 0 ≤ I q := by
  sorry

/-- **Maximum principle** in a non-trapping metric, for example the Schwarzschild metric with
`Rin > 2M`: every admissible solution with unit emission has values in `[0, 1]`. -/
theorem nonTrapping_maximum_principle (G : StaticMetric) (hG : G.NonTrapping) (M : Medium E3)
    {I DI : E3 × S2 → ℝ} {Iin Iout : S2 × S2 → ℝ} (hI : G.IsSolution M I DI Iin Iout) :
    ∀ᵐ q ∂G.phase, 0 ≤ I q ∧ I q ≤ 1 := by
  sorry

/-- **Uniqueness** in a non-trapping metric: two admissible solutions agree almost everywhere. -/
theorem nonTrapping_solution_unique (G : StaticMetric) (hG : G.NonTrapping) (M : Medium E3)
    {I DI J DJ : E3 × S2 → ℝ} {Iin Iout Jin Jout : S2 × S2 → ℝ}
    (hI : G.IsSolution M I DI Iin Iout) (hJ : G.IsSolution M J DJ Jin Jout) : I =ᵐ[G.phase] J := by
  sorry

end

end RadiativeBounds
