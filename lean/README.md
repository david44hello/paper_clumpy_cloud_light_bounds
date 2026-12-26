<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the library compiles, and Lean's kernel checks every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the 112 compared theorems that are proved are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_clumpy_cloud_light_bounds/
<!-- LIVE-LINKS-END -->

# No Cloud, However Clumpy, Can Reflect More Diffuse Light Than Its Average Optical Depth Allows: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_clumpy_cloud_light_bounds).

Theorem numbers as in version 1 of the paper.

## What is proved

The bounds, identities and limits of Lemma 1 and of all parts of Theorems 1 to 5 are proved, for every admissible weak solution as in the paper. The exceptions stand in the sections "What is assumed" and "What is not in Lean". [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) names 112 Lean theorems: 100 for claims of the paper and the facts behind its definitions, and 12 for further results. Its last 17 rows name what is not in Lean.

1. **Lemma 1.** The dissipation identity, the dual lower bound and the primal upper bound for slabs with vacuum voids.
2. **Theorem 1 (slabs).** The lower bounds for `1 - A` with an arbitrary phase function, `T ≥ L(τ)` and `A ≤ 1 - L(τ)` for conservative isotropic scattering, the diffusion upper bound for conservative media, the expansion of `L_*` for thin media with `τ_* = τ` and for thick media, the slope of `T` for thin uniform conservative slabs with the phase function `1 + 3 g₁ μ`, isotropic scattering or `1 + a P₃` (`0 < a ≤ 1`), the diffusion law for thick conservative slabs with horizontally uniform `χ_tr`, and two examples of vacuum inclusions with a positive homogenized resistance, for a transport extinction bounded below by a positive constant outside them: horizontally periodic inclusions at least a distance `δ > 0` apart (all periodic copies of one inclusion count as one), each at least `δ` away from one of the two faces, and the octants `(0, 1/2)³` and `(1/2, 1)³` of the unit slab, which touch only at isolated points.
3. **Theorem 2 (absorption).** Reciprocity, the ceiling `1 - exp(-2 τ_a)` for the absorptance averaged over both sides, Kirchhoff's law for an isothermal slab, the diffusive ceiling under bounds on the layer means, which exclude vacuum, the antisymmetric and the separate bounds, the two-sided bound for the Bond albedo of a half-space under bounds on its layer means, which exclude vacuum, its zero floor and the transmittance `T = 0` without them, `T → 0` for slabs of growing thickness under the layer bounds, and the asymptotic law for homogeneous half-spaces.
4. **Theorem 3 (spherical shells).** The lower bound along rays with its thin-shell limit and the closed form for inverse-square winds, the upper bound for conservative media, and the bracket for the effective opacity of a porous conservative slab with `τ_tr > 0`.
5. **Theorem 4 (frequency-dependent slabs).** The lower half of the frequency-integrated bounds, the upper half for conservative media, the measurability of the homogenized resistance in the frequency, the Planck-type floors (`L(τ_P)` for isotropic scattering), and the Rosseland-type ceiling for conservative media.
6. **Theorem 5 (static spherically symmetric spacetimes with positive `C²` metric functions).** The derivative along null geodesics in regular angular coordinates, the position part of the redshifted measure in radius and solid angle, Green's identity, for `C¹` functions and for every two functions of the curved transport space, the lower bound along null geodesics, the vacuum fraction `(b_esc/b_in)²` with its three Schwarzschild cases, which is the flux-weighted fraction of a cone with half-angle `arcsin(b_esc/b_in)`, the diffusive upper bound for conservative scattering, and the vacuum ceiling for the escaped fraction.

## Conventions

1. **Geometry and illumination.** Slabs and half-spaces are periodic in the two horizontal directions. For a slab, `T` and `A` belong to the incoming intensities `1` at `z = 0` and `0` at `z = L`. The two problems of Theorem 2 have the incoming intensities `(1, 0)` and `(0, 1)`. A half-space has the incoming intensity `1` at `z = 0`. In shells the inner sphere emits the intensity `1`, and nothing comes in from outside. Where no other data are named, an admissible solution is a solution of these problems.
2. **Fluxes.** In slabs `T` and `A`, and in half-spaces `A`, are fluxes divided by `π`. `T = 0` in a half-space means that the upward flux through the section `z = H` tends to `0` as `H → ∞`. In shells they are total fluxes divided by the one that the inner sphere emits, in curved shells with the weight `r²/N(r)²`.
3. **Depths.** `τ`, `τ_a` and `τ_tr` are horizontal averages of vertical columns. The homogenized resistance is the inverse of the infimum of the energy `∫ abs(∇u)²/χ_tr` per unit horizontal area, for `H¹` potentials `u` of finite energy that are `0` at `z = 0`, `1` at `z = L` and whose gradient vanishes where `χ_tr = 0`. It is `0` if there is no such potential.
4. **Limits.** `L(0) = 1`. The Planck-type floors are lower bounds for `1 - A_bol`, and they are `0` when the mean depth is infinite.
5. **Almost everywhere.** Positivity and bounds of intensities and traces hold almost everywhere.

## What is assumed

No result of the literature is assumed, and no axiom is added. Every theorem depends only on Lean's axioms `propext`, `Classical.choice` and `Quot.sound`. The hypotheses of the bounds are those of the paper: a bounded measurable medium, an admissible solution, and the conditions that each part names.

Weak derivatives and boundary traces are defined by testing with functions that are `C¹` up to the boundary (horizontally periodic in slabs and half-spaces, and in half-spaces also zero at large heights). Here `C¹` up to the boundary means the restriction of a `C¹` function on the whole space. Lean proves that these functions lie in the transport spaces, with their ordinary derivatives and boundary values, and that Green's identity holds for every two functions of a transport space. The compared statement of the last point is the one for curved shells, `theorem5_part1`.

Lean needs less than the paper at these places:

1. Theorem 5 (4) is printed for solutions with `0 ≤ I ≤ 1`. Lean proves it for every admissible solution.
2. The exponential ceiling in Theorem 2 (1) and the diffusive ceiling in Theorem 2 (2) are printed for non-negative symmetric solutions. Lean proves them for every pair of solutions of the two problems, because the condition always holds.

Lean says some things more exactly than the paper:

1. Kirchhoff's law is proved for a source `B ≥ 0`, and the ratio of the emission ceiling to `2 π B τ_a` for `B > 0`.
2. Theorem 2 (3) says that the bounds on the layer means automatically give `χ_{2,H} ≥ χ_{a,H}`. This holds for the harmonic means themselves. The constants are only lower bounds of these means, so one can always choose them like that. Lean proves it in this form.

The paper assumes that an admissible solution exists. The library also proves that there is one, for the illuminations above: for every bounded medium in slabs, flat shells and curved shells, and in half-spaces if the absorption coefficient is bounded below by a positive constant. For Theorem 4 it is proved with a medium that is the same at all frequencies.

## What is compared

`RegistryChallenge.lean` states all 112 theorems of `CLAIM_MAP.tsv`, with every definition that they need. It is the one file with open proofs. Comparator checks that the library proves exactly these statements.

## What is not in Lean

1. Theorem 1: that `τ_tr^eff > 0` for vacuum blocks that touch only at isolated points, in general. It is proved for the two octants. Theorem 2 (1): the remark on the mean chord length `2L`.
2. Theorem 2 (3): the comparison with Chandrasekhar's H-function. The asymptotic law for homogeneous half-spaces is proved.
3. Theorem 4: the Planck and Rosseland weights, which are named as examples. The theorem is proved for every measurable non-negative weight with integral one over the positive frequencies.
4. Theorem 5: Lean starts from the transfer equation at fixed photon energy, with the derivative along null geodesics and the redshifted measure given by explicit formulas in the position `x` and the direction `Ω` of the static frame. Lean proves that the derivative is the formula of the paper where the angles are regular, and that the position part of the measure is `(B r²/N²) dr dΩ_x`. It does not derive them from the metric. Part (2): that exactly the null geodesics in the cone with half-angle `arcsin(b_esc/b_in)` escape, and the comparison with Synge's angle.
5. Section 2: the remarks that `g_ℓ → 0`, that the spherical harmonics are the eigenspaces of scattering and that the square roots of the collision operators multiply each of them by the root of its eigenvalue, and that solutions with negative values can exist on trapped null geodesics. Also that the condition on `r/N(r)` that Lean calls non-trapping says the same as the paper's, that almost every null geodesic reaches the boundary. Of the compared theorems only interior positivity, the maximum principle and uniqueness in such metrics use it. Theorem 5 does not.
6. Remarks outside the theorems: slabs with open channels (Section 1), the bound `exp(-τ/cos θ₀)` for an oblique beam (Section 10), and the two bounds from the energy of the octant potential (appendix).
7. Three side results inside proofs: the thin-slab slope for general higher odd moments, the particular rate `2/√(3 L χ_tr,H)` at which `T` tends to 0 for slabs of growing thickness `L` (the library proves another explicit rate), and the comparison with the Milne constant.
8. All numerical computations, tables, figures and observations, and the control cases with an oblique beam.

Lean proves the statements. It does not always follow the steps of the printed proofs.

[`WHAT_TO_READ.md`](WHAT_TO_READ.md) explains the definitions and the structure of the proofs.

## How to verify

Install [`elan`](https://github.com/leanprover/elan). It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 112 distinct declarations across 112 mapped rows (17 unmapped).
PASS Build, source scan and mapped declaration audit.
```

The script checks the axioms of all 112 theorems and prints this summary. `lake env lean PrintAxioms.lean` prints the single reports. The 17 unmapped rows are the claims that are not in Lean.

12 files come from the public library Tau Ceti, see [`THIRD_PARTY.md`](THIRD_PARTY.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE` in the top folder.
