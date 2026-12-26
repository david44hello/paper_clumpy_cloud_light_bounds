# No Cloud, However Clumpy, Can Reflect More Diffuse Light Than Its Average Optical Depth Allows

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/GFTHW.LSSNX  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25648887  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25648886

## Abstract

How much light passes through a cloud, a stellar wind or an accretion flow that is clumpy and full of holes? For the steady three-dimensional radiative transfer equation, closed-form answers at every optical depth were largely confined to uniform plane layers. We prove explicit bounds for arbitrary bounded measurable media with coherent scattering, under isotropic illumination of one face or of the inner boundary, for every admissible weak solution. (1) If scattering is conservative and isotropic, a horizontally periodic slab of mean optical depth τ̄ transmits at least the fraction L(τ̄) = 1 − τ̄ + (1/2)τ̄² ln(1 + 2/τ̄) of the light and reflects at most 1 − L(τ̄), even if vacuum channels run through it. This floor has the thin and thick limits of the uniform slab, and numerically it lies within 1% of the uniform transmittance for 0.01 ≤ τ̄ ≤ 100. We extend the ceiling on reflection to all rotationally invariant phase functions and any absorption, and add a diffusion ceiling on the transmittance of conservative media. (2) With absorption, the absorptance averaged over both faces is at most 1 − exp(−2τ̄_a), where τ̄_a is the mean absorption optical depth, and for half-spaces with uniformly positive layerwise harmonic mean opacities we bound the Bond albedo from both sides. (3) For clumpy spherical shells we bound from below the fraction of light that does not return to the source. (4) For opacities that depend on frequency, a Planck-type mean depth gives the floor L(τ_P) for isotropic scattering, and a Rosseland-type mean depth gives the ceiling 4/(3τ_{R,H} + 4) for conservative media. (5) In static spherically symmetric spacetimes the lower bound holds along the curved light rays, and no passive medium lets a larger fraction of light escape than vacuum does. The proofs use trial fields that are constant along light rays, so the lower bounds in (1), (3), (4) and (5) never divide by the opacity. Monte Carlo and deterministic calculations agree with the bounds in all 58 test cases. In two control cases with an oblique beam, a narrow cloud wall transmits less than L(τ̄) and a thicker cloud bank transmits more, so the floor does not extend to collimated light.

## Contents

- `paper/clumpy_cloud_light_bounds_v1.pdf`: the paper (v1, 38 pages).
- `paper/clumpy_cloud_light_bounds_v1.tex`: its LaTeX source.
- `paper/fig1_slab_anisotropy_voids.pdf, paper/fig2_bond_albedo_planets.pdf, paper/fig3_spherical_nongray.pdf, paper/fig4_schwarzschild_gr_control.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 06:20:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981652** (`2026-12-26 06:31:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
