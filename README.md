# The Front Inequality Holds in Hyperbolic Space, Fails in Variable Curvature from Dimension Four

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/CZFLK.SFFDX  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25857464  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25856157

## Abstract

In Part I, let S be a closed convex hypersurface in a negatively curved Hadamard manifold of dimension n = d + 1 whose inward unit normals each have d focal times, all reached inside S. We study the integral of a density built from the angular speeds of the front at its focal points, each evaluated at its own focal time. In dimensions two and three this integral is at most the volume of the unit sphere S^d by Gauss–Bonnet and a theorem of D'Ambrosio, and the same sharp bound in every negatively curved space would imply the Burns–Katok conjecture on marked length spectra. We prove the bound in hyperbolic space of every dimension n ≥ 4—where for any closed connected smooth hypersurface with principal curvatures greater than one it follows from a stronger Blaschke–Santaló type product bound on its forward and backward visual volumes via a theorem of Guan, Viaclovsky, and Wang on the Schouten tensor—and show that from dimension four on it is false in variable negative curvature, including on universal covers of closed negatively curved manifolds and, in dimension four, for reversal-symmetric fronts. For small fronts the bound holds to second order in every negatively curved metric, and near flat space an exact first-variation formula proves it to first order when the negative of the linearized curvature is formed from convex Hessians and for pointwise 2-pinching in dimension four while yielding the counterexamples via circle-symmetric fronts. In an independent Part II, we show that along smooth deformations of a closed Finsler manifold preserving its geodesic flow up to strict contact conjugacy, the first variation of the Busemann volume is −2n times the integral of Shen's S-curvature against the generator with positive weight, so under a dense orbit the critical points (and metrics of constant S-curvature) are precisely the Riemannian metrics, and any reversible Finsler metric on a closed manifold whose Anosov geodesic flow is time-conjugate to the Anosov geodesic flow of a closed Riemannian manifold has Busemann volume at least the Riemannian volume, with equality only if it is Riemannian. Neither part proves or disproves the unrestricted Burns–Katok conjecture in dimensions four and above.

## Contents

- `paper/convex_fronts_hyperbolic_space_v2.pdf`: the paper (v2, 20 pages).
- `paper/convex_fronts_hyperbolic_space_v2.tex`: its LaTeX source.
- `lean/`: Lean 4 proofs and verification instructions (see [lean/README.md](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_convex_fronts_hyperbolic_space/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_convex_fronts_hyperbolic_space/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 02:20:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982559** (`2027-01-01 02:31:52 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_convex_fronts_hyperbolic_space/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_convex_fronts_hyperbolic_space/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 03:50:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982568** (`2027-01-01 03:56:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
