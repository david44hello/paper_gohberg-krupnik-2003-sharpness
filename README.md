# When is the Gohberg–Krupnik (1992) lower bound for aI + bH sharp?

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Preprint

- **Short edition (`v4.11`, 24 pages, latest concept):** https://doi.org/10.5281/zenodo.23732817
- **Short edition (`v4.11`):** https://doi.org/10.5281/zenodo.25467181
- **Expanded companion (with further results):** https://doi.org/10.5281/zenodo.23732847
- **Timestamp proofs:** [https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/main/timestamps](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/main/timestamps)

## Lean 4 Verification

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda` 0.4.32 (347 selected statements on tag `v3.90`):

- **Lean 4 source (`v3.90`):** [`lean/`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/v3.90/lean)
- **Classification in projection coordinates:** uses the Hollenbeck–Verbitsky norm of the circle projection, the minorant direction of Cole's theorem (Hollenbeck–Kalton–Verbitsky, Theorem 2.1), and nine interval checks from Appendix B. The coefficient test is the equivalent projection-ratio criterion.
- **Separate real-line existence link:** existence of the real-line operator in Lemma 1.2 separately uses the Hollenbeck–Verbitsky bound on the real line (Theorem 3.1).
- **Numerical plots:** illustrative only.

## Repository Contents

- [`paper/gohberg_krupnik_sharpness_short_v4.11.pdf`](paper/gohberg_krupnik_sharpness_short_v4.11.pdf) and [`paper/gohberg_krupnik_sharpness_short_v4.11.tex`](paper/gohberg_krupnik_sharpness_short_v4.11.tex) (with 16 companion `.tex` input files in `paper/`) — Short edition (`v4.11`, 24 pages).
- [`lean/`](lean/) — Lean 4 formalization on `main` (existing tags `v3.40`, `v3.70`, and `v3.90` preserved untouched; short edition `v4.11` cites proof tag `v3.90`).
- [`interval/`](interval/) — interval calculations verifying the nine Appendix B numerical inequalities.
- [`illustration/`](illustration/) — single program (`lambda_one.py`) and output for the numerical value in Figure 1 and the lower curve of Figure 2 (Figure 3 is in the paper source).
- [`FILE_MANIFEST.json`](FILE_MANIFEST.json) — SHA-256 inventory of non-`lean/` files excluding `.github/`, `SHA256SUMS`, `timestamps/`, and itself.
- [`SHA256SUMS`](SHA256SUMS) — Root SHA-256 checksums of all tracked release files on this commit (excluding `timestamps/`).
- [`timestamps/`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/main/timestamps) — cryptographic timestamp proofs (`RFC 3161` + `OpenTimestamps`).

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Repository code and Lean 4 formalization on current `main`:** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). The cited `v3.90` proof tag and the frozen `supporting_calculations_r4.zip` retain their original rights notices, as explained in [`LICENSE_CHANGE.md`](LICENSE_CHANGE.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4.11`** — [`timestamps/v4.11/TIMESTAMP_PROOF.md`](timestamps/v4.11/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4.11/SHA256SUMS.txt`](timestamps/v4.11/SHA256SUMS.txt) (315 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 00:45:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980999** (`2026-12-21 01:15:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
