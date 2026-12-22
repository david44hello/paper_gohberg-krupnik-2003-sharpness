# When is the Gohberg–Krupnik (1992) lower bound for aI + bH sharp?

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Preprint

- **Short edition (latest version):** https://doi.org/10.5281/zenodo.23732817
- **Short edition (`v5`):** https://doi.org/10.5281/zenodo.25533893
- **Permanent record:** https://mathpreprints.org/WUARX.KVABQ
- **Expanded version (with further results), v5:** https://doi.org/10.5281/zenodo.25542782 · https://mathpreprints.org/FKHDJ.VNSLF
- **Timestamp proofs:** [https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/main/timestamps](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/main/timestamps)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/v3.90/lean (checked with `lake comparator` using `nanoda` 0.4.32). 306 of 347 checked statements are proved unconditionally (including Lemmas 3.1, 4.1, and 5.5–5.11, and the “if” part of Theorem 2.2 for a given bounded projection P₊, and single proof steps stated from earlier steps of this paper), and 41 (including Theorems 1.1, 3.2, 4.4, 5.1, 5.2, and 5.3, and the “only if” part of Theorem 2.2) are proved using 2 explicitly declared cited axioms (the Hollenbeck–Verbitsky norm of the circle projection, and the minorant direction of Cole's theorem in the form of Theorem 2.1 of Hollenbeck, Kalton, and Verbitsky, not formalized in Lean) and nine interval checks of Appendix B passed as theorem inputs (for Theorems 1.1(c),(d), 5.2, and 5.3, Lemma 4.6(a), and Propositions 4.3, 4.7, and 5.14, computed by the archived programs of this paper, not formalized in Lean). Of these 41 statements, one only restates a cited axiom, and one takes the equivalence in Theorem 2.2 as its input. Lean states the test Re(ab̄) = 0 in its equivalent form, α = 0 or β/α real. Outside the 347 statements, the existence of the real-line operator in Lemma 1.2 uses the Hollenbeck–Verbitsky bound on the real line (Theorem 3.1), not formalized in Lean.

## Repository Contents

- [`paper/gohberg_krupnik_sharpness_short_v5.pdf`](paper/gohberg_krupnik_sharpness_short_v5.pdf) and [`paper/gohberg_krupnik_sharpness_short_v5.tex`](paper/gohberg_krupnik_sharpness_short_v5.tex) (with 16 companion `.tex` input files in `paper/`) — Short edition (`v5`, 24 pages).
- `paper/expanded/` — Expanded version (v5, 27 pages): `gohberg_krupnik_sharpness_miscellanea_v5.pdf` and its LaTeX source `gohberg_krupnik_sharpness_miscellanea_v5.tex`. The Lean statements cover its Sections 1–5, not Section 6.
- [`lean/`](lean/) — Lean 4 formalization on `main` (existing tags `v3.40`, `v3.70`, and `v3.90` preserved untouched; short edition `v5` cites proof tag `v3.90`).
- [`interval/`](interval/) — interval calculations verifying the nine Appendix B numerical inequalities.
- [`FILE_MANIFEST.json`](FILE_MANIFEST.json) — SHA-256 inventory of non-`lean/` files excluding `.github/`, `SHA256SUMS`, `timestamps/`, and itself.
- [`SHA256SUMS`](SHA256SUMS) — Root SHA-256 checksums of all tracked release files on this commit (excluding `timestamps/`).
- [`timestamps/`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/main/timestamps) — cryptographic timestamp proofs (`RFC 3161` + `OpenTimestamps`).

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Repository code and Lean 4 formalization on current `main`:** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). The cited `v3.90` proof tag and the frozen `supporting_calculations_r4.zip` retain their original rights notices, as explained in [`LICENSE_CHANGE.md`](LICENSE_CHANGE.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4.11`** — [`timestamps/v4.11/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/blob/main/timestamps/v4.11/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4.11/SHA256SUMS.txt`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/blob/main/timestamps/v4.11/SHA256SUMS.txt) (315 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 00:45:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980999** (`2026-12-21 01:15:04 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:09:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`expanded-v5`** — [`timestamps/expanded-v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/blob/main/timestamps/expanded-v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/blob/main/timestamps/expanded-v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
