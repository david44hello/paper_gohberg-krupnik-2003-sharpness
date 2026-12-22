# Cryptographic Timestamp Proof — paper_gohberg-krupnik-2003-sharpness (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_gohberg-krupnik-2003-sharpness (v5)`
- **Proof Package Generated:** `2026-12-22 16:09:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `63d4e5a88267d6f6a1ca68676d144ed522036290bf23a58029472a3d8dc31e6f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 16:09:21 UTC** (signed by DigiCert, serial `0x4B1EF869100FD2A1B378B77C78617958`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `gohberg_krupnik_sharpness_short_v5.pdf` | 760,349 | `3c52870ae2d7b83bf2e93d8ef24db39d908c595f0f03eeb7386ae80cff18a9c8` |
| `gohberg_krupnik_sharpness_short_v5.tex` | 32,770 | `ad2bc8af91e557e8def99cb00c87d155e768b291c33dd1d20b7553e504251c54` |
| `gohberg_krupnik_sharpness_short_v5_source.zip` | 68,979 | `4ac271a2509d69735ab6687eb8ab82e2fbfff665b341d67d6602cec8118ac6f3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `63d4e5a88267d6f6a1ca68676d144ed522036290bf23a58029472a3d8dc31e6f`) at **`2026-12-22 16:09:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `gohberg_krupnik_sharpness_short_v5.pdf.tsr` certifies `gohberg_krupnik_sharpness_short_v5.pdf` (SHA-256 `3c52870ae2d7b83bf2e93d8ef24db39d908c595f0f03eeb7386ae80cff18a9c8`) at **`2026-12-22 16:09:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `63d4e5a88267d6f6a1ca68676d144ed522036290bf23a58029472a3d8dc31e6f`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `gohberg_krupnik_sharpness_short_v5.pdf.ots` certifies `gohberg_krupnik_sharpness_short_v5.pdf` (SHA-256 `3c52870ae2d7b83bf2e93d8ef24db39d908c595f0f03eeb7386ae80cff18a9c8`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25533893
- **GitHub:** https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25533893`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_gohberg-krupnik-2003-sharpness (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `gohberg_krupnik_sharpness_short_v5.pdf` and `gohberg_krupnik_sharpness_short_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
