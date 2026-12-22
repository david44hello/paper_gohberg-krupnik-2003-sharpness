# Cryptographic Timestamp Proof — paper_gohberg-krupnik-2003-sharpness (expanded-v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_gohberg-krupnik-2003-sharpness (expanded-v5)`
- **Proof Package Generated:** `2026-12-22 20:50:02 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ee5f133e367377a16376fd947b7c4a2608e01ae7e83cbfeb0fd71ec743ba7ca0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:50:00 UTC** (signed by DigiCert, serial `0x88FE8112A6644F950C35B920DA354F02`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `gohberg_krupnik_sharpness_miscellanea_v5.pdf` | 797,536 | `73d28e73657e6743c3442f817b443f5ccc1f0e2ec9f9874b914c0da5826736c7` |
| `gohberg_krupnik_sharpness_miscellanea_v5.tex` | 33,114 | `cbe755c9d7791295a8851d5efe307174b33d1789dc6ac93ba543d64190838563` |
| `gohberg_krupnik_sharpness_miscellanea_v5_source.zip` | 74,261 | `90181707bc89a9469b2cf112405812f262dd6df56957d100cf0f8ee5f0baa6bf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ee5f133e367377a16376fd947b7c4a2608e01ae7e83cbfeb0fd71ec743ba7ca0`) at **`2026-12-22 20:50:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `gohberg_krupnik_sharpness_miscellanea_v5.pdf.tsr` certifies `gohberg_krupnik_sharpness_miscellanea_v5.pdf` (SHA-256 `73d28e73657e6743c3442f817b443f5ccc1f0e2ec9f9874b914c0da5826736c7`) at **`2026-12-22 20:50:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ee5f133e367377a16376fd947b7c4a2608e01ae7e83cbfeb0fd71ec743ba7ca0`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `gohberg_krupnik_sharpness_miscellanea_v5.pdf.ots` certifies `gohberg_krupnik_sharpness_miscellanea_v5.pdf` (SHA-256 `73d28e73657e6743c3442f817b443f5ccc1f0e2ec9f9874b914c0da5826736c7`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542782
- **GitHub:** https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/expanded-v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542782`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness/tree/expanded-v5`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_gohberg-krupnik-2003-sharpness`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `gohberg_krupnik_sharpness_miscellanea_v5.pdf` and `gohberg_krupnik_sharpness_miscellanea_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
