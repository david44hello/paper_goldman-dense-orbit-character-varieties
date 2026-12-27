# Cryptographic Timestamp Proof — paper_goldman-dense-orbit-character-varieties (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_goldman-dense-orbit-character-varieties (v3)`
- **Proof Package Generated:** `2026-12-27 12:10:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `25bab3c0d2fb4eed6288fd33b82e930819b36968f821dff082b688a4d7e56c04`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 12:10:40 UTC** (signed by DigiCert, serial `0xCA2C3FE9D93762918DC43623F64938C2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 12:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goldman_dense_orbit_character_varieties_v3.pdf` | 1,801,589 | `6f9541ced8d997a9e75dfe723b066398cc43455035047e958b6ae0036337899a` |
| `goldman_dense_orbit_character_varieties_v3.tex` | 105,039 | `7705728f74432072148a5cb47d9ab71958913914bbb8f9ff2297fc8b1bef9eb9` |
| `goldman_dense_orbit_character_varieties_v3_source.zip` | 1,299,212 | `468bee43fee2c916150506f41950da3048ee5b37442fac567b7d7db0c7adddfa` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `25bab3c0d2fb4eed6288fd33b82e930819b36968f821dff082b688a4d7e56c04`) at **`2026-12-27 12:10:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goldman_dense_orbit_character_varieties_v3.pdf.tsr` certifies `goldman_dense_orbit_character_varieties_v3.pdf` (SHA-256 `6f9541ced8d997a9e75dfe723b066398cc43455035047e958b6ae0036337899a`) at **`2026-12-27 12:10:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `25bab3c0d2fb4eed6288fd33b82e930819b36968f821dff082b688a4d7e56c04`) — **Pending Bitcoin confirmation — submitted 2026-12-27 12:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goldman_dense_orbit_character_varieties_v3.pdf.ots` certifies `goldman_dense_orbit_character_varieties_v3.pdf` (SHA-256 `6f9541ced8d997a9e75dfe723b066398cc43455035047e958b6ae0036337899a`) — **Pending Bitcoin confirmation — submitted 2026-12-27 12:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25685317
- **GitHub:** https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25685317`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_goldman-dense-orbit-character-varieties (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goldman_dense_orbit_character_varieties_v3.pdf` and `goldman_dense_orbit_character_varieties_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
