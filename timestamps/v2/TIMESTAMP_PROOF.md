# Cryptographic Timestamp Proof — paper_goldman-dense-orbit-character-varieties (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_goldman-dense-orbit-character-varieties (v2)`
- **Proof Package Generated:** `2026-12-23 01:03:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f14b0ed40fbcc172f855a1076c8b3b291cdfcea57eea59272c48b063fa43912d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:03:40 UTC** (signed by DigiCert, serial `0x67DBFB7BD0E589402385647A81D001B9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 01:03 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goldman_dense_orbit_character_varieties_v2.pdf` | 520,559 | `8ac1d9066ff8e0f7a6b3b3700719304d42a5fea6c96a67170640ac048812001b` |
| `goldman_dense_orbit_character_varieties.tex` | 65,887 | `b0c6318c6730c789da21ad764d3208d88fe0a270a77f1722bf285de88b432a24` |
| `goldman_dense_orbit_character_varieties_v2_source.zip` | 22,969 | `21dc8bc7b045de62b06af973cc9ad800039d6be0f3852f1211902c61d136be75` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f14b0ed40fbcc172f855a1076c8b3b291cdfcea57eea59272c48b063fa43912d`) at **`2026-12-23 01:03:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goldman_dense_orbit_character_varieties_v2.pdf.tsr` certifies `goldman_dense_orbit_character_varieties_v2.pdf` (SHA-256 `8ac1d9066ff8e0f7a6b3b3700719304d42a5fea6c96a67170640ac048812001b`) at **`2026-12-23 01:03:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f14b0ed40fbcc172f855a1076c8b3b291cdfcea57eea59272c48b063fa43912d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:03 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goldman_dense_orbit_character_varieties_v2.pdf.ots` certifies `goldman_dense_orbit_character_varieties_v2.pdf` (SHA-256 `8ac1d9066ff8e0f7a6b3b3700719304d42a5fea6c96a67170640ac048812001b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 01:03 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548228
- **GitHub:** https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548228`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_goldman-dense-orbit-character-varieties (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goldman_dense_orbit_character_varieties_v2.pdf` and `goldman_dense_orbit_character_varieties_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
