# `qdist-cert`: Standalone Replayable Exact-Distance Certificates for Odd-Prime Non-CSS Stabilizer Codes

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25442509.svg)](https://doi.org/10.5281/zenodo.25442509)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.0.0` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25442509`](https://doi.org/10.5281/zenodo.25442509) (Concept DOI: [`10.5281/zenodo.25442508`](https://doi.org/10.5281/zenodo.25442508))  
**Paper:** [`paper/main.pdf`](paper/main.pdf) · **Specification:** [`spec/CERT-SPEC.md`](spec/CERT-SPEC.md)  
**Scope & Prior Art:** Standalone ISO C++20 certificate generator (`src/qdist_search.cpp`) and hash-disjoint standard-library verifier (`src/qdist_check.cpp`, zero shared 60+-character source lines, zero local includes) scoped strictly to **odd-prime ($\mathbb{F}_3, \mathbb{F}_5$) non-CSS stabilizer codes**. Binary ($p = 2$) codes are prior art (`05oz/certify`, QECLean `arXiv:2611.21236`, Lean-QEC `arXiv:2605.16523`, QEDist `arXiv:2611.21709`, and `hyqec` as BnB design precedent) and appear only as regression controls (`codes/t33_11_7.qdcode`). Obligation `O6` (pruning-rule soundness) is trusted prose (`spec/CERT-SPEC.md` §7, not formalized in Lean). **Priority is unassessed.**

---

## Verified Dual-ISA Results (`x86_64 == aarch64`, Digest `a6d1b889…`)

- **Target `P3W6 [[144, 36, 8]]_3` (`GF(3)`, non-CSS):** Partitioned BnB exclusion to $D = 7$ under verified block-cyclic automorphism ($16$ roots, $240$ cells, $67{,}564$ nodes, Merkle-committed cell transcripts, verified weight-8 logical witness) $\implies$ `ACCEPT_FULL` on both `x86_64` and `aarch64` with byte-identical certificate and checker digests.
- **Controls & Tamper Rejection:** `7 / 7` tamper mutants rejected in full mode (`spot` mode is explicitly labelled uncertified and never a certificate); `Golay11_GF3` ($d = 5$), `C121` non-LC-CSS, and `[[33,11,7]]_2` binary control pass identically across ISAs.

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
```
