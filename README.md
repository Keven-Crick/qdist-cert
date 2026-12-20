# `qdist-cert`: Replayable Exact-Distance Certificates and Mechanized Pruning Soundness for Odd-Prime Non-CSS Stabilizer Codes

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25449949.svg)](https://doi.org/10.5281/zenodo.25449949)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.1.2` (December 20, 2026) · **Zenodo Concept DOI:** [`10.5281/zenodo.25442508`](https://doi.org/10.5281/zenodo.25442508) (v1.0.0: [`10.5281/zenodo.25449949`](https://doi.org/10.5281/zenodo.25449949))  
**Full Scientific Paper:** [`paper/main.pdf`](paper/main.pdf) · **Specification (`CERT-SPEC-r4`):** [`spec/CERT-SPEC.md`](spec/CERT-SPEC.md) · **Lean 4 Proof (`O6`):** [`lean/QdistBnb/`](lean/QdistBnb/)  
**Contribution Badges:** *Original Discovery* (companion 16-site erasure-support separation of two $[[130,6,16]]_3$ codes) · *Formalization* (pure-`Init` Lean 4.37.0 `QBnb.search_sound` for obligation `O6`) · *Independent Verification* (dual-ISA replayable `QDCERT 2` certificates for non-CSS qudit codes and published twisted-torus tables).  
**Compounding Leverage:** Provides a zero-external-dependency ISO C++20 certificate format (`QDCERT 2`), hash-disjoint standard-library checker, and mechanized branch-and-bound soundness theorem reusable across prime-field stabilizer code discovery and third-party distance audits. **Priority is unassessed.**

---

## Scope and Prior-Art Boundary (Dated December 20, 2026)

- **Target scope:** Odd-prime ($\mathbb{F}_3, \mathbb{F}_5$) general non-CSS stabilizer codes at $n \sim 120$--$260$, with a SAT-free ISO C++20 standard-library verifier (`src/qdist_check.cpp`, hash-disjoint from `src/qdist_search.cpp`: zero shared $\ge 60$-character lines, zero local includes), RFC 6962 Merkle-committed cell transcripts, basis-invariant `group_sha256`, degenerate-aware `b2` ($d \ge 5$) block, attested root-range sharding, and bundled `nonlccss` obstruction block.
- **No binary ($p = 2$) claim:** Replayable binary stabilizer distance certification is established prior art: `05oz/certify` (canonical CNF + LRAT), QECLean (`arXiv:2611.21236v1`), Lean-QEC (`arXiv:2605.16523v1`), QEDist (`arXiv:2611.21709v1`), and `hyqec` (branch-and-bound coverage, per-prune re-derivation, and `group_sha256` — explicitly credited as the closest design precedent). `CertBounds` covers $\mathbb{F}_q$ LRAT at $n \le 30$. Binary inputs (`codes/t33_11_7.qdcode`, Bravyi et al. `[[72,12,6]]_2`, `[[90,8,10]]_2`) appear strictly as regression controls.

---

## Verified Results Summary

1. **Smoke & Tamper Controls (`x86_64 == aarch64`, digest `a6d1b889…`):** `P3W6 [[144,36,8]]_3` (`ACCEPT_FULL`, $D = 7$, `16` roots, `240` cells, `67,564` nodes, weight-$8$ logical witness), `7/7` full-mode tamper mutants rejected (`spot` mode explicitly labelled uncertified and never a certificate), `4/4` Stage-3 attestation tampers rejected, `group_sha256` order invariance verified, plus `Golay11_GF3` ($d=5$, including dual-ISA Lean `pure2` certificate), `C121` non-LC-CSS, and `[[33,11,7]]_2` binary control.
2. **Stage-2 Large-Scale Exclusions (`x86_64 == aarch64`, digest `be6cca26…`):** `C43-A [[172,43]]_3` layers $D = 5 \dots 11$ (`3,334` to `422,363,870` nodes; certificates `32,034` B to `33,307` B) all `ACCEPT_FULL`, giving certificate-checked $12 \le d \le 13$; `P5W6 [[144,36,8]]_5` certified exact (`2,197,497` nodes). In Stage-3 sharded execution at $D = 12$, all five root-range parts covering `312/312` cells (`3,458,211,669` cell nodes / `3,458,211,685` total nodes) passed `ATTEST_OK` (`R04-16` dual-ISA `65d478a2…`; `R00-01..R03-04` on `aarch64`), with final `verify ... attest` merge pending.
3. **Mechanized Obligation `O6` (`lean/QdistBnb/`):** Pure-`Init` Lean `4.37.0` theorem `QBnb.search_sound` proves soundness of pruning rules `R1`--`R4` and zero-syndrome stops relative to explicit premises `A1` (`CompSound`), `A2` (`StabPerm`), and `A3` (`Model` proof fields). `24/24` public theorems use only standard axioms (`{propext, Classical.choice, Quot.sound}`), `lake build` exits `0` with `0` warnings, `pp.all` digest `1a47805b…`, `leanchecker --fresh` exits `0` on both modules (**single-ISA `aarch64` verification explicitly disclosed**).
4. **Published Qudit Codes (`x86_64 == aarch64`, `0` contradictions):**
   - M. Halla (`arXiv:2602.04443v2`, QDistRnd upper bounds): `8/9` attempted settled exact via `qdist-cert` (`[[26,6,5]]_3`, `[[24,4,6]]_5`, `[[30,4,7]]_5`, `[[42,4,8]]_3`, `[[48,6,8]]_5`, `[[48,4,9]]_3`, `[[40,4,9]]_5`, `[[64,4,11]]_3`).
   - Spencer et al. (`Quantum` 10, 2023 (2026), `arXiv:2510.06495v2`, MIP values): `9/9` certified exact, including degenerate `[[84,6,5]]_5` via the `CERT-SPEC-r4` `b2` block (`ACCEPT_FULL`, dual-ISA digest `c5ed57a4…`).
   - Companion dual-ISA CSS sector audit (`cross_isa_digest` `ebc1ea93…`, separate from `QDCERT 2` non-CSS certificates): `26/26` published twisted-torus CSS codes ($p \in \{3, 5, 7\}$, `858,936,364` forward nodes) confirmed exact up to $[[130,6,16]]_3$, establishing `1,300` vs. `1,430` uncorrectable 16-site erasures (`2,600` vs. `2,860` weight-16 Paulis) between Halla Table 2 and Liang & Chen (`arXiv:2602.20158v2`) Table I(a).

---

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
```

To verify the Lean `4.37.0` `O6` package independently (requires Lean `4.37.0` on `PATH`):

```bash
cd lean/QdistBnb
sha256sum --strict -c SHA256SUMS
lake build
lean --stdin < Audit.lean
leanchecker --fresh QdistBnb && leanchecker --fresh QdistBnbProbe
```
