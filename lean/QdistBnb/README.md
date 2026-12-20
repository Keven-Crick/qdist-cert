# `QdistBnb`: Pure-`Init` Lean 4.37.0 Soundness of `qdist-cert` Pruning Rules (`O6`)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**License:** Apache-2.0 · **Toolchain:** `leanprover/lean4:v4.37.0` (pure `Init`, zero Mathlib, zero `sorry`/`axiom`/`native_decide`/`unsafe`)  
**Scope:** Formalization of obligation `O6` of `CERT-SPEC-r4` (§7), establishing pruning-rule soundness for the abstract branch-and-bound search model (`QBnb.search_sound`). Verified on `aarch64` (`lake build` exit `0` with `0` warnings, `24/24` standard-axiom theorems audited in `Audit.lean`, `pp.all` digest `1a47805b...`, `leanchecker --fresh` exit `0` on both `QdistBnb` and `QdistBnbProbe`; single-ISA `aarch64` build status explicitly disclosed). **Priority is unassessed.**

## Main Theorem (`QBnb.search_sound`)

`QBnb.search` models the `CERT-SPEC-r4` §5.3 branch-and-bound traversal: sibling blocking (`branch`), zero-syndrome classification (`stab`), weight-$\le 2$ completion oracle (`comp`), and the popcount and packing admissibility bounds (`admissible`). Theorem `QBnb.search_sound` establishes that whenever `search` returns `true` (excluded), every `Irreducible` completion `xs` of the state within remaining weight budget `l` satisfies `stab (xs ++ cur) = true`.

## Machine-Proved Components

| Search Rule | Lean Declarations |
|---|---|
| `R1` Branching exhaustiveness | `tot_mod_zero`, `exists_hit` |
| `R2` Popcount lower bound | `cnt_or`, `cnt_mono`, `cnt_hitBy`, `popcount_bound` |
| `R3` Packing lower bound | `del` lemmas, `packing_bound` |
| `R4` Sibling blocking partition | `leftmost_hit`, `branch_mem`, `site_ne_of_mem_del`, `perm_middle2`, `perm_del_append` |
| Base / zero-syndrome stop | `zero_case`, `small_case` |
| Recursive composition | `search_sound` |
| Non-vacuity instantiation | `QBnbProbe.tiny`, `QBnbProbe.tiny_sound` |

## Explicit Premises and Outside-Lean Boundary

- **Premises (`A1`--`A3`):** `A1` (`CompSound`: soundness of the weight-$\le 2$ B2 completion oracle), `A2` (`StabPerm`: permutation invariance of stabilizer membership), and `A3` (per-instance `Model` fields `maxw_ok`, `pack_ok`, `choose_ok`).
- **Outside Lean (explicit prose boundary):** (1) symmetry and projective scaling root reduction; (2) minimum-weight logical implies `Irreducible`; (3) B2 implies `CompSound`; and (4) correspondence between `src/qdist_check.cpp` and `QBnb.search`.

## Local Verification

```bash
sha256sum --strict -c SHA256SUMS
lake build
lean --stdin < Audit.lean
leanchecker --fresh QdistBnb
leanchecker --fresh QdistBnbProbe
```
