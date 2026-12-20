# CERT-SPEC-r4: Replayable Minimum-Distance Certificates for Prime-Field Stabilizer Codes

- **Status:** Frozen specification `CERT-SPEC-r4` (December 20, 2026). Supersedes `CERT-SPEC-r3` while remaining backward-compatible with all `QDCERT 2` certificates emitted under `r3`: `r4` adds the optional degenerate-aware `b2` lower-bound block (§4A), sharded cell-range parts with checker range attestations (§5A), and the Lean-checked pruning-rule soundness status line for obligation `O6`.
- **Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: `0009-0005-1705-5205`). License: Apache-2.0.
- **Scope:** Prime fields $p \in \{2, 3, 5\}$; $n \le 256$ sites; at most $256$ generator rows. **Target scope: odd-prime ($\mathbb{F}_3, \mathbb{F}_5$), general non-CSS stabilizer codes.** Binary ($p = 2$) inputs are supported strictly as regression controls; replayable binary distance certificates are established prior art (`05oz/certify`, QECLean, Lean-QEC, QEDist, `hyqec`), and no claim is made for binary codes.
- **Normative:** Sections 1 to 10. Certificates carry format header `QDCERT 2`; checker output carries version header `qdist-check 1`. **Priority is unassessed.**

## 0. Purpose and Trust Model

A certificate makes a claim `lower <= d <= upper` about the symplectic minimum distance of a prime-field stabilizer code. A separate checker, `qdist-check`, accepts or rejects it. The checker trusts only:

1. its own source code, written directly from this specification;
2. the stabilizer code file, bound by SHA-256 (`code_sha256` and basis-invariant `group_sha256`);
3. the mathematical soundness arguments in §7 (obligation `O6`, machine-checked in pure-`Init` Lean 4.37.0 relative to explicit premises `A1`--`A3`) and §8 (the singleton-overlap non-LC-CSS obstruction).

The checker does not trust the searcher (`qdist-search`), its node counts, or its transcripts. Every quantity printed by the checker is recomputed independently from the code file, except in `spot` mode (§6.4), where unreplayed cells are accepted on the prover commitment. **A spot-mode acceptance is probabilistic for every cell it did not replay** and is always emitted as `ACCEPT_SPOT`, never `ACCEPT_FULL`.

**Independence disclosure:** `src/qdist_search.cpp` and `src/qdist_check.cpp` are separate ISO C++20 standard-library source files with disjoint SHA-256 digests, zero shared lines of length $\ge 60$ characters, and zero local `#include "..."` directives. Because both were authored by the same author, this provides source-level independence rather than multi-author independence.

## 1. Arithmetic and Vectors

- Finite field $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ with $p \in \{2, 3, 5\}$.
- A qudit Pauli operator on $n$ sites is a vector $v = (x \mid z) \in \mathbb{F}_p^{2n}$, where $v[q]$ is the $X$ coordinate and $v[n+q]$ is the $Z$ coordinate at site $q \in \{0, \dots, n-1\}$.
- The site label of $v$ at site $q$ is $(x_q, z_q)$; the symplectic weight $\mathrm{wt}(v)$ is the number of sites with $(x_q, z_q) \ne (0,0)$.
- Symplectic inner product: $\langle u, v \rangle = \sum_q (u_z[q] v_x[q] - u_x[q] v_z[q]) \bmod p$.
- Syndrome of $v$ against rows $h_0, \dots, h_{m-1}$: $\mathrm{syn}(v)_r = \sum_q (h_r.x[q] v.z[q] - h_r.z[q] v.x[q]) \bmod p$ for $r \in \{0, \dots, m-1\}$.
- Stabilizer group $S = \mathrm{rowspace}(H)$ over $\mathbb{F}_p$; centralizer $C^\perp = \{v : \mathrm{syn}(v) = 0\}$; nontrivial logicals $C^\perp \setminus S$; minimum distance $d = \min\{\mathrm{wt}(v) : v \in C^\perp \setminus S\}$ for $k = n - \mathrm{rank}(H) \ge 1$.
- Projective line representatives at a site, in canonical order: $L_0 = (0,1)$, $L_1 = (1,0)$, $L_{1+z} = (1,z)$ for $z = 1, \dots, p-1$, yielding $p+1$ projective lines.
- Site operator order ($p^2 - 1$ nonzero labels): index $a \in [0, p+1)$ denotes $L_a$; then for line $li \in [0, p]$ and scalar $sc \in [2, p-1]$, index $a = (p+1) + li(p-2) + (sc-2)$ denotes $sc \cdot L_{li}$. For $p = 2$ there are no scaled entries. Global operator index: $\mathrm{op} = q(p^2 - 1) + a$.

## 2. Code File `QDCODE 1`

ASCII text, LF line endings, no trailing spaces:

```
QDCODE 1
<p> <n> <m>
<row 0: 2n integers in [0,p), single-space separated>
...
<row m-1>
```

`code_sha256` is the SHA-256 digest of the exact file bytes. Generator rows may be linearly dependent. The checker rejects any non-isotropic input ($\langle h_i, h_j \rangle \ne 0$).

## 2A. Basis-Invariant Group Binding `group_sha256`

The canonical group text is `QDGROUP1 <p> <n> <rank>` followed by LF and the rows of the reduced row echelon form (RREF) of $H$ over $\mathbb{F}_p$ (pivot columns ascending, each pivot equal to $1$, zeros above and below each pivot), each row formatted as $2n$ space-separated digits followed by LF. `group_sha256` is the SHA-256 digest of this text.

Two distinct generator presentations of the same stabilizer group $S$ yield identical `group_sha256` values and distinct `code_sha256` values. This basis-invariant binding follows the design introduced by `hyqec` (`BNB_CERT_SPEC` v1.1).

## 3. Certificate File `QDCERT 2`

ASCII text, LF line endings, single-space token separation, fixed block order (optional blocks may be omitted but never reordered):

```
QDCERT 2
code_sha256 <64 lowercase hex>
group_sha256 <64 lowercase hex>
field <p> n <n> rows <m> rank <r>
claim lower <L> upper <U | none>
[pure t <t> ball <N> digest <64hex>]
[b2 D 4]
[bnb D <D> sym <none | block <b>> roots <R> cells <C> total_nodes <T> merkle <64hex>
 root <ri> blk <blk> line <li> nbr <k>          (R lines, ri = 0..R-1)
 cell <ci> root <ri> br <j> nodes <N> tr <64hex>  (C lines, ci = 0..C-1)]
[logical weight <w> vec <2n integers>]
[nonlccss site <q>
 pair 0 u <2n integers> v <2n integers>
 pair 1 u ... v ...
 pair 2 u ... v ...]
end
```

Any certificate containing a `pure`, `b2`, `bnb`, or `logical` block requires $k = n - \mathrm{rank}(H) \ge 1$. A certificate containing only `nonlccss` makes a structural claim about $S$ and permits $k = 0$.

### 3.1 Canonical Claim Rule

- `L` must equal the largest proven lower bound present: $2t+1$ from `pure`, $5$ from `b2`, $D+1$ from `bnb`, or $1$ if none is present.
- `U` must equal the `logical` weight $w$, or `none` if no `logical` block is present. When numeric, $L \le U$ is required.
- Any mismatch is rejected, preventing both overstatement and understatement.

## 4. `pure` Block: Ball-$t$ Syndrome Injectivity (Type a)

- Ball $B_t = \{v : \mathrm{wt}(v) \le t\}$, size $N = \sum_{w=0}^{t} \binom{n}{w}(p^2-1)^w$.
- Claim: $\mathrm{syn}$ is injective on $B_t$, implying every nonzero $v \in C^\perp$ has $\mathrm{wt}(v) \ge 2t+1$ (purity to weight $2t$, hence $d \ge 2t+1$).
- Digest: each syndrome is encoded as $m$ bytes in $[0, p)$; all $N$ byte strings are sorted lexicographically ascending, concatenated, and hashed with SHA-256.
- The checker regenerates $B_t$, tests injectivity using exact syndrome keys (never hash-keyed equality), and verifies both $N$ and `digest`.
- Because purity excludes stabilizers of weight $\le 2t$, degenerate codes with low-weight stabilizers fail `pure` even when $d \ge 2t+1$.

## 4A. `b2` Block: Degenerate-Aware Lower Bound $d \ge 5$ (Added in `r4`)

- Syntax: `b2 D 4`. The checker executes the exact-key Condition B2 enumeration (§5.1).
- If Condition B2 holds, every $v \in C^\perp$ with $\mathrm{wt}(v) \le 4$ lies in $S$, establishing $d \ge 5$ including for degenerate codes where `pure t 2` fails.
- Argument: partition $\mathrm{supp}(v)$ into two disjoint subsets of size at most $2$, writing $v = a + b$ with $\mathrm{syn}(a) = -\mathrm{syn}(b)$. If $\mathrm{syn}(a) = 0$, both $a$ and $b$ are weight-$\le 2$ centralizer elements, hence in $S$ by B2. Otherwise the projective representatives of $a$ and $b$ share a canonical syndrome class, so B2 places $a + b$ in $S$ by projective scaling and transitivity through the stored class representative.
- Searcher option `b2=1`: if B2 fails, the searcher refuses to emit `b2` and writes the discovered weight-$\le 4$ logical counter-witness (via `found=`).

## 5. `bnb` Block: Partitioned Exclusion (Type b)

Claim: no nontrivial logical $v \in C^\perp \setminus S$ has $\mathrm{wt}(v) \le D$ (requires $D \ge 5$).

### 5.1 Precondition B2 (Degenerate-Aware Weight-$\le 2$ Classes)

Enumeration order:
1. weight-1 projective classes: site $q$ ascending, $a \in [0, p+1)$;
2. weight-2 classes: $q_1 < q_2$, $a_1 \in [0, p+1)$, $a_2 \in [0, p^2 - 1)$.

Condition B2 requires: (i) every enumerated $e$ with $\mathrm{syn}(e) = 0$ lies in $S$; (ii) for any two enumerated $e, e'$ with nonzero proportional syndromes $\mathrm{syn}(e) = \lambda \mathrm{syn}(e')$, $e - \lambda e' \in S$. Failure exhibits a logical of weight $\le 4$ and rejects the certificate.

Conformant implementations MUST index canonical syndromes (scaled so the lowest-index nonzero entry equals $1$) by exact keys rather than truncated hashes. For each canonical class, the completion table retains a minimum-weight representative (ties broken by enumeration order).

### 5.2 Symmetry and Roots

- `sym none`: roots are $(q, li)$ for $q \in [0, n)$ and $li \in [0, p]$; sites $< q$ are marked used and $L_{li}$ is placed at site $q$.
- `sym block b`: requires $b \mid n$ with $n_b = n/b$. Roots are $(\mathrm{blk}, li)$ for $\mathrm{blk} \in [0, n_b)$ and $li \in [0, p]$; sites $< \mathrm{blk} \cdot b$ are marked used and $L_{li}$ is placed at site $\mathrm{blk} \cdot b$.
- For `sym block b`, the checker verifies directly from $H$ that the cyclic block-shift permutation $\pi(q) = \lfloor q/b \rfloor b + ((q \bmod b) + 1) \bmod b$ maps $\mathrm{rowspace}(H)$ into itself.
- Root ordering: $\mathrm{blk}$ (or $q$) ascending, then $li$ ascending, indexed by $ri \in [0, R)$.

### 5.3 Search State and Pruning Rules

State: current syndrome $s$, used-site bitmask, blocked-op flags, partial vector $\mathrm{cur}$, and remaining weight budget $\mathrm{left}$.

- `maxw`: maximum over all site operators $o$ of $|\mathrm{supp}(\mathrm{syn}(o))|$.
- Check adjacency: checks $r, r'$ are adjacent iff some site $q$ has both $(h_r.x[q], h_r.z[q]) \ne (0,0)$ and $(h_{r'}.x[q], h_{r'}.z[q]) \ne (0,0)$ (reflexive).
- Greedy packing count $P(s, \mathrm{limit})$: scan violated checks ascending over a remaining set; selecting a check increments the count and removes all adjacent checks. $P$ exceeds $\mathrm{limit}$ iff the count reaches $\mathrm{limit} + 1$.
- Minimum-remaining-values (MRV) check: scan violated checks ascending; count eligible ops (hitting that check, on unused sites, not blocked). Select the lowest-index check with count $\le 1$, otherwise the lowest-index check attaining the minimum count.
- Eligible branch list $E$: eligible ops at the chosen check in ascending global op index.
- Child admissibility after applying $o$: $\mathrm{popcount}(s) \le \mathrm{maxw} \cdot (\mathrm{left} - 1)$ AND $P(s, \mathrm{left} - 1)$ does not exceed $\mathrm{left} - 1$.
- `node(s, left, o_in)`:
  1. Increment cell node count and append transcript entry `u8(left) || u16be(o_in)`.
  2. If $s = 0$: if $\mathrm{cur} \notin S$, a logical has been found (reject); return.
  3. If $\mathrm{left} \le 2$: look up canonical class of $s$ in the B2 table; if a representative $e$ of weight $\le \mathrm{left}$ exists, form $c = \mathrm{cur} + \mu e$ with $\mathrm{syn}(c) = 0$; if $c \notin S$, reject. Return (not counted or transcribed).
  4. Select MRV check $ck$ and eligible list $E$. For each $o \in E$ in order: apply $o$; if admissible, mark site used, update $\mathrm{cur}$, recurse `node(s, left - 1, o)`, and undo; then unapply $o$ and mark $o$ blocked. Unblock all of $E$ after the loop.
- Root $(\mathrm{blk}, li)$: mark excluded sites and root site used, apply $L_{li}$ at root site to obtain $s_{\mathrm{root}}$ ($s_{\mathrm{root}} = 0$ rejects). The root counts as $1$ untranscribed node toward `total_nodes`. Compute MRV check and $E_{\mathrm{root}}$ at $s_{\mathrm{root}}$; $\mathrm{nbr} = |E_{\mathrm{root}}|$.
- Cell $(ri, j)$ for $j \in [0, \mathrm{nbr})$: start from root state, mark $E_{\mathrm{root}}[0..j-1]$ blocked, apply $E_{\mathrm{root}}[j]$; if admissible at $\mathrm{left} = D - 1$, mark site used, update $\mathrm{cur}$, and run `node(s, D - 2, E_root[j])`; else $0$ nodes and empty entry sequence.
- `total_nodes` $T = R + \sum_{\text{cells}} \mathrm{nodes}$.

### 5.4 Cell Transcript

`tr = SHA-256("QDTR1" || u32be(ri) || u32be(j) || entries)`, with one 3-byte entry `u8(left) || u16be(o_in)` per counted node in DFS pre-order.

### 5.5 Merkle Commitment

Leaves are the $R$ `root` lines followed by the $C$ `cell` lines as exact ASCII without trailing LF. RFC 6962 Merkle tree hash: leaf hash $\mathrm{SHA256}(\texttt{0x00} \parallel \text{line})$; interior hash $\mathrm{SHA256}(\texttt{0x01} \parallel \text{left} \parallel \text{right})$, splitting $k > 1$ leaves at the largest power of two strictly less than $k$.

### 5.6 Coverage Checks (All Modes)

The checker independently enumerates roots (§5.2), re-derives every root's MRV check and $\mathrm{nbr}$, verifies cells $j = 0 \dots \mathrm{nbr}-1$ appear in order with no gaps or duplicates, checks $C = \sum \mathrm{nbr}$ and $T = R + \sum \mathrm{nodes}$, and recomputes `merkle`.

### 5A. Sharded Emission and Range Attestation (Added in `r4`)

**Part file `QDCELLS 1`** (`qdist_search cells <code> <out> bnb=D sym=... roots=lo:hi`):

```
QDCELLS 1
code_sha256 <64hex>
group_sha256 <64hex>
bnb D <D> sym <none|block b> roots <R> cells <C>
range <lo> <hi> cells <clo> <chi>
root ... lines for roots lo..hi-1
cell ... lines for those roots (global indices clo..chi-1)
end
```

**Assembly** (`qdist_search assemble <code> <out> bnb=D sym=... parts=p1,p2,...`): parts must agree on headers and contiguously partition $[0, R)$ and $[0, C)$. The assembled `QDCERT 2` file is byte-identical to a monolithic `emit`.

**Range attestation** (`qdist_check replay <code> <part>`): independently verifies isotropy, both code/group hashes, symmetry, B2, root branch lists, range coverage, and full cell replay for `[lo, hi)`, printing an 8-line `qdist-check 1 attest` summary ending in `verdict ATTEST_OK` with a SHA-256 `digest` over the LF-terminated `root` and `cell` lines of the part.

**Attested merge** (`qdist_check verify <code> <cert> attest <a1> <a2> ...`): discharges `O1`--`O3` and `O5` on the complete certificate, verifies contiguous range coverage and matching headers/digests across attestations, and prints `verdict ACCEPT_FULL_ATTESTED`.

**Trust boundary:** `ACCEPT_FULL_ATTESTED` is equivalent to `ACCEPT_FULL` if and only if each attestation is an authentic output of the pinned checker binary on the stated inputs. Authenticity rests on verifiable execution receipts, not on attestation text alone; a third party not trusting receipts may re-run `qdist_check replay` on any range or `verify ... full` on the assembled certificate.

## 6. Checking Modes

1. **Structure (always):** code hash, group hash, isotropy, rank, claim rule, B2, symmetry automorphism, root/cell coverage, Merkle root.
2. **`pure`, `b2`, `logical`, `nonlccss` (always full):** re-verified completely.
3. **Full replay (`verify <code> <cert> full`):** replays all $C$ cells and checks `nodes` and `tr`, emitting `ACCEPT_FULL`.
4. **Spot replay (`verify <code> <cert> spot <K> <seed>`):** selects $K$ distinct cell indices via $\mathrm{SHA256}(\texttt{"QDSPOT1"} \parallel \mathrm{merkle\_bytes} \parallel \mathrm{u64be(seed)} \parallel \mathrm{u32be}(c))$ (leading 8 bytes big-endian mod $C$, deduplicated, capped at $C$). Emits `ACCEPT_SPOT`. If fraction $f$ of cells are invalid, miss probability is at most $(1-f)^K$. The seed MUST be chosen by the verifier; `ACCEPT_SPOT` never certifies a lower bound.

## 6A. Soundness Obligations `O1`--`O6` (Normative)

Integrity (Merkle root) does not establish completeness or pruning validity. The checker discharges each obligation independently from the code file and prints one `obligation ...` line per item:

| ID | Obligation | Checker Discharge | Full Mode | Spot Mode |
|---|---|---|---|---|
| `O1` | Integrity | Recompute RFC 6962 Merkle root over `root`/`cell` lines | Yes | Yes |
| `O2` | Coverage | Verify automorphism, re-derive all roots, MRV checks, and branch lists | Yes (all roots) | Yes (all roots) |
| `O3` | B2 precondition | Recompute exact-key B2 over all weight-1 and weight-2 classes | Yes | Yes |
| `O4` | Pruning & branch validity | Re-run each cell with the checker's own engine and verify `nodes` + `tr` | All $C$ cells | $K$ cells only (probabilistic) |
| `O5` | Upper-bound witness | Verify weight, zero syndrome, and non-membership in $S$ | Yes | Yes |
| `O6` | Pruning-rule soundness | Machine-checked in Lean 4.37.0 (`QBnb.search_sound`) relative to `A1`--`A3` (§7) | Lean + stated prose | Lean + stated prose |

## 7. Soundness Argument for `bnb` (`O6`)

In `CERT-SPEC-r4`, steps 2--5 below are machine-checked in pure-`Init` Lean 4.37.0 (`lean/QdistBnb/QdistBnb.lean`, theorem `QBnb.search_sound`) relative to explicit hypotheses `A1` (`CompSound`), `A2` (`StabPerm`), and `A3` (`Model` proof fields `maxw_ok`, `pack_ok`, `choose_ok`). Four steps remain explicit prose boundaries outside Lean: (i) step 1 (symmetry/scaling root reduction); (ii) minimum-weight logical $\implies$ irreducible completion; (iii) B2 $\implies$ `CompSound` (`A1`); and (iv) correspondence between `src/qdist_check.cpp` and `QBnb.search`.

Let $v$ be a minimum-weight logical with $\mathrm{wt}(v) \le D$:
1. Apply the §5.2 symmetry and projective scaling so $\mathrm{supp}(v)$ contains the root site with label on $L_{li}$ and occupies no site below the root block.
2. Every partial assignment on the path to $v$ is a sub-vector of $v$; if any proper sub-vector has zero syndrome, it lies in $S$ (else detected), contradicting minimality of $v$.
3. At any violated MRV check $ck$, $v$ contains an unused site whose op hits $ck$; ops tried in earlier siblings are blocked only in later siblings, partitioning completions via the earliest element of $E$ in $v$.
4. Both admissibility tests (`popcount_bound`, `packing_bound`) are sound lower bounds on the remaining sites needed to cancel $s$.
5. At $\mathrm{left} \le 2$, $v = \mathrm{cur} + e$ with $\mathrm{wt}(e) \le 2$, and Condition B2 makes logicality invariant across each completion class.

## 8. `nonlccss` Block: Singleton-Overlap Obstruction (Type d)

Data: a site $q$ and three pairs $(u_i, v_i)$ for $i \in \{0, 1, 2\}$. The checker verifies $u_i, v_i \in S$, $(u_i)_q \ne 0$, $(v_i)_q \ne 0$, $\mathrm{supp}(u_i) \cap \mathrm{supp}(v_i) = \{q\}$, and the three labels $(u_i)_q$ lie on pairwise distinct projective lines (nonzero $2\times 2$ determinants over $\mathbb{F}_p$). By the pure-`Init` Lean theorem `non_lc_css`, no site permutation combined with invertible site-local symplectic maps sends $S$ to a CSS stabilizer group. Structural claim only (no distance content).

## 9. `logical` Block: Upper Bound (Type c)

The checker verifies $\mathrm{wt}(\mathrm{vec}) = w$, $\mathrm{syn}(\mathrm{vec}) = 0$, and $\mathrm{vec} \notin S$, certifying $d \le w$.

## 10. Lean Emission for `pure t 2` (Type e)

For full-row-rank `pure t 2` certificates over $p \in \{3, 5\}$ with $p^m \le 2^{20}$, an auxiliary emitter generates a pure-`Init` Lean 4.37.0 module (`QdistCert`, namespace `QCert`) proving `isotropic`, `fullRank`, `logicalPair`, `ballSize`, `distinctCheck`, `pure2`, and `exactCertificate` via `decide +kernel` and short hand lemmas, audited by `#print axioms` and `leanchecker --fresh`.

## 11. Checker Output Format (`qdist-check 1`)

Deterministic ASCII, fixed key order, decimal integers, no wall-clock timestamps, LF-terminated. Final line: `verdict ACCEPT_FULL`, `verdict ACCEPT_FULL_ATTESTED`, `verdict ACCEPT_SPOT`, `verdict ATTEST_OK`, or `verdict REJECT <reason-token>`. Exit status: `0` accept, `1` reject, `2` usage/input error.

## 12. Prior Art Attribution

This specification builds on and credits: `05oz/certify` (Kirtchakov, binary CSS/stabilizer LRAT + stdlib-Python checkers), QECLean (`arXiv:2611.21236v1`), `hyqec` (`stabcert-bnb-coverage` v1.1 / v2.0-rc1 — closest BnB design precedent and `group_sha256` origin), `CertBounds` ($\mathbb{F}_q$ LRAT, $n \le 30$), Lean-QEC (`arXiv:2605.16523v1`), QEDist (`arXiv:2611.21709v1`), `dist-m4ri` and `QDistRnd`, Hernando--Quintana-Ortí--Grassl (`arXiv:2408.10743v2`), DRAT/LRAT, and RFC 6962. **Priority is unassessed.**
