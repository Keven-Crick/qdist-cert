# CERT-SPEC-r2: replayable minimum-distance certificates for prime-field stabilizer codes

- Specification: `qdist-cert` `CERT-SPEC-r2` (2026-12-20), normative soundness obligations in Section 6A. Author: Keven Crick (Apache-2.0).
- Author of the lab programme: Keven Crick.
- Scope: prime fields p in {2, 3, 5}; n <= 256 sites; at most 256 generator rows. **Target of the product: odd p (GF(3), GF(5)), general non-CSS codes.** p = 2 is supported only as a control. Binary certificates are covered by prior art (05oz/certify, QECLean, Lean-QEC, hyqec), and the lab makes no claim for them.
- Normative: sections 1 to 9. Section 10 (Lean emission) fixes the interface only. Its Lean content is frozen in r3 before Stage 2.
- Any change to sections 1 to 9 makes a new revision (r3, ...). Programs name the revision they implement as `QDCERT 1` / `qdist-check 1`.

## 0. Purpose and trust model

A certificate makes a claim `lower <= d <= upper` about the symplectic minimum distance of a stabilizer code. A separate checker, `qdist-check`, accepts or rejects it. The checker trusts only:

1. its own source code, which is written from this spec;
2. the code file, bound by SHA-256;
3. the theorems cited in this spec (section 7 for the search argument, section 8 for the non-LC-CSS obstruction).

It does not trust the searcher (`qdist-search`), the searcher's node counts or its transcripts. Every number the checker prints was recomputed by the checker, except in spot mode (section 6.4), where cells that were not replayed are accepted on the searcher's commitment. **A spot-mode acceptance is probabilistic for every cell it did not replay.** It is always printed as `ACCEPT_SPOT`, never as `ACCEPT_FULL`.

Honest scope of "clean-room": the searcher and checker are separate source files with disjoint SHA-256 and no shared header beyond the C++20 standard library. The checker is written from this spec. Both were written by the same lab desk, so this is source-level independence, not independence of authors.

## 1. Arithmetic and vectors

- F_p = Z/pZ with p in {2, 3, 5}.
- A Pauli (or qudit Pauli) on n sites is a vector `v = (x | z)` in F_p^{2n}. `v[q]` is the X part and `v[n+q]` the Z part of site q, for q = 0..n-1.
- The label of v at site q is `(x_q, z_q)`. The weight `wt(v)` is the number of sites with a nonzero label.
- Symplectic form: `<u, v> = sum_q (u_z[q] * v_x[q] - u_x[q] * v_z[q]) mod p`. The sign convention is irrelevant for zero tests.
- Syndrome of v against rows h_0..h_{m-1}: `syn(v)_r = sum_q (h_r.x[q] * v.z[q] - h_r.z[q] * v.x[q]) mod p`, for r = 0..m-1. This is the r3 lab convention.
- S = rowspace(H) over F_p. C-perp = {v : syn(v) = 0}. A logical is any v in C-perp \ S. d = min wt over logicals (k >= 1).
- Projective line representatives at a site, in this order: `L_0 = (0,1)`, `L_1 = (1,0)`, `L_{1+z} = (1,z)` for z = 1..p-1. That gives p+1 lines.
- Site operator order (the `p^2 - 1` nonzero labels): index a in [0, p+1) is L_a; then, for line li = 0..p and scalar sc = 2..p-1, index `a = (p+1) + li*(p-2) + (sc-2)` is `sc * L_li`. For p = 2 there are no scaled entries. Global op index: `op = q*(p^2-1) + a`.

## 2. Code file `QDCODE 1`

ASCII text, LF line ends, no trailing spaces:

```
QDCODE 1
<p> <n> <m>
<row 0: 2n integers in [0,p), single-space separated>
...
<row m-1>
```

`code_sha256` = SHA-256 of the exact file bytes. Rows are generators and may be linearly dependent. The checker rejects a file that is not isotropic (any `<h_i, h_j> != 0`).

## 3. Certificate file `QDCERT 1`

ASCII, LF, one entry per line, tokens single-space separated, lines in this order. Optional blocks may be absent but may not be reordered.

```
QDCERT 1
code_sha256 <64 lowercase hex>
field <p> n <n> rows <m> rank <r>
claim lower <L> upper <U | none>
[pure t <t> ball <N> digest <64hex>]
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

`rank` is the F_p rank of H. If the certificate has a `pure`, `bnb` or `logical` block, k = n - rank must be >= 1. A certificate holding only a `nonlccss` block is a structural claim about S and may have k = 0.

### 3.1 Claim rule (canonical)

- `L` must equal the largest proven lower bound: 2t+1 from `pure`, D+1 from `bnb`, otherwise 1.
- `U` must equal the `logical` weight, or `none` if there is no logical block. L <= U is required.
- The checker rejects any other value, so certificates cannot understate or overstate.

## 4. `pure` block: ball-t syndrome injectivity (type a)

- Ball B_t = every v with wt(v) <= t, including v = 0. `N = sum_{w=0..t} C(n,w) (p^2-1)^w`.
- The claim is that syn is injective on B_t. Then any nonzero v in C-perp has wt(v) >= 2t+1 (a pure code to weight 2t), so d >= 2t+1.
- Digest: the multiset of syndromes. Each syndrome is m bytes (values 0..p-1). All N byte strings are sorted ascending lexicographically, concatenated, and SHA-256 is taken.
- The checker regenerates B_t, tests injectivity exactly with no hash-keyed equality, recomputes N and the digest, and compares both.
- Purity also excludes stabilizers of weight <= 2t, so a degenerate code may fail this block yet still pass `bnb`.

## 5. `bnb` block: partitioned exclusion (type b)

Claim: no logical v with wt(v) <= D. Requires D >= 5.

### 5.1 Precondition B2 (degenerate-aware weight-2 classes)

The B2 enumeration runs in this order:

1. weight-1 projective classes: q ascending, a in [0, p+1);
2. weight-2 classes: q1 < q2, q1's op a1 in [0, p+1), q2's op a2 in [0, p^2-1).

Condition B2: every enumerated e with syn(e) = 0 lies in S. For any two enumerated e, e' whose syndromes are nonzero and proportional, `syn(e) = lambda * syn(e')`, the vector e - lambda e' lies in S. If B2 fails there is a logical of weight <= 4, and the certificate is rejected.

Implementations must use exact keys for the canonical syndrome (scaled so that its lowest-index nonzero entry is 1). Hash-keyed tables without exact equality are non-conformant. This fixes a theoretical soundness gap in the r3 kit: with a 128-bit hash key, a collision can silently drop an entry.

Completion table: for each canonical syndrome class, keep a minimum-weight representative. Ties are broken by enumeration order.

### 5.2 Symmetry and roots

- `sym none`: roots are (q, li) for q = 0..n-1 and li = 0..p. Sites < q are excluded, and the root op `L_li` is placed at q.
- `sym block b`: requires b | n, nb = n/b. Roots are (blk, li) for blk = 0..nb-1 and li = 0..p. Sites < blk*b are excluded, and the root op `L_li` is placed at site blk*b.
- For `sym block b` the checker verifies that the permutation `pi(q) = (q div b)*b + ((q mod b)+1) mod b`, applied to the sites of every row, maps rowspace(H) into itself. `sym none` is the case b = 1, which needs no check.
- Justification: scaling preserves weight and logicality, so the root label can be taken projective. A logical whose lowest occupied block is blk can be cyclically rotated within blocks so that site blk*b lies in its support; pi preserves S and C-perp.
- Root order: blk ascending (q for `none`), then li ascending. `ri` counts from 0.

### 5.3 Search state and rules (identical to the r3/r4 lab engine)

State: syndrome s, used-site flags, blocked-op flags, the current vector cur, and `left` (the remaining weight budget).

- `maxw` = max over all ops of |supp(syn(op))|.
- Adjacency: checks r, r' are adjacent iff some site q has (h_r.x[q], h_r.z[q]) != 0 and (h_r'.x[q], h_r'.z[q]) != 0. Each check is adjacent to itself.
- Packing count P(s, limit): scan violated checks in ascending order over a remaining set. Each time a check is taken, add 1 to the count and remove every check adjacent to it. P exceeds the limit iff the count reaches limit+1 during the scan.
- MRV check: scan violated checks ascending. For each, count eligible ops: ops of that check (nonzero syndrome entry at it) on unused sites and not blocked. Return the lowest-index check with count <= 1. Otherwise return the lowest-index check attaining the minimum count.
- Eligible branch list at a check: its eligible ops in ascending global op index.
- Child admissibility after applying op o: `popcount(s) <= maxw*(left-1)` AND NOT P(s, left-1) exceeds.
- `node(s, left, o_in)`:
  1. Count one node and append the transcript entry (5.4) with `left` and o_in.
  2. If s = 0: if cur is not in S, a logical has been found and the certificate is invalid. Return.
  3. If left <= 2: completion. Take the canonical class of s. If the table has a representative e of weight <= left, form c = cur + mu*e with mu chosen so that syn(c) = 0. If c is not in S, a logical has been found (invalid). Return. Completion is neither counted nor transcribed.
  4. Choose the MRV check ck and its eligible list E. For each o in E in order: apply o; if admissible, mark the site used, set cur, call node(s, left-1, o), then undo. Unapply o and mark o blocked. After the loop, unblock all of E.
- Root (blk, li): reset used and blocked. Mark the excluded sites used, mark the root site used, set cur at the root site, and apply the root op to get s_root. If s_root = 0 the certificate is invalid (B2 covers this).
  - The root counts exactly one node. It is not transcribed; it belongs to `total_nodes`.
  - Compute the MRV check and eligible list E_root at s_root; `nbr = |E_root|`.
- Cell (ri, j) for j = 0..nbr-1: start from the root state, mark E_root[0..j-1] blocked, and apply E_root[j]. If admissible at left = D-1, mark its site used, set cur, and run node(s, D-2, E_root[j]). Otherwise the cell has 0 nodes and an empty entry sequence.
- `total_nodes T = R + sum over cells of nodes`. In full mode this equals the r3/r4 `--mode bnb` `total_nodes`, summed over all blocks run with `block_sel = blk, line_sel = -1` (or `block_m = 0` for `sym none`).

### 5.4 Cell transcript

`tr = SHA-256("QDTR1" || u32be(ri) || u32be(j) || entries)`. There is one entry per counted node of the cell in DFS pre-order: `u8(left) || u16be(o_in)`. `nodes` is the number of entries.

### 5.5 Merkle commitment

- Leaves are the R `root` lines, then the C `cell` lines, as exact ASCII without LF.
- RFC 6962 Merkle tree hash: leaf = SHA-256(0x00 || line); interior = SHA-256(0x01 || left || right). For k leaves with k > 1, split at the largest power of two < k. The root is `merkle`.

### 5.6 Coverage checks (every mode)

- Roots appear exactly as 5.2 enumerates them.
- For every root, the checker recomputes nbr from its own root state. Cells for that root are j = 0..nbr-1, each exactly once, in order.
- `cells` = sum of nbr. T = R + sum of the claimed nodes. The Merkle root is recomputed.

## 6. Checking modes

1. **Structure (always):** code hash, isotropy, rank, claim rule, B2, symmetry check, coverage, Merkle root.
2. **`pure`, `logical`, `nonlccss` (always full):** these are cheap.
3. **Full replay (`verify <code> <cert> full`):** the checker re-runs every cell with its own engine and compares `nodes` and `tr`. Any mismatch, or a found logical, rejects. Result: `ACCEPT_FULL`.
4. **Spot replay (`verify <code> <cert> spot <K> <seed>`):** the checker replays K distinct cells. Cell indices come from `SHA-256("QDSPOT1" || merkle_bytes || u64be(seed) || u32be(c))`, read as a u64 big-endian from the leading 8 bytes, mod C, for c = 0, 1, ...; duplicates are skipped and K is capped at C. Unreplayed cells are accepted on the searcher's commitment. Result: `ACCEPT_SPOT`, printed with the replayed count.
   - Detection bound: if a fraction f of cells are false, uniform sampling of K distinct cells misses all of them with probability at most (1-f)^K.
   - The seed must be chosen by the verifier, not the prover. A prover who also chooses the seed can grind it.
   - Spot acceptance never certifies the lower bound by itself.

## 6A. Soundness obligations: integrity is not completeness (normative)

A Merkle root proves only **integrity**: the cell list the checker reads is the one the prover committed to. It proves nothing about whether that list **covers** the whole search space, or whether each **prune** in it was legitimate. An honest-looking, perfectly hashed certificate can still omit a region or prune unsoundly. The checker therefore discharges each obligation below independently, from the code file alone. It prints one `obligation ...` line per item, and acceptance requires every line.

| # | Obligation | How the checker discharges it | Full mode | Spot mode |
|---|---|---|---|---|
| O1 | Integrity | recompute the RFC 6962 root over the root and cell lines | yes | yes |
| O2 | Coverage: the cells partition the search space | (i) verify the symmetry (5.2) is an automorphism of S, so the root set reaches every logical up to symmetry and scaling; (ii) re-derive the root set from n, b and p; (iii) re-derive, for every root, the MRV check and its full eligible list from the code, and require cells j = 0..nbr-1, each exactly once. The branch rule at a check is exhaustive by 7.3. | yes, all roots | yes, all roots (coverage does not depend on replay) |
| O3 | B2 precondition, which makes the weight-<=2 completion exact | recompute B2 over all weight-1 and weight-2 classes with exact keys | yes | yes |
| O4 | Validity of every prune and branch inside a cell | re-run the cell with the checker's own engine. Every MRV choice, eligible list, popcount bound, packing bound, completion lookup and blocking step is recomputed, never read from the certificate. Equality of `nodes` and `tr` then shows the prover's tree is the canonical one. | **all cells** | **only the K replayed cells**: unreplayed cells are trusted, so the result is probabilistic |
| O5 | Witness (upper bound) | commutes with every row, not in S, weight recomputed | yes | yes |
| O6 | Soundness of the pruning **rules** themselves (MRV exhaustiveness, blocking, popcount and packing bounds, completion via B2, symmetry and scaling) | **not mechanically checked in r2.** It rests on the section 7 prose proof. This is the remaining trusted item, printed as `obligation pruning_rule_soundness trusted_prose`. A Lean formalisation of section 7 is a planned item. | trusted prose | trusted prose |

Consequences:
- `ACCEPT_FULL` means O1 to O5 were checked mechanically for the whole certificate, with O6 resting on section 7.
- `ACCEPT_SPOT` means O1, O2, O3 and O5 were checked in full and O4 for K cells only. It is **never** a certified lower bound.
- A future certificate kind may not introduce a prune whose validity the checker cannot recompute from the code. A prover-supplied "this subtree is empty" claim without replay is forbidden.

## 7. Soundness argument for `bnb` (prose, not formalised in r2)

Let v be a minimum-weight logical with wt(v) <= D.

1. Apply the 5.2 symmetry and scaling so that v's support contains the root site with label on `L_li`, and has no sites below the root block.
2. Every partial assignment on the DFS path towards v is a sub-vector of v. If one has zero syndrome, it lies in C-perp; it is in S (else found), so v minus it is a smaller logical, which contradicts minimality.
3. At an MRV check ck violated by the partial assignment, v must contain an unused site whose op has nonzero syndrome at ck. Ops already tried at this node are blocked only in later siblings, which cover the assignments that exclude them.
4. Both pruning bounds are lower bounds on the number of further sites v needs: popcount/maxw, and pairwise non-adjacent violated checks need distinct sites.
5. At left <= 2, v = cur + e with wt(e) <= 2, and B2 makes logicality constant on each completion class.

So some cell's DFS reaches v. A complete replay that finds none proves the claim.

## 8. `nonlccss` block: singleton-overlap obstruction (type d)

- Data: a site q and three pairs (u_i, v_i).
- The checker verifies:
  - u_i, v_i in S;
  - (u_i)_q != 0 and (v_i)_q != 0;
  - for every site j != q, (u_i)_j = 0 or (v_i)_j = 0;
  - the three labels (u_i)_q lie on pairwise distinct projective lines (2x2 determinants nonzero).
- Consequence: by the lab's pure-Init Lean theorem `non_lc_css` (`LocalPair.lean`, doi:10.5281/zenodo.25440583), no site permutation together with invertible site-local linear maps sends S to a CSS (X/Z split-closed) stabilizer.
- Prose boundary: the Clifford-to-symplectic reading of local Clifford maps for prime p is external to the Lean model, as stated in that row.
- This is a structural claim only, with no distance content. For an LC-CSS code no valid triple exists, by the same theorem.

## 9. `logical` block: upper bound (type c)

The checker verifies wt(vec) = w, syn(vec) = 0 and vec not in S. Then d <= w.

## 10. Lean emission (type e; interface only in r2)

- For d <= 5 certificates (pure t = 2 + logical) the emitter writes a pure-Init Lean 4.37.0 package in the shape of Orbit85 (`Orbit.exactCertificate`): the check rows, a right inverse (rank), purity through weight 2t, and an anticommuting logical pair.
- The emitter is a Stage 2 deliverable. Its exact Lean statement set is frozen in CERT-SPEC-r3 before any Stage 2 row is sealed.
- Gate rules: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), `leanchecker --fresh` passes, and pp.all is identical on x86 and arm.

## 11. Output of `qdist-check` (canonical; byte-identical across ISAs)

Fixed key order, decimal integers, no wall-clock values, LF-terminated. The last line is `verdict ACCEPT_FULL`, `verdict ACCEPT_SPOT`, or `verdict REJECT <reason-token>`. Exit code 0 means accept, 1 reject, 2 usage or input error.

## 12. Prior art this format builds on (see STAGE0-COLLISION-r2.md)

Cite:
- 05oz/certify (Kirtchakov, Part B v0.2.0 through v0.24.0; binary CSS and stabilizer LRAT certificates with stdlib-Python checkers, exact d = 18 on [[288,12,18]]); the binary state of the art for replayable certificates;
- QECLean (Jain, Raveendran, Albarghouthi, arXiv:2611.21236v1; repo QECLean/QECLean v0.2.0 plus bb-distance-lean): kernel-checked qubit distances via code combinators;
- hyqec `stabcert-bnb-coverage` (Tencent-Hunyuan, qubit; the closest design analogue);
- CertBounds (Brsanch; GF(q) LRAT, n <= 30);
- Lean-QEC arXiv:2605.16523v1 (qubit CSS, LRAT in Lean);
- QEDist arXiv:2611.21709v1;
- dist-m4ri and QDistRnd (Pryadko et al.);
- Hernando, Quintana-Orti and Grassl, arXiv:2408.10743v2 (Brouwer-Zimmermann for quantum codes);
- DRAT/LRAT and cake_lpr as the proof-certificate model;
- RFC 6962 for the Merkle tree.

Priority unassessed.
