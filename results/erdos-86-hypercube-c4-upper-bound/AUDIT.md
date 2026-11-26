# Adversarial audit: the 0.594454 bound for Erdős #86

**Verdict: CONFIRMED SOUND (< 0.594454).** For the supplied `certificate.txt`, I find

\[
\pi_e(C_4)\le \max_{H\subseteq Q_4,\ C_4\text{-free}}s(H)
=\frac{22827015336133476}{38400000000000000}
=\frac{1902251278011123}{3200000000000000}
=0.5944535243784759375.
\]

The equality is for the maximum **certificate score**, not for the extremal density. An independent scorer evaluated all **13,150,453** accepted completions, with no minimum-projection pruning. Their multiplicities account for **1,226,436,381** labelled graphs; an entirely separate inclusion–exclusion computation gives the same number. The 192 labelled maximizers form one orbit. The conditioned mixed-size products are valid. The collision corrections matter: some of the actual finite distinct-direction averages are negative, just as the proof permits.

**One terminology correction:** All 13 rational matrices are positive *semidefinite*. Only one is positive *definite*. Any assertion that they are all strictly positive definite would be false; the theorem does not require it. Likewise, the 13 million number is neither the number of labelled graphs nor the number of full isomorphism classes.

Audited 2026-11-26. Input SHA-256: `08e48387ad13f87c5f5f984a71ee121a26d0ec9e6905a5fac98aff834e2f56b8`. All audit artifacts are in this directory. The supplied directory was read only.

## 1. What distribution is certified?

Fix any square-free spanning edge subgraph of the **ambient** cube. Isolated vertices and absent root edges remain eligible for sampling. A uniform vertex and four uniform ordered distinct coordinates produce a uniform labelled coordinate 4-face: each unlabelled face has exactly `16 × 4! = 384` descriptions. Equivalently one can choose a face, then its root and roles as below. For a given configuration using fewer than four coordinates, the number of ways to pad it to four is constant. The distribution is **not** uniform on graph isomorphism classes, and the proof does not require it to be. Maximizing over every allowed face bounds the expectation for every possible induced distribution.

For an ordinary block, fix the actual root, not merely its isomorphism class, and independently draw two free direction sets of the prescribed size. Their flag vectors are deterministic functions of independent choices. Therefore their expected inner product is the squared norm of one conditional mean. No independence of edges, root bits, overlapping subgraphs, or random graph model is assumed. For a root that does not match the block use the zero vector and retain that root in the denominator. On conditioning on disjoint free choices one obtains precisely the labelled local experiment.

### Block inventory and ordinary products

Indices below are zero-based in certificate order. Columns are factor columns and, by an exact rank check, also rational ranks.

| Block | Rows × columns | Root / flag feature |
|---:|---:|---|
| 0 | 64 × 32 | Ordered anchored partial square, parallel root bits `00`; partial 3-cube extension |
| 1 | 56 × 32 | Same, bits `01`; the opposite ordering `10` contributes zero |
| 2 | 49 × 32 | Same, bits `11` |
| 3 | 45 × 10 | Full square, empty; full 3-cube extension |
| 4 | 117 × 10 | Full square, one edge; full 3-cube extension |
| 5 | 106 × 10 | Full square, two **adjacent** edges; full 3-cube extension |
| 6 | 60 × 10 | Full square, two **opposite** edges; full 3-cube extension |
| 7 | 95 × 10 | Full square, three edges; full 3-cube extension |
| 8 | 9 × 9 | Marked vertex; square through it on two unordered axes |
| 9 | 11 × 10 | Ambient edge, either bit; square on one extra axis, modulo reversing root endpoints |
| 10 | 105 × 10 | Ambient edge, bit 0; small rooted square and large 3-cube |
| 11 | 103 × 10 | Ambient edge, bit 1; small rooted square and large 3-cube |
| 12 | 245 × 10 | Marked vertex; small single edge and large 3-cube with marked-degree covariate |

| Blocks | Shared ambient data | Distinct flag directions | Union dimension | Samples per face | Collision probability |
|---|---|---|---:|---:|---|
| 0–2 | Base vertex, ordered grey and non-grey axes, four square vertices; the two grey root edges are unobserved | One further axis per partial 3-cube | 4 | 384 total before type filtering | `1/(n−2)` |
| 3–7 | Four vertices and two axes, with the full root square | One further axis per full 3-cube | 4 | 24 before type filtering | `1/(n−2)` |
| 8 | One vertex, no axes | Disjoint unordered pairs | 4 | `16 × 3 = 48` | `1 − (n−2)(n−3)/(n(n−1))` |
| 9 | Two endpoints and one axis | Two different single axes | 3 | `32 × 3 = 96` | `1/(n−1)` |

For 0–2, write the two 3-bit extension codes as `z0,z1`, with bits at positions 0,1,2 as in `PROOF.md`. If a layer's root edge is present then code 7 would complete a square. Thus `(8−b) z0 + z1` fits the stated rows. Discarding `10` without doubling `01` is legal: it inserts a zero vector for a labelled root, not a conditional renormalization. The four choices of grey direction each supply 96 of the 384 descriptions. For 3–7, the equivalence group is exactly the eight symmetries of the root square applied to both layers, not a swap of root and opposite face. Each root square has eight descriptions and the two extensions can be exchanged: `384/16 = 24`. For block 8, only swapping the axes preserves the specified marked origin. In block 9 the two edge states may share a matrix: different root states never pair.

### The mixed-size trap

Let the actual root have dimension `r=1` (edge) or `r=0` (vertex); put `m=n−r`, `k=2−r`. Fix its actual location and axes. Write `f_i` for the normalized small-flag row, `g_J` for the normalized large-flag row on a `(k+1)`-set. Choose a **uniform geometric** `k`-set `P` of outside axes; do not condition on its graph pattern. Write

\[
A=m^{-1}\sum_i f_i,\qquad C_P=(m-k)^{-1}\sum_{j\notin P} g_{P\cup\{j\}}.
\]

The single PSD quantity is \(\mathbb E_P\|A+C_P\|^2\). Given the root and `P`, two final extension choices for the large–large product are conditionally independent, with replacement. `A` does **not** depend on `P`: the small–small term marginalizes `P` away completely. In particular a small-flag index is initially uniform on *all* outside directions, including `P`. This is essential in the cross term. Each `J` is obtained exactly `k+1` ways, so it is uniform, independently of that small-flag index. The cross inner product can itself be negative; it is not a separate PSD block.

| Term | Deliberate overlap | Remaining distinctness test | Collision | Edge-root dimension / samples | Vertex-root dimension / samples |
|---|---|---|---|---|---|
| `ff` | Original root only | `i ≠ j` | `1/m` | 3 / 96 | 2 / 96 |
| `fg` | Original root only | `i ∉ J` | `(k+1)/m` | 4 / 96 | 4 / 64 |
| `gg` | Root **and** the `k` common axes `P`; the common face is a square | `i,j ∉ P`, `i ≠ j` | `1/(m−k)` | 4 / 96 | 4 / 96 |

In the last row the two large flags use `(r+k)+1+1=4` axes. For an edge, the shared square contains the entire root edge and one further axis; for a vertex it contains the marked vertex and two further axes. The code need not label the graph on that common face. The large flag's feature is simply a deterministic function of the copy with its specified original root. Omitting some root information from the *feature* cannot invalidate a square of conditional means. Edge large rows use the unrooted 3-cube class (under **ambient cube automorphisms**) with the root bit as block tag. Vertex large rows use that class and the degree at the **actual** marked vertex, capped at 2; the degree is not read at an arbitrary representative vertex.

For the edge, the three non-root axes supply 3 unordered `ff` pairs, 3 complement assignments for `fg`, and 3 shared-axis choices for `gg`, for each of 32 ambient edges. For the vertex the corresponding counts are `6,4,6`, for each of 16 vertices. In `gg` two distinct triples through the same vertex automatically have two axes in common. Symmetry renders the two orders of a diagonal inner product interchangeable; `fg` instead has the coefficient **2** from the square expansion. These counts are obtained from uniformly random distinct coordinate roles in the ambient cube. In particular, there is no requirement to realize two independent unconstrained vertex-rooted 3-cubes in a 4-cube.

### Finite error, signs, and linear identities

For **each** kind of product let `W` be its with-replacement expectation, `T` its good/distinct expectation and `H` the conditional collision expectation. Exactly

\[
W=(1-c)T+cH,\qquad |T-W|\le 2c M,
\]

where `M` bounds the absolute inner product. By Cauchy–Schwarz the largest normalized Gram diagonal suffices. For the mixed blocks apply the formula with respective coefficients `1,2,1`; only their **sum** with replacement has to be nonnegative. On uniform 4-faces the density has mean `p(G)`, hence `p(G) ≤ E s + error ≤ max s + error`. The direction of the inequality is correct. Uniform coordinate restrictions give nonincreasing extremal densities, so taking the limit proves the displayed claim.

As a quantitative cross-check, for all `n≥4` one can use the deliberately loose **explicit** error `6.63464752090462/(n−2)`. In units of `10^-14`, use the maxima of `diag(LLᵀ)` over the mutually exclusive partial types, full-square types, vertex, edge, mixed-edge types and mixed-vertex block:
`246275295083152, 55729545697417, 2287850765678, 8911926002, 36656637282, 2543410056532`. Multiply by `2 × (1,1,4,1,6,8)`, respectively, sum, and divide by `10^14`. The weights bound the corresponding collision probabilities times `n−2` (union bound for the vertex pair; the mixed weights include the cross coefficient). This error is for the limiting argument, not a tight small-dimension estimate.

There is **no independent signed linear adjustment in the certificate file**. Pointwise, if `P_i` hides axis `i`, then `Σ_i e(P_i)=3e(H)` and averaging `e(P_i)/24` yields `e(H)/32`. The two-grey-direction antisymmetry vanishes on summing both orders of every pair. For actual crossing completions, summing `φ(P_i)−φ(P_j)` over ordered distinct `i,j` also vanishes for every `φ`; each marginal appears three times on each side. The fixture verifier tested equality of the full multisets of labelled signatures, stronger than testing one set of coefficients. No claim about separately maximized hypothetical completions is needed.

## 2. Certificate arithmetic and supplied code

I parsed all 1,065 factor rows with row widths checked, rejected trailing data, and formed every Gram entry with arbitrary-precision integer dot products. The actual rational matrix is `Q=LLᵀ/10^14`, so `zᵀQz=||Lᵀz||²/10^14` identically. For the ranks in the table I performed Gaussian elimination on `L` modulo the prime 1,000,003. Full column rank there proves full column rank over the rationals. Only block 8 has rank equal to row count. No tolerance, numerical eigenvalue, optimizer output, or unverified SDP objective enters the audit.

Source crosswalk:

- `full.rs:44–98,126–135,255–299` implements layer-pair orbits, cross-edge legality and the minimum-projection filter. The predicate is sufficient: take the least index among a full graph's four projections and send that pair to its representative; ties repeat graphs but cannot delete an orbit. The independent enumeration did not use this predicate.
- `full.rs:137–169,238–245,260–264` implements the ordered partial flags. The partial density numerator `4S²(e(A)+e(B))` summed over four grey dimensions is `12S²e(H)`. The denominator is `384S²`, `S=10^7`.
- `extra.rs:103–170,172–231` uses the root-preserving groups and multipliers `16,8,4` for the full-square, vertex and edge products. `full.rs:188–214` computes row Gram products, not column Gram products.
- `hybrid.rs:55–94,103–152` assigns the root-bit/marked-degree rows, pairs the small flag with the **complementary** large flag locally, and selects off-diagonal multipliers `8,12` and diagonal multipliers `4`. Full square, vertex and edge multipliers are `384` divided by their sample count; mixed cross multipliers are twice this value.
- Original and independent Rust builds used `-C overflow-checks=yes`. The largest absolute factor entry is 6,423,410. Even the sum of absolute weighted score terms in the original numerator is bounded by **`12·32·10^14 + 4608·246275295083152 = 1173236559743164416`**, below `2^63`. Here 4,608 is the sum of the maximum sample weights: four ordinary families at 384 each and two mixed families at `4·384` each. The original score and Gram arithmetic use `i128`. The largest column count is 32. Counts up to `2^32` in the independent cardinality check are stored wider than `u32`. Packed 32-bit values are masks, not signed totals. Discovery-only file casts and float rounding are outside the proof path.

## 3. Independent exhaustive computation

`geometry.py`, `build.py`, `enumerate.rs` do not call or import the supplied verifier, scorer, optimizer, flag-index tables, or discovery caches. The only numerical proof input is the text certificate. Edges of the full cube are in natural endpoint order; coordinate **3** splits the two layers (the supplied mask packs crossings first). The small flag alphabets are reconstructed using orbit closure under generators. In particular the five full-square types were classified by actual edge incidences. Ordered/local embeddings are constructed from vertices and axes.

**Different scoring algorithm.** Each term has two flags that can be placed in two intersecting 3-faces of the 4-cube. Assign it equally among all ordered placements of its two flags in such faces. For each of the 24 unordered pairs of intersecting facets, reindex its union using a fixed coordinate convention. This union has only 20 edges. The builder checks that all 24 resulting lists of function pairs and rational coefficients are identical, comparing the entire feature tables. After collecting equivalent terms, one table has 89 products; an integer scale of 21 clears its denominators. Evaluate this table on every one of its `2^20` bit patterns. A complete score then requires 24 table lookups, division by 21 (checked exactly every time), and the direct edge-density term. Each term's assigned shares add to its initial weight by construction. `build.log` also records direct labelled-vs-table equality on 396 legal masks including the winner. The checked sum-of-absolute-term bound for building the table was `104280419826425136`; the 24-lookups total uses `i128`.

**Coverage.** In dimension 3, test duplicate common neighbours for all `2^12` masks: 2,902 survive, in 99 unrooted classes. Choose the first layer at its orbit minimum. Minimize the second layer under the remaining stabilizer and allow layer exchange on ties. This yields exactly one representative of each ordered-layer-pair orbit under the group of order 96. For each representative try **all 256** crossing masks, testing the resulting natural 32-bit graph against **all 24** four-cycle masks obtained from pairs of vertices at distance two. A simple cycle of length four in a hypercube must alternate two distinct coordinates, so these are all forbidden cycles. There were 23,085,824 trials, 13,150,453 survivors. Every survivor was scored. To restore labels, each fixed representative pair, across its entire collection of crossing masks, has weight `96/|Stab(pair)|`. No claim that individual complete-graph orbits all have this size is made.

| Check | Exact result |
|---|---:|
| Distinct partial pair orbits | 90,179 |
| Sum of their labelled pair weights | 8,421,604 = 2,902² |
| Scored partial-representative completions | 13,150,453 |
| Sum of weights over legal completions | 1,226,436,381 |
| Independent labelled count by 24-face inclusion–exclusion | 1,226,436,381 |
| Distinct full `Q4` orbits by Burnside | 1,233,723,264 / 384 = 3,212,821 |
| Maximum numerator, denominator `384·10^14` | 22,827,015,336,133,476 |
| Next **distinct** numerator, same denominator | 22,827,005,718,683,888 |
| Labelled maximizers | 192, all in one orbit |

The independent cardinality oracle uses one Boolean variable per edge cycle of a given cube automorphism. Each forbidden square specifies a set of variables that cannot all be 1; inclusion–exclusion counts the fixed square-free masks. The identity gives the labelled count; summing over all 384 automorphisms and dividing by 384 gives the full-orbit count, also agreeing with the number Baber reports in §4. `enumerate.log` includes the edge-count histogram (e.g. precisely eight 24-edge masks).

The maximizing natural mask is `0xd7ed36dd`, with **22** retained edges. In `(lower layer, upper layer, crossing vertex subset)` coordinates it is the submitted `(0x3ad,0xd7e,0xe7)`. Four partial-representative masks attain the maximum; all belong to its 192-element full orbit. The audit checked all 384 images of the witness. For a hand-checkable signed breakdown see `witness.log`: it starts with density numerator `26400000000000000` and lists all 19 component numerators. The original unchanged verifier also replayed successfully: it counted all 13,150,453 but scored 3,312,331 after its symmetry filter (`original.log`).

**All-score differential check passed.** In a separate copy I disabled the supplied checker’s pruning, kept its original scoring code, converted each packed graph to the independent edge order, and asserted equality of the two integer numerators *before* the maximum update. All **13,150,453 of 13,150,453 scores matched**, not just the winning score or the counts. `differential.py` records the instrumentation; `differential.log` records the successful run.

## 4. Ground-truth tests on actual graphs

`fixtures.py` reconstructs real edges from the supplied spin values or directly generates a layered or stress graph. The graph is rejected if a pair of vertices appears in the neighbourhood of two different vertices. The program then does **two distinct calculations**: (a) form every actual 4-face and evaluate its labelled local products, and (b) form ambient-root vectors over all outside directions, sum the with-replacement row vectors, and separately count the actual collision products. For every block, and individually for `ff`, `fg`, `gg`, `(W−cH)/(1−c)` agrees exactly with the local distinct value before its stated multiplicity. The squared mixed vector is also computed directly for every root and `P`, independently checking the expanded sum. Totals over vertices and faces use arbitrary-precision arithmetic; local bounded integer operations require no floating point. The linear projection and density identities are checked on the faces themselves.

| Graph | Edges | 4-faces | Exact mean score |
|---|---:|---:|---:|
| `Q4` fixture | 24 | 1 | `237781118894787/400000000000000` |
| `Q5` fixture | 56 | 10 | `7133430502749239/12000000000000000` |
| `Q6` fixture | 132 | 60 | `684016377584075261/1152000000000000000` |
| `Q9` fixture | 1,532 | 4,032 | `45751710563051030801/77414400000000000000` |
| Layered `Q7` | 224 | 280 | `928120153323113/1600000000000000` |
| Layered `Q10` | 2,560 | 13,440 | `928120153323113/1600000000000000` |

Four more adversarial fixtures passed: an irregular greedy maximal `Q6` with 115 edges, a sparse `Q5` with 12 edges, the empty `Q4`, and the maximizing `Q4`. On the greedy graph **all 13** with-replacement blocks are strictly positive, so that test does not pass by zeroing out any one block. On `Q9`, mixed vertex block 12 gives `6712400035814219/15052800000000000000 > 0` with replacement but `−6826632132308699/3870720000000000000 < 0` with the three prescribed distinctness conditions. The exact correction reconciles them. The CSV `moments.csv` contains all **190** graph/block/term records, including the collision probability and conditional collision moment, not just the aggregate score.

## 5. Ancillary claims, comparison and reproducibility

The spectral/parity note is not an input to the bound. The trace formula follows because between two distinct vertices there is at most one two-step path. Summing the squared diagonal entries of `M²` gives `Σd²`; off the diagonal, summing gives `Σd(d−1)`, for every signing. A `Q3` has either zero or two opposite parity disagreements because the mod-2 sum over its bounding faces vanishes. In the changing case at least two of its six faces are even, and the resulting edge upper bound is `(2·2+4·3)/2=8`. In the ancillary influence argument the initial-segment recursion gives `min(6t,1)` in the first induction interval and `min(4t,2−2t)` in the second, as claimed. The integer choice `ceil(sqrt(6/B))` is at least 3 for `0<B≤1`; if it exceeds `n`, use `B<6/n²`. These steps do not require the certificate or add an assumption to it.

`side.py` independently multiplied unsigned, Huang-signed and random-signed adjacency matrices, tested the directional sign identities and influence bound, and counted parity-changing 3-cubes on all 2,902 square-free 3-cube masks and the six requested fixtures. Their fourth traces were `240,688,1944,33656,3136,51200`. For a non-flat test the irregular 115-edge 6-cube had **103** changing 3-cubes. The ancillary 19-edge mask `0x71eaee96` is indeed edge-maximal, with two empty squares, one opposite-two square, and three changing 3-cubes. See `side.log`.

Baber's [Theorem 4.1](https://arxiv.org/html/1201.3587v2) states `0.60318`. I downloaded the [arXiv v2 source archive](https://arxiv.org/src/1201.3587v2) into memory and read the header of `PartialB.txt` (`baber.log`). Its unrounded reference bound is `301586536980923388627719173/500000000000000000000000000`. The decrease from that value is exactly **0.008719549583370839755438346**; the decrease from the truncated `0.603173` is **0.0087194756215240625**. The maintained [Erdős #86 entry](https://www.erdosproblems.com/86) lists Baber's upper bound. The comparison with Baber is verified; absolute worldwide priority cannot be established by enumerating graphs or by checking those sources. This improves an asymptotic upper bound and leaves the conjectured `1/2` open.

A targeted arXiv title/abstract search covering 2013 through 2026-11-26 returned 14 records; none of their abstracts reports a competing asymptotic upper bound for this problem. The exact query and results are in `literature.py` and `literature.log`. In particular, [Zhou et al.](https://arxiv.org/abs/2611.27284) concern the finite seven-cube, and [Pejić](https://arxiv.org/abs/2608.12237) concerns `C10`.

### Replay in this audit directory (PowerShell)

```powershell
python -B build.py
rustc --edition 2021 -O -C overflow-checks=yes enumerate.rs -o enumerate.exe
.\enumerate.exe
python -B fixtures.py
python -B side.py
python -B differential.py
```

The first three lines alone rebuild the independent exhaustive bound from the text factor file, without executing any supplied code. `fixtures.py` additionally reads `fixtures.json`. `side.py` checks the ancillary trace and parity claims. `differential.py` is an additional comparison using an instrumented copy of the author's checker in the audit directory; it is not a dependency of the independent verifier. Tested with Python 3.11.9, NumPy 2.2.6, Rust 1.93.1 on x86-64 Windows. Only the ancillary signed sparse-matrix test uses SciPy (1.15.2). No software was installed.
