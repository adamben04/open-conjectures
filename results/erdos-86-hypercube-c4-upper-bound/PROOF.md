# Erdős #86: a full-Q4 integer certificate below 0.595

Let `p_n = ex(Q_n,C4)/(n 2^(n-1))` and `p_* = lim p_n`. The limit exists since a uniform coordinate face preserves expected density, so `p_n` is nonincreasing. The best certificate, `certificate.txt`, proves

\[
p_*\le \frac{22827015336133476}{38400000000000000}
     = \frac{1902251278011123}{3200000000000000}
     = 0.5944535243784759375 < 0.594454.
\]

The exact improvement over the supplied `0.601819205010899...` benchmark is `70710534071263/9600000000000000` (about `0.00736568`). These are **asymptotic** bounds; the classical layer construction still gives the lower bound `1/2`. The `1/2` conjecture remains open.

## 1. Compatibility, not independently optimized completions

The historical partial-Q4 certificate hides one direction. For a full `H ⊂ Q4`, average the four partially observed edge densities and the three historical PSD contributions (Baber's partial-square-root flags), evaluated with each direction hidden. The densities average to `e(H)/32`. Baber's two-hidden-direction linear term cancels, by pairing each ordered pair with its transpose. If the crossing-envelope maxima are replaced by the corresponding **actual** crossing completion, all of their signed differences cancel as well: each marginal is counted equally often on both sides. Thus the original integer Gram factors alone give a valid score on a single full `Q4`; this score need not optimize each completion separately.

With no new PSD terms, the integer factors in `baseline.txt` give a maximum of `23109824761430708/38400000000000000 = 0.601818353162...`. Simultaneous completion is only a small improvement with the old factors. The large improvement comes from reoptimizing the old factors along with the additional full-observation terms below.

## 2. A full-Q4 score and four independent-extension arguments

On a random root in `G ⊂ Q_n`, let `v(F)` be an arbitrary vector attached to an extension flag. Draw two extension-direction sets independently from the directions outside the root, and in the vertex case take sets of size two. Given the root, the expectation of the inner product of the two vectors is the squared norm of their common mean. This requires **independent directions**, not independent edge configurations. If the direction sets are disjoint, their union spans precisely the desired local glued configuration. The conditioning costs only `O(1/n)`: if the collision probability is `c_n` and every such inner product has magnitude at most `M`, then the average conditioned on disjointness is at least `-c_n M/(1-c_n)`.

The first four contributions to the score `s(H)` are as follows. In every case the vectors are rows of the block factor, divided by `S=10^7`. An unmatched root type is encoded by the zero vector.

1. **Partial square, with one direction grey (three blocks of dimensions 64, 56, 49).** A root is an ordered anchored square with grey direction `g`, other direction `r`, and basepoint `u`. The two parallel `r`-edges give bits `a=x_r(u)` and `b=x_r(u+g)`, where `x_r` is the edge indicator. For ordered type `(a,b)=(1,0)`, use zero. The other types use block `a+b`. An extension direction `i` sees the three additional edge bits `(x_i(w), x_i(w+r), x_r(w+i))` in each layer `w=u,u+g`, encoded as integers `f_0,f_1` with those three bits at positions `0,1,2`. The flag index is `(8-b) f_0 + f_1`. A fully retained square is forbidden, so in the layer with root bit one index `7` cannot occur. Average over the 16 basepoints and 24 ordered lists `(g,r,i,j)`: this is the local average with denominator `384`. In `Q_n` the collision probability is `1/(n-2)`.
2. **Full square (five blocks of dimensions 45, 117, 106, 60, 95).** The root is a full ambient square and the flag is a full `Q3` meeting the root at one face. Quotient by the eight automorphisms of the root square extended to both layers, without swapping the root with its opposing face. Separate the five possible root shapes. Each `Q4` has 24 root squares, each with a unique unordered pair of extension directions. The mean is over 24 products. The collision probability is `1/(n-2)`.
3. **Vertex root (one block of dimension 9).** A flag is the full square on an unordered pair of directions through a specified vertex; quotient by swapping the two directions, not by translation. Each `Q4` has 16 vertices and three unordered partitions of the four directions into two pairs. The mean is over 48 products. The collision probability in `Q_n` is `1 - (n-2)(n-3)/(n(n-1))`.
4. **Edge root (one block of dimension 11).** A flag is a full square on the root edge and one extension direction; quotient by reversing the root edge but not by swapping the root and its parallel counterpart. A `Q4` has 32 root edges and three unordered pairs among the remaining directions. These products each use only a `Q3`; the fourth ambient dimension is unused and does not change the uniform distribution. The mean is over 96 products. The collision probability is `1/(n-1)`.

Thus `p_n <= max_H s(H) + O(1/n)`, and `p_* <= max_H s(H)`. Here `H` runs over the full square-free subgraphs of one `Q4`. The only features of the factors used in this argument are that they are real and their products are inner products. There is no numerical PSD test or numerical optimality assumption. Without the mixed-size flags below, the factors in `candidate.txt` give an intermediate bound of `0.5946771476394790625`.

### Mixed-size flags via a conditioned overlap

There is a way to include full `Q3` flags rooted at a vertex or edge **without** needing to check `Q5` or `Q6`. Fix such a root. Write `m` for the number of directions outside it. Let `f_i` be a vector of the flag on one extra direction, and let `g_J` be a vector of the flag on a set `J` of `k+1` extra directions. Use `k=1` for the shared-edge root (flag dimensions `2,3`), and `k=2` for the shared-vertex root (flag dimensions `1,3`). For each uniform `k`-set `P` of outside directions, put

```
A = (1/m) sum_i f_i,
C_P = (1/(m-k)) sum_(j notin P) g_(P union {j}).
```

The average of `||A+C_P||²` is nonnegative. Expanding it and conditioning each term on the indicated distinctness gives:

| term | constraint | dimensions observed |
| ---- | ---------- | ------------------- |
| `⟨f_i,f_j⟩` | `i ≠ j` | root dimension + 2 |
| `2⟨f_i,g_J⟩` | `i ∉ J` | root dimension + `k+2` = 4 |
| `⟨g_(P+i),g_(P+j)⟩` | distinct `i,j ∉ P` | root dimension + `k+2` = 4 |

The discarded terms have probabilities `1/m`, `(k+1)/m`, and `1/(m-k)`, respectively. For any bounded random variable `|X| <= M`, changing its mean by conditioning away an event of probability `c` changes it by at most `2Mc`. Thus the sum of these local contributions, including the factor of two on the mixed term, is asymptotically nonnegative. The key distinction from ordinary disjoint gluing is that the **two large flags share some extension directions deliberately** in the diagonal term: the shared set is precisely the set `P` conditioned on in the square of a mean.

For the mixed-size edge-root terms, split by root edge bit. Use the root-reversal classes of `Q2` for `f` and the unrooted isomorphism class of a `Q3` for `g` (root edge bit retained as block tag). This gives blocks of dimensions `105` and `103`. Each of the three product averages in a local `Q4` has `32*3=96` samples; the mixed term then has coefficient two. For the mixed-size vertex-root term, `f` is indexed by the root-edge bit and `g` by the pair `(unrooted Q3 class, minimum of 2 and the degree at the marked vertex in that Q3)`. This is a block of dimension `245`. There are `16*6=96` samples for each diagonal average and `16*4=64` for the mixed average. Within each combined block, `f` labels come first and `g` labels are ordered by the first labelled mask realizing them.

## 3. Exact enumeration and verification

- Enumerate all `2^12` labelled subgraphs of `Q3`; exactly 2,902 avoid its six squares. Enumerate pairs `(A,B)` up to simultaneous coordinate permutations/translations (48 maps) and exchange of the two layers. This gives 90,179 orbits. The Rust verifier marks their entire orbits directly, independently of any old index tables.
- A completion consists of the retained cross-edges at a vertex subset `T ⊂ V(Q3)`. A new square occurs exactly when both ends of a retained edge of `A ∩ B` belong to `T`. Test all 256 `T` for each pair and reject these — exactly 13,150,453 completions pass.
- Each full graph is represented by at least one of the enumerated completions when its hidden direction is chosen to minimize the orbit index among its four projections. The score is invariant under ambient cube automorphisms, so it suffices to score such completions. Ties and symmetries can cause repeats (3,312,331 scores including repeats).
- An edge mask in a flag is ordered by ascending basepoint and then ascending direction, including only edges with zero in that direction at that basepoint. An orbit is identified by its least mask; indices start at zero in each block, in order of increasing least mask. The full square blocks use root shape order: empty, one edge, two adjacent, two opposite, three edges.
- Write every factor as an integer matrix `L`. The rational Gram matrix is exactly `L L^T / S^2`. Use common denominator `384 S^2`; the density numerator is `12 S^2 e(H)`, and each inner-product numerator has multiplier `1`, `16`, `8`, or `4`, according to the first four averages above. The mixed-size diagonal terms have multiplier `4`; the mixed-size off-diagonal terms have multipliers `8` (edge) and `12` (vertex). All arithmetic affecting the verification is exact checked integer arithmetic. The numerical search and large caches are not part of verification.

### Replay

In this directory:

```powershell
rustc --edition 2021 -O -C overflow-checks=yes full.rs -o verify.exe
.\verify.exe certificate.txt - - hybrid
python -B red_team.py certificate.txt 22827015336133476 3ad d7e e7 --hybrid
python -B trace_checks.py
```

The SHA-256 of `certificate.txt` is `08e48387ad13f87c5f5f984a71ee121a26d0ec9e6905a5fac98aff834e2f56b8`. The independent Python audit computes the maximizing mask's score using explicit labelled embeddings instead of the Rust orbit and extraction tables. It also checks square-freeness by duplicate common-neighbour detection, and compares the empirical Q4 score to the independent-extension and mixed-size moments with diagonal/overlap corrections on `Q4` (24 edges), `Q5` (56), `Q6` (132), `Q9` (1532), and layered `Q7` and `Q10`. The fixture masks are included via `fixtures.json`; there are no external file dependencies for replay. Positive independent-copy moments do not require positive *disjoint-copy* moments on the small fixtures.

`optimize.py` is numerical discovery code only. It uses a smooth maximum on an active set of graphs, repeatedly scanning the full completion list for violated rows. The Gram factors are rounded to integers and then verified without trusting the optimizer. To regenerate discovery caches, run `verify.exe baseline.txt full_rows.bin flag_rows.bin`, then compile and run `extra.rs`, then run `verify.exe hybrid-dump`. Discovery runs were `python -B optimize.py baseline.txt candidate.txt 190` and `python -B optimize.py candidate.txt hybrid_candidate.txt 190 --hybrid`. The caches are not required to reproduce the theorem.

## Search directions not certified here

The full-square flags here identify extensions under the root-square symmetry group. This captures the invariant functions on the flags, but squaring an oriented flag function and then averaging orientations also produces a valid SOS. The nontrivial representation spaces of the root stabilizers are natural additional blocks. The mixed-size construction likewise permits much finer marked `Q3` covariates than the unrooted shape and capped degree used here. Both changes preserve the same exact full-`Q4` completion oracle. A true `Q5` extension oracle could add information beyond this entire cone, at a higher enumeration cost. No bound below `0.59` is established in this package.
