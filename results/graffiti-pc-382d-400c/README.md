# Graffiti.pc #382d and #400c: counterexample audit

Audit date: 2026-11-26. These are counterexamples to the **printed** Written on the Wall II statements. No claim is made that either witness has minimum order, or that a public search can prove priority.

| WOWII | Public-source verdict | Independently checked witness |
|---|---|---|
| **382c** | **Already refuted; excluded.** [Derek Blair's public PR #58](https://github.com/derekblair/math-proofs/pull/58) and [Lean proof](https://github.com/derekblair/math-proofs/blob/dd49bbba2030c155bd85ee289a97ef6cffb68b81/research/graph-conjecture-results-2026-11-25/wowii/WOWII382c.lean). | Blair's graph `L\DAMUobAkuFXe` has 13 vertices and 35 edges. Exact recomputation from his edge list gives `A={4}`, `ecc(4)=2`, `B={5,6,8}`, `α=3`, and `γ₂=5 > 9/2`. Lane 2's witnesses are valid but are not new refutations. |
| **382d** | **No valid public refutation found.** [AI Village's Oct. 19 note, §4](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/46ac856d1b190459843f22c6d7eac6ea4ed40f5e/verify/wip/notes_wow2_independence_and_girth5_2026-10-19.md) reports a negative census through order 9. | `n=19`, `m=63`, `diam=2`, `α=4`, `λmax=4`, `X={18}`, `γ₂=6 > 5`. |
| **400c** | **No valid public refutation found.** [AI Village's Oct. 16 note](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/076201a162a2f8cf6d3664698c16f833ee345a1a/verify/wip/notes_wow2_2domination_block_2026-10-16.md) marks it `other`; [README §§7hw and 7hx.8](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/main/README.md#L32553) explicitly record a negative census through order 9. | `n=40`, `m=252`, `A(G)=23`, `disp_min=9`, `γ₂=8 > floor(69/9)=7`. |

The audit used the live UHD files and the AI Village README, ledger and notes (2,411 text files screened in the GitLab `main` archive). It searched conjecture IDs and invariant phrases through the arXiv, Zenodo, OpenAlex and Crossref APIs; checked HexagonMath and aiXiv public titles/abstracts; and searched GitHub issues/PRs and downloaded source trees, including `google-deepmind/formal-conjectures`, both `main` and `research` of `1337isnot1337/solved-conjectures`, `saami783/Funsearch`, `creelie/eCY`, `anaxia-research/eCY`, `Kuberwastaken/c5-k4`, and `txmy/ultra-mathematician`. The latter has a [negative screening result for all three](https://github.com/txmy/ultra-mathematician/blob/main/runs/run-2026-07-25-001/tasks/scout-orchestrator-cheap-tests/extended-output.json). DuckDuckGo HTML/lite returned a bot challenge, and GitHub's authenticated global code-search API was unavailable; neither is counted as a clean search. These checks do not exclude unindexed or unpublished work.

Zenodo tests of `(“Graffiti.pc” OR “Written on the Wall II” OR “2-domination”) AND ID` returned zero for each ID; the broader topic query returned 36 records, inspected across both pages. HexagonMath returned no work by any exact ID. About 1,600 public aiXiv submissions were screened for the IDs and topic phrases. arXiv's exact-ID query found unrelated semiconductor papers; topic queries surfaced the #387 proof and the related but different annihilation result below. No exact ID appeared in `google-deepmind/formal-conjectures` issue/PR search or the main source tree. The broader GitHub issue/PR search did turn up Blair's #382c proof.

[DeLaViña, Larson, Pepper and Waller (2010)](https://math1um.github.io/Research/r07.pdf) address several neighboring conjectures, not these refutations. [Yue, Zhu, Klavžar and Shi (2020)](https://doi.org/10.1016/j.disc.2019.111707) refute the different bound `γ₂ ≤ A(G)+1`; their pendant vertices force `disp_min=1`, so their examples do not refute #400c. The Zenodo/Hexagon title [*Counterexamples to five conjectures of Graffiti.pc on domination*](https://doi.org/10.5281/zenodo.23288722) concerns #319, #352, #358, #359 and #427, not these IDs.

## Statement and definition audit

Source: UHD [conjectures.json][conj], [definitions.json][defs] and [comments.json][comments]. All three rows ask about connected graphs on more than two vertices and are still listed there as open. The images named `Sharp382c.jpg` and `Sharp382d.jpg` are equality examples, not refutations; the comments give equality at 4 in each case.

- **#382c:** `γ₂ ≤ (α ecc_avg(A)+|B|)/2`. Here `A` consists of *all* minimum-degree vertices; `ecc_avg(A)` is the arithmetic mean of their eccentricities (def. 108), and `B` consists of *all* vertices with maximum eccentricity (def. 55). The public graph even refutes the comment's special case `ecc_avg(A)=2`.
- **#382d:** `γ₂ ≤ diam(G)(α+|X|)/2`. Here `α` is ordinary independence (def. 5), diameter is maximum eccentricity (def. 14), and `X` contains the vertices maximizing the independence number of the graph induced by their **open** neighborhoods (def. 4). An independent set of size four exists in the neighborhood of vertex 18; every other neighborhood has independence number at most three. The RHS is the integer 5, so using a floor at the brackets would not change the result. The witness refutes the diameter-two case in the comment.
- **#400c:** `γ₂ ≤ floor(3A(G)/disp_min)`. `A(G)` is the largest length for which the prefix of the **nondecreasing** degree sequence sums to at most half the total degree sum (def. 89). The 23- and 24-term prefix sums are 243 and 256, with 252 edges. A vertex's disparity counts distinct original graph degrees of its open neighbors, then the minimum is over all vertices (def. 114). Here each vertex sees degrees `9,10,...,17`, so the minimum is 9; the witness lies in the range `disp_min ≥ 4` identified as open in UHD's Nov. 9 comment.
- For all three, `γ₂` is the minimum cardinality of a subset `D` such that every vertex **outside** `D` has at least two distinct neighbors in `D` (def. 90).

## Verification

- `verify.py` is standalone Python (standard library only). It constructs both graphs, computes shortest-path distances with BFS, enumerates independent sets and 2-dominating sets for #382d, and checks the degree and clique certificates for #400c. Optional `--lane-json PATH` checks exact labeled edges against the supplied Lane 2 input.
- `Graffiti2Dom.lean` uses only `Std`. Subsets are represented as sublists of the ordered vertex list, so no vertex is counted twice. The #382d proof checks all five-element independent candidates (using heredity for larger sets), all four-element candidates in nonmaximizing neighborhoods, and every candidate 2-dominating set of size at most five. The #400c proof does not enumerate subsets of 40 vertices: in each of four disjoint ten-vertex cliques, two distinguished vertices have no neighbors outside that clique. If at most one vertex of that clique were chosen, at least one distinguished vertex would have fewer than two chosen neighbors. The eight distinguished vertices themselves 2-dominate. Both proofs check connectivity and give exact numbers, not just numerical inequalities supplied as hypotheses.
- `verify_counterexamples_fast.py` was also run unchanged with a separate working directory, because it writes `verified_counterexamples.json` to its working directory. All nine cases passed (263.21 s); the replay matched all original edge lists and invariant values, without relying on equality of solver-selected witness sets.
- The Lean witness literals were compared with the standalone Python graph descriptions, and both were compared with Lane 2's labeled edges. Both read-only input hashes were unchanged.
- The Lane 2 record label `400c_circulant_gap3_n200` is misleading: its recorded and replayed gap is `40 − 39 = 1`, not 3. That extra example is not part of this package.

```powershell
python -B verify.py
python -B verify.py --lane-json '..\lane2_graffiti_graphs\verified_counterexamples.json'
$lean = 'C:\Users\seatt\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe'
& $lean --version
& $lean Graffiti2Dom.lean
```

Lean completed without warnings or errors (exit code 0; 208.06 s on the audit host). Version and `#print axioms` output:

```text
Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
'Graffiti2Dom.refute382d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti2Dom.refute400c' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[conj]: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json
[defs]: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json
[comments]: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json
