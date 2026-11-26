# Minimal 5- and 6-Vertex Looped Counterexamples for Problems 11.1 and 11.2 of Kirillov–Nenashev–Shapiro–Vaintrob (`arXiv:2609.07728v2`)

This standalone verification package provides three explicit, small counterexample pairs (on $n = 5$ and $n = 6$ vertices, each with $m = 8$ total edges) settling the **looped** versions of **Problems 11.1 and 11.2** of:

> Anatol Kirillov, Gleb Nenashev, Boris Shapiro, and Arkady Vaintrob,  
> *"The Loopy Polynomial: from Tutte's Universal $V$-Function to Bizonotopal Geometry"*,  
> [`arXiv:2609.07728v2`](https://arxiv.org/abs/2609.07728) (18 Oct 2026; v1 submitted 7 Sep 2026).

All claims are independently verified by:
1. A **standalone pure Lean 4.36.0** formalization (`LoopyCounterexamples.lean`) using `Init`/`Std` only — **zero Mathlib dependency, zero `sorry`, zero `native_decide`, standard axioms only**.
2. A **standard-library-only exact Python verifier** (`verify_final_counterexamples.py`) implementing two completely independent exact algorithms over $\mathbb{Z}$ (literal loopy deletion–contraction of Definition 1.1, and literal spanning-forest / spanning-subgraph expansions of Eq. 1.3, 5.10, 6.1, 6.4, 6.8, 6.10).

---

## Scope & Honest Prior-Art Summary

### What remains OPEN
- **Conjecture 8.1**: whether $\mathcal{L}_G = \mathcal{L}_H \iff U_G = U_H$ for **simple** graphs.
- **Problem 11.1 (loopless multigraphs)**: whether $\mathcal{L}_G = \mathcal{L}_H \implies \widehat{\mathcal{L}}_G = \widehat{\mathcal{L}}_H$ for **loopless** multigraphs.
- **Problem 11.2 (loopless multigraphs)**: whether $\mathcal{L}_G$ determines Crew's generalized degree polynomial $\mathsf{GD}_G$ on **loopless** multigraphs.

### What is settled negatively (graphs with loops)
Under the paper's conventions (*"by 'graph' we understand a finite undirected multigraph; loops and multiple edges are allowed unless explicitly stated otherwise"*), Section 11.1 poses:
- **Problem 11.1**: *"Does the implication $\mathcal{L}_G = \mathcal{L}_H \Longrightarrow \widehat{\mathcal{L}}_G = \widehat{\mathcal{L}}_H$ hold for all loopless multigraphs? More generally, when does $\mathcal{L}$ determine $\widehat{\mathcal{L}}$ if loops are allowed?"*
- **Problem 11.2**: *"Does $\mathcal{L}_G$ determine the generalized degree polynomial $\mathsf{GD}_G$?"*

Our three witnesses show that as soon as loops are allowed:
1. **$\mathcal{L}_G$ does NOT determine $\widehat{\mathcal{L}}_G$ (equivalently $U_G^{\mathrm{ext}}$ or $\eta_G^{\mathrm{ext}}$)** — already at $n = 5$ vertices (Witnesses 1 & 2) and at $n = 6$ vertices with simple non-loop edges and a single loop (Witness 3).
2. **$\mathcal{L}_G$ does NOT determine $\mathsf{GD}_G$** (Problem 11.2, graphs with loops) — already at $n = 5$ (Witnesses 1 & 2) and $n = 6$ (Witness 3).
3. **$\mathcal{L}_G$ does NOT determine Tutte's universal $V$-function $\mathcal{V}_G$** — all three witnesses have $\mathcal{L}_{G_1} = \mathcal{L}_{G_2}$ yet $\mathcal{V}_{G_1} \ne \mathcal{V}_{G_2}$ (resolving the looped analogue of the question at the end of Section 11.1).
4. **$\mathcal{L}_G$ does NOT determine $U_G$ (equivalently $\mathsf{XB}_G$ or $\eta_G$)** — Witnesses 1 and 3 give the converse to Example 8.14 (which had $U_{G_1} = U_{G_2}$ and $\mathcal{L}_{G_1} \ne \mathcal{L}_{G_2}$).
5. **Even knowing BOTH $\mathcal{L}_G$ and $U_G$ (and the underlying tree $P_5$) does NOT determine $\widehat{\mathcal{L}}_G$, $\mathcal{V}_G$, or $\mathsf{GD}_G$** — shown by Witness 2 ($P_5$ with two non-isomorphic loop assignments).
6. **$\mathcal{L}_G$ does NOT determine the bivariate Ising polynomial $Z(G, x, y)$** — shown by Witness 3 ($n = 6$, simple non-loop part + 1 loop).

Consistent with the affirmative resolution of Problem 11.3 (v1 Problem 11.4), every witness pair shares the exact same degree sequence (and even the same joint $(\ell_G(v), \delta_G(v))$ multiset).

### Prior Art Audit (as of November 26, 2026)
- **arXiv / Zenodo / OpenAlex / Crossref**: `arXiv:2609.07728v2` (Oct 18, 2026) remains the latest version; no subsequent arXiv preprint, Zenodo dataset, or journal article resolves Problems 11.1 or 11.2. Neither `1337isnot1337/solved-conjectures` nor `google-deepmind/formal-conjectures` contains any entry on `2609.07728`.
- **GitHub prior art (`the-omega-institute/trureturing`, PR #8604, Sept 18, 2026)**: Prior to `2609.07728v2`, the repository `the-omega-institute/trureturing` (Issue #8595 / PR #8604, `D5/S3/Factorization/Combinatorics/LoopyGeneralizedDegree.lean`) posted a Mathlib-dependent Lean 4 refutation of v1 Problem 11.3 (= v2 Problem 11.2) for graphs with loops via an **8-vertex tree pair with 1 loop**:
  - $G$: non-loop edges `[(0,1),(0,5),(1,2),(1,4),(2,3),(5,6),(5,7)]`, 1 loop at vertex `1`;
  - $H$: non-loop edges `[(0,1),(0,4),(0,7),(1,2),(2,3),(4,5),(4,6)]`, 1 loop at vertex `4`.
  They explicitly noted they only enumerated single-loop trees (where $n = 8$ is minimal) and did not check multiple loops, parallel edges, or cycles. (In PR #8244, Sept 16, 2026, the same repository also proved v1 Problem 11.4 = v2 Problem 11.3 affirmatively via the specialization $x_r = [2r+1]_t$.)
- **What this package contributes beyond the 8-vertex tree pair**:
  1. **Smaller vertex counts ($n = 5$ and $n = 6$, down from $n = 8$)**: Witnesses 1 and 2 have only 5 vertices (an exhaustive check of all 1,377 non-isomorphic looped multigraphs on $n = 4$ with $m \le 8$, edge multiplicity $\le 3$, and $\ell(v) \le 3$ finds zero $\mathcal{L}$-collisions), and Witness 3 achieves $n = 6$ with simple non-loop edges and a single loop.
  2. **Separation of Tutte's universal $V$-function $\mathcal{V}_G$**: The 8-vertex tree pair satisfies $\mathcal{V}_G = \mathcal{V}_H$, whereas all three witnesses here satisfy $\mathcal{L}_{G_1} = \mathcal{L}_{G_2}$ and $\mathcal{V}_{G_1} \ne \mathcal{V}_{G_2}$.
  3. **Same underlying tree and simultaneous $\mathcal{L} + U$ collision (Witness 2)**: Witness 2 lies on the single tree $P_5$ and satisfies both $\mathcal{L}_{G_1} = \mathcal{L}_{G_2}$ and $U_{G_1} = U_{G_2}$ while still separating $\widehat{\mathcal{L}}$, $U^{\mathrm{ext}}$, $\mathcal{V}$, and $\mathsf{GD}$ — with a 4-line hand-verifiable explanation via homometric compositions.
  4. **Zero-dependency standalone Lean 4 verification** covering all invariants ($\mathcal{L}$, $\widehat{\mathcal{L}}$, $U^{\mathrm{ext}}$, $U$, $\mathcal{V}$, $\mathsf{GD}$, Ising $Z$) and explicit non-isomorphism proofs $G_1 \not\cong G_2$.

---

## Summary of the Three Witnesses

| Property | Witness 1 | Witness 2 | Witness 3 | Prior 8v tree (`trureturing`) |
| --- | :---: | :---: | :---: | :---: |
| Vertices $n$ | **5** | **5** | **6** | 8 |
| Total edges $m$ | **8** (7 non-loop + 1 loop) | **8** (4 non-loop + 4 loops) | **8** (7 non-loop + 1 loop) | 8 (7 non-loop + 1 loop) |
| Parallel non-loop edges | 1 double edge | **None** (tree $P_5$) | **None** (simple non-loop) | None (trees) |
| Loops per graph | **1** | 4 | **1** | 1 |
| Underlying loopless graphs iso? | No | **Yes ($P_5$)** | No | No |
| Degree sequence $d(v) = \delta(v) + 2\ell(v)$ | `(1,2,3,4,6)` | `(1,2,3,4,6)` | `(1,2,2,3,3,5)` | `(1,1,1,1,2,2,3,5)` |
| $\mathcal{L}_{G_1} = \mathcal{L}_{G_2}$ | **Equal** (21 terms) | **Equal** (12 terms) | **Equal** (23 terms) | Equal (25 terms) |
| $\widehat{\mathcal{L}}_{G_1}$ vs $\widehat{\mathcal{L}}_{G_2}$ | **Distinct** (8 diffs) | **Distinct** (6 diffs) | **Distinct** (10 diffs) | Distinct |
| $U_{G_1}^{\mathrm{ext}}$ vs $U_{G_2}^{\mathrm{ext}}$ | **Distinct** (11 diffs) | **Distinct** (32 diffs) | **Distinct** (19 diffs) | Distinct |
| $U_{G_1}$ vs $U_{G_2}$ | **Distinct** (6 diffs) | **Equal** | **Distinct** (9 diffs) | Distinct |
| $\mathcal{V}_{G_1}$ vs $\mathcal{V}_{G_2}$ | **Distinct** (4 diffs) | **Distinct** (4 diffs) | **Distinct** (4 diffs) | Equal |
| $\mathsf{GD}_{G_1}$ vs $\mathsf{GD}_{G_2}$ | **Distinct** (16 diffs) | **Distinct** (16 diffs) | **Distinct** (24 diffs) | Distinct |
| Ising $Z_{G_1}$ vs $Z_{G_2}$ | Equal | Equal | **Distinct** (12 diffs) | Distinct |

---

## Explicit Graph Data and Separating Monomials

### Witness 1 ($n = 5$, $m = 8$: 1 double edge, 1 loop)
- **$G_1$**: non-loop edges `[(0,1), (1,2), (1,3), (1,4), (2,3), (2,3), (2,4)]`, loops `(0, 0, 1, 0, 0)`.
- **$G_2$**: non-loop edges `[(0,1), (1,3), (1,3), (1,4), (2,3), (2,4), (3,4)]`, loops `(0, 1, 0, 0, 0)`.
- **Non-isomorphism**: In $G_2$, the unique looped vertex (`1`) is adjacent to the unique non-loop leaf (`0`); in $G_1$, the unique looped vertex (`2`) is not adjacent to the unique non-loop leaf (`0`).
- **Common loopy polynomial** (21 monomials):
  $$\mathcal{L}_{G_1} = \mathcal{L}_{G_2} = x_8 + t x_0 x_7 + 3t x_7 + 4t^2 x_0 x_6 + 5t^2 x_6 + t^3 x_0^2 x_5 + 8t^3 x_0 x_5 + t^3 x_1 x_4 + t^3 x_2 x_3 + 4t^3 x_5 + 4t^4 x_0^2 x_4 + 2t^4 x_0 x_1 x_3 + 8t^4 x_0 x_4 + 2t^4 x_1 x_3 + 2t^4 x_2^2 + t^5 x_0^3 x_3 + 6t^5 x_0^2 x_3 + 7t^5 x_0 x_1 x_2 + 3t^6 x_0^3 x_2 + 3t^6 x_0^2 x_1^2 + t^7 x_0^4 x_1.$$
- **Explicit separating coefficients**:
  - $[u_{1,0}\,u_{1,1}\,u_{3,0}]\,\widehat{\mathcal{L}}$: $3$ vs $2$
  - $[z_{1,0}^2\,z_{3,1}]\,U^{\mathrm{ext}}$: $17$ vs $18$
  - $[y\,z_1^2\,z_3]\,U$: $9$ vs $8$
  - $[v_0^2\,v_2]\,\mathcal{V}$: $6$ vs $5$
  - $[q^2 r t^5]\,\mathsf{GD}$: $2$ vs $1$

### Witness 2 ($n = 5$, $m = 8$: tree $P_5$ with loops — hand-checkable!)
- **$G_1$**: path $P_5$ (`0-1-2-3-4`), loops `(0, 2, 1, 0, 1)`.
- **$G_2$**: path $P_5$ (`0-1-2-3-4`), loops `(0, 1, 0, 2, 1)`.
- **Non-isomorphism**: In $G_1$, the unique vertex with 2 loops (`1`) is adjacent to the unique loopless leaf (`0`); in $G_2$, the unique vertex with 2 loops (`3`) is not.
- **Why $\mathcal{L}_{G_1} = \mathcal{L}_{G_2}$ and $U_{G_1} = U_{G_2}$ by hand (Remark 7.1)**:
  For a tree $T$ with loop weights $w(v) = \ell(v)$, every spanning forest $F \subseteq E(T)$ has component index $|V(C)| - 1 + \sum_{v \in C} w(v) = \bigl(\sum_{v \in C} (w(v)+1)\bigr) - 1$. Here the shifted weight sequences along $P_5$ are
  $$w_1 + \mathbf{1} = (1, 3, 2, 1, 2) \qquad\text{and}\qquad w_2 + \mathbf{1} = (1, 2, 1, 3, 2).$$
  These two compositions of $9$ into $5$ parts are *coarsening-homometric*: across all $2^4 = 16$ subsets of cuts, they yield the exact same multiset of compositions (e.g., 1-cut pairs $\{1,8\}, \{4,5\}, \{3,6\}, \{2,7\}$ in both), giving the identical 12-term loopy polynomial:
  $$\mathcal{L}_{G_1} = \mathcal{L}_{G_2} = x_8 + t(x_0x_7 + x_1x_6 + x_2x_5 + x_3x_4) + 2t^2(x_0x_1x_5 + x_0x_2x_4 + x_1x_2x_3) + t^3(x_0^2x_1x_4 + x_0x_1^2x_3 + 2x_0x_1x_2^2) + t^4 x_0^2x_1^2x_2.$$
  Meanwhile, since every loop multiplies $U$ by $y$, $U_{G_1} = U_{G_2} = y^4 U_{P_5}$. Yet $\widehat{\mathcal{L}}$ records $(|V(C)|, w(C))$ separately rather than only $|V(C)| + w(C) - 1$, breaking the homometry immediately.
- **Explicit separating coefficients**:
  - $[u_{1,0}\,u_{1,2}\,u_{3,2}]\,\widehat{\mathcal{L}}$: $1$ vs $0$
  - $[z_{1,0}^2\,z_{3,1}]\,U^{\mathrm{ext}}$: $8$ vs $7$
  - $[v_0\,v_1\,v_3]\,\mathcal{V}$: $3$ vs $4$
  - $[q^2 r^2 t^3]\,\mathsf{GD}$: $1$ vs $2$

### Witness 3 ($n = 6$, $m = 8$: simple non-loop edges + 1 loop)
- **$G_1$**: non-loop edges `[(0,1), (0,2), (0,4), (1,2), (1,5), (2,3), (3,4)]`, loops `(0, 1, 0, 0, 0, 0)`.
- **$G_2$**: non-loop edges `[(0,1), (0,3), (0,4), (1,2), (1,5), (2,3), (3,4)]`, loops `(0, 0, 0, 1, 0, 0)`.
- **Non-isomorphism**: In $G_1$, the unique looped vertex (`1`) is adjacent to the unique non-loop leaf (`5`); in $G_2$, the unique looped vertex (`3`) is not.
- **Common loopy polynomial** (23 monomials):
  $$\mathcal{L}_{G_1} = \mathcal{L}_{G_2} = x_8 + t x_0 x_7 + 4t x_7 + 6t^2 x_0 x_6 + t^2 x_1 x_5 + t^2 x_2 x_4 + 6t^2 x_6 + 3t^3 x_0^2 x_5 + 2t^3 x_0 x_1 x_4 + 12t^3 x_0 x_5 + 4t^3 x_1 x_4 + 5t^3 x_2 x_3 + t^4 x_0^3 x_4 + 10t^4 x_0^2 x_4 + 11t^4 x_0 x_1 x_3 + 6t^4 x_0 x_2^2 + 2t^4 x_1^2 x_2 + 6t^5 x_0^3 x_3 + 12t^5 x_0^2 x_1 x_2 + 2t^5 x_0 x_1^3 + 3t^6 x_0^4 x_2 + 4t^6 x_0^3 x_1^2 + t^7 x_0^5 x_1.$$
- **Explicit separating coefficients**:
  - $[u_{1,0}\,u_{1,1}\,u_{4,1}]\,\widehat{\mathcal{L}}$: $1$ vs $0$
  - $[z_{1,0}^2\,z_{4,0}]\,U^{\mathrm{ext}}$: $17$ vs $16$
  - $[y\,z_1\,z_2\,z_3]\,U$: $14$ vs $15$
  - $[v_0^2\,v_2]\,\mathcal{V}$: $4$ vs $5$
  - $[q^2 r t^4]\,\mathsf{GD}$: $1$ vs $2$
  - $[x^{-4} y^{-2}]\,Z$: $0$ vs $1$

---

## Files & Reproduction

| File | Description |
| --- | --- |
| `LoopyCounterexamples.lean` | Standalone Lean 4.36.0 formalization (`Init`/`Std` only, zero Mathlib, zero `sorry`, zero `native_decide`). Proves Definition 1.1 recurrence laws, non-isomorphism, exact polynomial equalities/separations, independent DC-vs-Forest cross-checks, and closed universal refutations. |
| `verify_final_counterexamples.py` | Independent exact Python 3 verifier (standard library only) cross-checking Definition 1.1 deletion–contraction, reversed edge order, spanning-forest expansion, and spanning-subgraph state sums over $\mathbb{Z}$. |
| `README.md` | Mathematical summary, prior-art audit, explicit witnesses, and reproduction instructions. |

### Run the Lean 4 verification
```bash
lean LoopyCounterexamples.lean
```
Verified with Lean 4.36.0 (default `maxRecDepth` / `maxHeartbeats`, ~4m 29s wall time, exit code `0`, zero warnings, zero `sorry`, zero `native_decide`). Every main theorem depends solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, confirmed via `#print axioms`.

### Run the independent Python verifier
```bash
python3 verify_final_counterexamples.py
```
