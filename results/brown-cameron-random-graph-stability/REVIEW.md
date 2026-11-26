# Adversarial review and verification

**Review type:** author's second derivation and adversarial checks, 2026-11-26. This is not independent human review or peer review. Raw evidence is local in `receipts/`. The full result is a written asymptotic proof; the Python, Z3 and Lean checks have narrower scopes.

### Can the disproof be made without the delicate void calculation?

Yes. This is a useful independent route to the qualitative result. Fix $\lambda=q^2/2$. Count distinct ordered pairs of independent $k$-sets. The disjoint and one-vertex-overlap terms contribute at most $\mu_k^2$, and the remaining **off-diagonal** terms contribute $o(1)$ by the overlap bounds. Therefore the elementary inequality $1_{x>0}\ge x-\binom x2$ for integers $x\ge0$ gives $\liminf\Pr(X_k>0)\ge\lambda-\lambda^2/2>0$. With the lower three counts concentrated, their Hurwitz quotient tends to $1/2$. Even allowing 10% error in each count yields $1.1^2/(2\cdot0.9)<1$. Markov's bound excludes larger sets. This second argument already refutes both named root-location assertions. The avoidance recursion in the full proof improves the constants and is not a single point of failure for the resolution. Replacing $q^2/2$ by $q/2$ likewise refutes the log-concavity consequence.

### Checks aimed at breaking the argument

| Possible failure | Check |
|---|---|
| A sparse deterministic family cannot refute an almost-everywhere conjecture. | Here graph orders are chosen deterministically; at those orders there is a positive probability over the **entire** $G(n,p)$ ensemble. Only a subsequence of orders is required to contradict convergence to 1. |
| Tuning a real parameter could miss every integer order. | The consecutive-order ratio is $n/(n-k)=1+o(1)$ at the least crossing; $n$ grows exponentially in $k$ up to a polynomial factor. |
| Counting cliques instead of independent sets might reverse the density. | The base in the expectation and overlap corrections is the **nonedge** probability $q=1-p$. Direct graph enumeration tests the formulas at both $q=1/3$ and $q=2/3$. |
| Near-full overlaps or the diagonal might invalidate concentration. | Separate bounds for $2\le i\le h/2$ and $h/2<i<h$. The exact diagonal is $1/\mu_h$ and is retained for the variance, excluded from the dependency sum. No concentration at $h=k$ is asserted. |
| Pairwise independence need not imply independence from a sigma-algebra. | For nonneighbors every edge variable used by $E_i$ is absent from the **union** of the other internal-edge variable sets. The void argument uses this joint independence. |
| An event of positive probability could bias all the lower coefficients. | Intersection with an event of probability $1-o(1)$ loses at most $o(1)$ *without conditioning*; independence between different set-size counts is never assumed. |
| An independent $(k+2)$-set could make the four coefficients nonleading. | A larger independent set contains a $(k+1)$-set. The latter are excluded with probability $1-o(1)$. |
| An erroneous factor of $q$ could change the threshold. | The exact quotient of consecutive means is $(k-t)q^{-(k-t-1)}/(n-k+t+1)$. The reversed means have factors $1,1,q,q^3$ after scaling. Z3 checks both cross-multiplied identities. |
| The Hurwitz criterion may require an open half-plane or distinct roots. | The factorization proof uses only $-2\Re r\ge0$ and $|r|^2\ge0$. Strict negativity of the minor forces an **open** right-half-plane zero, even if other zeros lie on the imaginary axis. |
| Strictly violating log-concavity might not force nonunimodality. | No such inference is made. The separate unimodality question is not resolved here. |
| Labelled or connected graph weighting might change the result. | The source for Problem 2 explicitly specifies $G(n,p)$. The proof also includes an elementary labelled-to-unlabelled count for $p=1/2$; conditioning on connectedness costs $o(1)$. |

### Reproducible checks

* `python verify.py` requires only the standard library. It enumerates all 1,024 labelled graphs on five vertices, tests *exact* first and second moments and the void error bound for every independent-set size at three edge densities, then independently uses exact rational Bonferroni, Chebyshev and Markov bounds at six large orders. For example at $p=1/2$, $n=72,539,569,121$, it certifies failure of half-plane stability with probability at least $117187/10^6$. The large graphs are **not** enumerated. Their finite probability certificates come from exact combinatorial counting, not Monte Carlo or numerical roots. The display rounds down only after all comparisons are complete. See `receipts/python-check.txt`.
* `python verify_z3.py` uses Z3's quantifier-free nonlinear real arithmetic. It negates four universal algebra claims; all four queries returned `unsat`. It checks the minor inequality under polynomial multiplication independently of the product expansion used in the manuscript. See `receipts/z3-check.txt`.
* `Hurwitz.lean` proves `BrownCameron.positive_real_root_of_minor` for arbitrary real polynomials with positive leading coefficient, and `BrownCameron.graph_obstruction` for actual independent sets counted by Mathlib's `SimpleGraph.indepSetFinset`. The second theorem uses the attained independence number and proves the degree and leading coefficient of the literal generating polynomial. Both transitive axiom reports are exactly `[propext, Classical.choice, Quot.sound]`, with no `sorry`. `leanchecker -v Hurwitz` successfully replayed the module's declarations from its imports. Compiler and replay output: `receipts/lean-check.txt`. This is a partial Lean verification of the result: the random-graph/limit half is not formalized.
* The complete probabilistic derivation is in `PROOF.md`; finite checks are corroboration, not a proof of a limit.

For reproduction, `receipts/environment.json` records the primary-source PDF hashes, the Lean compiler commit, and the Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The bibliographic API responses also remain available when a live index changes.
