# What the trace and parity routes do (and do not) give

## Fourth trace is signing-blind

For **every** edge signing `σ` of a square-free cube subgraph `G`, let `M` be its signed adjacency matrix. The diagonal of `M²` is the degree vector. Off-diagonal entries are either zero or `±1`: two distinct common neighbors would make a forbidden square. Hence the exact identity

```
tr(M^4) = ||M^2||_F^2 = sum_v [2 d(v)^2 - d(v)].
```

It includes both unsigned adjacency and the Huang signing. Consequently optimizing a signing **at the level of this raw fourth trace** cannot give another density statistic. Cauchy–Schwarz on the second and fourth spectral moments is weaker than applying it to the degree sequence. Using the top unsigned eigenvalue `>= np` alone costs `2^-n` after normalizing per vertex, so does not give a new limiting constraint. This does not preclude higher moments or nontrivial mixed words in the full signed matrix and the subgraph; those would need genuinely different information.

`python -B trace_checks.py` checks the identity by direct signed two-step matrix multiplication on all 2,902 admissible labelled `Q3` masks, on four dense signed fixtures (`Q4`, `Q5`, `Q6`, `Q9`), and on layered `Q7` and `Q10`.

## Cohomology is a meaningful structural split, but counting even faces is too weak

The square parity cochain `q=δx` is closed: every edge contributes twice to `δq` around a 3-cube. A parity-changing cube has exactly two opposite-face pairs that change, not one or three. It has at least two odd and two even squares. Since an odd square has at most three retained edges and an even square at most two, such a cube has at most eight retained edges (each retained edge meets two square faces). An unchanged cube has at most nine. These local statements are sharp, as the same exhaustive fixture checker verifies for the changed case, and the 9-edge restriction of the signed extremal `Q4` witnesses the unchanged case.

Taking expectations gives `p <= 3/4 - B/12`. Combined with the previous structural theorem `B >= (2p-1)^4` in the limit, this only gives `(2p-1)^4 + 12p <= 9` for `p>=1/2`, with a root between `0.745` and `0.746`. Thus the proposed even-face counting step, taken alone, does not approach the new bounds. The diagnostic is also important in finite dimension: the 24-edge `Q4` has `B=0` despite density `3/4`, consistent with the finite correction in the previous theorem.

The much stronger conditional conclusion still stands: `B=o(1)` implies `p<=1/2+o(1)`. Our successful numerical improvement works on all parity regimes and does not assume near-flatness. A direct quantitative link from extremality to vanishing curvature is not obtained here.

One tempting simplification is also false: edge-maximal square-free subgraphs need not have at least as many opposite-two squares as empty squares. The 19-edge `Q4` mask `0x71eaee96` (edges ordered by basepoint then direction) has one more empty square than opposite-two squares, yet every missing edge completes a square if added. `trace_checks.py` verifies this directly. This kills the naive maximality argument, not a possible argument about much stronger extremality hypotheses.

## A sharper quantitative theorem from edge-isoperimetry

The structural coefficient can be improved by a factor `2/3`, without additional assumptions. For every integer `3 <= k <= n`,

\[
(2p-1)_+^2 \le \frac1k + \frac{(k-1)(k-2)}{6k} B,
\qquad
(2p-1)_+^4 \le \max\{\tfrac23 B,4/n^2\}.
\]

In particular, at positive fixed density excess, the asymptotic lower bound on curvature increases from `(2p-1)^4` to `3(2p-1)^4/2`.

**Proof.** Run the covariance argument from `erdos86_sol_upper/CURVATURE.md` on a `k`-cube. For directions `i,j` with positive signed edge biases, the sign covariance entry *before centering* satisfies

```
D_ij = E[s_i s_j] <= min(1-r,r/2),
```

where `r` is the odd-square fraction in directions `(i,j)`. Indeed the exact entry is `a_0-a_2opp`, and both `a_0 <= 1-r` and `2 a_0 <= r - (b_i+b_j)` hold. Let `I(r)` denote the least total influence of a Boolean function of mean `r` on the complementary `(k-2)`-cube, where each influence is the uniform probability of change across that direction. We claim `I(r) >= 4 min(1-r,r/2)`. Use the classical edge-isoperimetric theorem of the hypercube (the initial binary segment minimizes boundary for fixed cardinality). With subscripts recording ambient dimension, the minimum satisfies the exact recursion

```
I_d(r) = 2 t + I_{d-1}(2 t)/2,  t = min(r,1-r).
```

Indeed complementing the function exchanges `r` and `1-r` without changing the boundary, and an initial segment of density `t<=1/2` lies in one halfcube, creating cross influence `2t`. The remaining internal boundary averages only over that halfcube.

Prove by induction the symmetric lower bound `I_d(r) >= g(r) = min(4t,2(1-t))`. At dimension zero both possible means have `g=0`. For `t<=1/4` the recursion with the inductive bound gives `min(6t,1) >= 4t = g(r)`; for `t >= 1/4` it gives exactly `min(4t,2-2t) = g(r)`. Finally `g(r) >= 4 min(1-r,r/2)`: equality holds for `r>=1/2`, and for `r<=1/2` both arguments of `g` are at least `2r`. This improves the earlier use of the cube Poincaré inequality to `D_ij <= I_ij/4`, where `I_ij` is the actual total influence of square parity for that pair.

As before, Cauchy–Schwarz bounds the square of the sum of positive biases by the second moment of the sum of their edge signs. The diagonal contributes at most `k`; the off-diagonal contributes at most `sum_{i<j} I_ij / 2`. By `δ²=0`, each parity-changing `Q3` contributes exactly two opposite-face disagreements, so the latter sum is `binom(k,3) B_H` for the chosen `k`-cube. Divide by `k²` and average over uniform `k`-cubes using Jensen. For the second inequality, for `B>0` try `k=ceil(sqrt(6/B))`. If it fits, `1/k <= sqrt(B/6)` and the coefficient times `B` is at most `sqrt(B/6)`, since `(k-1)(k-2)/k < k-2`. If it does not fit, `B<6/n²` and taking `k=n` yields `(2p-1)_+² <= 2/n`. At `B=0` use `k=n` directly. This gives the asserted inequalities, retaining the sharp finite fully frustrated bound at `B=0`.
