# Graffiti.pc #369: a minimum-order counterexample and an unbounded gap

[Conjecture #369][wow] of *Written on the Wall II*, announced February 18, 2009, asserts that every tree $T$ on $n>2$ vertices satisfies

$$\gamma_t(T)\ \ge\ \mathrm{dd}_{\mathrm{mode}}(T)+(n\bmod 2)k(T).$$

**A 29-vertex tree gives $6<7$.** Lean 4 verifies the counterexample, including its exact total domination number. A separate exhaustive Python check establishes that 29 is the minimum order. The construction also gives an infinite family with unbounded additive gap.

In the [catalogued definitions][defs], #94 uses open neighborhoods for total domination, #45 counts distinct modal degrees (we use the ordinary count of one for a unique mode), and #110 counts Havel–Hakimi reductions until the **first** zero, not until the sequence consists of zeros.

## The 29-vertex tree

Take the path `0–1–2–3–4–5–6–7–8` and attach the following pendant leaves. The path edges and these attachments are all 28 edges.

| Hub | Pendant leaves |
|---:|:---|
| 0 | 9–12 |
| 1 | 13–15 |
| 3 | 16–18 |
| 4 | 19–21 |
| 7 | 22–24 |
| 8 | 25–28 |

The six hubs form a total dominating set: they occur in three adjacent pairs, and every other vertex is adjacent to a hub. Every total dominating set must contain all six hubs, since each hub is the only neighbor of a private leaf. Thus $\gamma_t(T)=6$ without searching over subsets.

The degree multiset is $5^6,2^3,1^{20}$, where exponents denote multiplicities, so 1 is the only modal degree. Sorting non-increasingly at each Havel–Hakimi step gives:

| Step | Degree multiset |
|---:|:---|
| 0 | $5^6,2^3,1^{20}$ |
| 1 | $4^5,2^3,1^{20}$ |
| 2 | $3^4,2^3,1^{20}$ |
| 3 | $2^6,1^{20}$ |
| 4 | $2^3,1^{22}$ |
| 5 | $1^{24}$ |
| 6 | $1^{22},0$ |

The first zero occurs at step 6. Since 29 is odd, the proposed lower bound is $1+6=7$.

## Why 29 is the minimum order

If $D$ totally dominates an $n$-vertex graph and $|D|=b$, the open neighborhoods of $D$ cover all $n$ vertices, so $\sum_{u\in D}\deg(u)\ge n$. If $b$ is odd, the induced graph on $D$ has no isolated vertices and cannot be a disjoint union of edges. Some vertex in $D$ then has at least two neighbors in $D$ and is covered twice. Consequently, the sum of the $b$ largest degrees must be at least $n+(b\bmod 2)$.

For each tree degree profile, let $b$ be the proposed lower bound minus one. Any violation would give a total dominating set of size $b$ by enlarging a smaller one if necessary. The verifier checks $b\le n$ throughout and discards $b<2$, since a single vertex cannot totally dominate a nonempty simple graph. The handshaking identity ensures every tree degree profile is obtained by padding a partition of $n-2$ with zeros to length $n$ and adding 1 to every entry. The verifier enumerates all **11,731** such profiles at orders 3 through 28, cross-checks the counts by the partition generating function, and rules out each profile with the degree-sum test. Only the profiles at $n=7$ and $n=13$ reported by the script need the odd-$b$ improvement.

This minimality claim is computer-assisted in Python. The disproof at order 29 does not depend on the enumeration.

## An infinite family with unbounded additive gap

For each integer $h\ge3$, place $h$ adjacent pairs of hubs along a path. Between hub-pairs $i$ and $i+1$, put one degree-two connector if $i=1$ and two otherwise. Add private leaves to raise every hub's degree to $2h-1$. There are $2h-3$ connectors and $L=(2h-2)(2h-1)$ leaves, so the order is $n=2h(2h-1)-1$, which is odd. The hubs totally dominate the tree and are forced by private leaves, giving $\gamma_t=2h$. The $L$ leaves make degree 1 uniquely modal.

The initial group of $2h$ largest degrees has one more entry than its common degree $2h-1$. Each reduction while that degree exceeds 2 removes one group entry and decrements all the others, preserving this relation. After $2h-3$ reductions the group consists of three twos; with the connectors there are now $2h$ twos and $L$ ones. Each reduction while at least three twos remain consumes three twos and creates two ones. The next reduction touches a one and produces a zero, whether zero, one, or two twos remain. Hence

$$k=2h-2+\left\lfloor\frac{2h}{3}\right\rfloor,\qquad
\mathrm{dd}_{\mathrm{mode}}+(n\bmod 2)k-\gamma_t
=\left\lfloor\frac{2h}{3}\right\rfloor-1.$$

Definition #45 explicitly discusses the mode count in the case of ties. Even if a unique mode were assigned a contribution of zero instead of one, every member with $h\ge5$ would still violate the bound, and the gap would still be unbounded. For example, $h=5$ gives $n=89$ and $\gamma_t=10<11=k$. The order-29 minimality result uses the ordinary count of one.

## Reproduce the checks

From this directory:

```sh
lean Graffiti369.lean   # Lean 4.36.0; only Init/Std, no Mathlib or Lake project
python -B verify369.py  # Python 3 standard library; do not use -O
```

- [`Graffiti369.lean`](Graffiti369.lean) checks simplicity, connectivity from vertex 0 by a decreasing parent certificate, and the edge count of 28. It verifies the degree modes and every row of the Havel–Hakimi prefix. `Graffiti369.graffiti369_refuted` gives the existential refutation; `Graffiti369.graffiti369_exact` additionally certifies the exact minimum and the value of the proposed bound. Both axiom audits list only `[propext, Classical.choice, Quot.sound]`.
- [`verify369.py`](verify369.py) independently verifies the witness, checks all 118,755 five-vertex subsets, proves minimality by the degree-profile enumeration, and spot-checks the family at $h=3,\ldots,22$. It regenerates [`certificate369.json`](certificate369.json), which records the witness's edges and invariants. The argument above, not the finite spot-check, proves the infinite-family claim.

## Credit

The paired-hub construction was inspired by Pepper and Waller's related #368 counterexample, shown in Figure 5 (p. 13) of Ermelinda DeLaViña, Craig E. Larson, Ryan Pepper, and Bill Waller, [*Graffiti.pc on the total domination number of a tree*][dlpw] (2009 preprint). That figure concerns #368; the odd-order witness here refutes #369.

[wow]: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json
[defs]: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json
[dlpw]: https://math1um.github.io/Research/r05.pdf
