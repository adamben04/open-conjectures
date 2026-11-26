# open-conjectures

Counterexamples, proofs, and Lean 4 formalizations for open problems in combinatorics, graph theory, algebra, and number theory.

## Results

| # | Problem | Area | Result | Verification | Links |
|---:|---|---|---|---|---|
| 1 | **Erdős Problem #86** *($C_4$-free subgraphs of $Q_n$, $100 prize)* | Extremal Graph Theory | New asymptotic upper bound: $\pi_e(C_4) \le \frac{1902251278011123}{3200000000000000} < 0.594454$ *(beats Baber 2012 `0.60318` by `0.00872`)* | Exact integer cert (`full.rs` + `AUDIT.md`, all 13.15M $Q_4$ completions) | [files](results/erdos-86-hypercube-c4-upper-bound/) |
| 2 | **Brown–Cameron stability & sector conjecture** *(EJC 2018 Problem 2, `arXiv:1802.02478`; `arXiv:1709.08236v1` Conj. 3.2)* | Random Graphs | Disproved for all $p \in (0,1)$: $\limsup \Pr(\exists\text{ RHP root}) \ge 1 - e^{-(1-p)^2}$ (22.1% at $p=\frac12$), log-concavity fails $\ge 1 - e^{-(1-p)}$ (39.3% at $p=\frac12$) | Partial Lean (`lean/Hurwitz.lean`) + Python/Z3 | [files](results/brown-cameron-random-graph-stability/) · [PR #838 (merged)](https://github.com/1337isnot1337/solved-conjectures/pull/838) |
| 3 | **Graffiti.pc #369** *(Written on the Wall II, 2009)* | Graph Theory | Disproved: exact minimum 29-vertex tree ($\gamma_t = 6 < 7$) + unbounded family | Lean 4 (`Graffiti369.lean`) | [files](results/graffiti-pc-369/) · [PR #8319](https://github.com/google-deepmind/formal-conjectures/pull/8319) |
| 4 | **Graffiti.pc #382d** *(Written on the Wall II, 2010)* | Graph Theory | Disproved: 19-vertex diameter-2 graph ($\gamma_2 = 6 > 5$) | Lean 4 (`Graffiti2Dom.lean`) | [files](results/graffiti-pc-382d-400c/) · [PR #8320](https://github.com/google-deepmind/formal-conjectures/pull/8320) |
| 5 | **Graffiti.pc #400c** *(Written on the Wall II, 2010)* | Graph Theory | Disproved: 40-vertex graph with $\mathrm{disp}_{\min}=9$ ($\gamma_2 = 8 > 7$) | Lean 4 (`Graffiti2Dom.lean`) | [files](results/graffiti-pc-382d-400c/) · [PR #8321](https://github.com/google-deepmind/formal-conjectures/pull/8321) |
| 6 | **Loopy Polynomial Problems 11.1 & 11.2 (looped)** *(`arXiv:2609.07728v2`)* | Graph Polynomials | Minimal 5- and 6-vertex looped pairs separating $\widehat{\mathcal{L}}, U^{\mathrm{ext}}, U, \mathcal{V}, \mathsf{GD}, Z$ *(sharpens `trureturing` #8604)* | Lean 4 (`LoopyCounterexamples.lean`) | [files](results/loopy-polynomial-2609-07728/) |

External Lean 4 formalization PRs in `1337isnot1337/solved-conjectures`:
- **Wang–Yang Fuss–Narayana conjecture** (5-module Lean 4.35.0 proof): [`#840` (merged)](https://github.com/1337isnot1337/solved-conjectures/pull/840)
- **Chern–Fu–Lin 3-statistic equidistribution** (40-module Lean 4.35.0 proof): [`#866`](https://github.com/1337isnot1337/solved-conjectures/pull/866)
- **Gawron–Ulas partition-sign nonperiodicity** (4-module Lean 4.35.0 proof): [`#868`](https://github.com/1337isnot1337/solved-conjectures/pull/868)
- **Asgarli–Ghioca–Yip blocking pencil** (5-module partial Lean 4.35.0 proof): [`#865`](https://github.com/1337isnot1337/solved-conjectures/pull/865)

## Usage

```bash
python3 scripts/verify_all.py
```

Each folder in `results/` is self-contained (statement, proof/counterexample, standalone verifier, and prior-art/audit notes). All standalone Lean certificates use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or `native_decide`.
