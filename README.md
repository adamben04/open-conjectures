# open-conjectures

Counterexamples, proofs, and Lean 4 formalizations for open problems in combinatorics, graph theory, algebra, and number theory.

## Results

| # | Problem | Area | Result | Lean 4 | Links |
|---:|---|---|---|---|---|
| 1 | **Brown–Cameron stability & sector conjecture** *(EJC 2018 Problem 2, `arXiv:1802.02478`; `arXiv:1709.08236v1` Conj. 3.2)* | Random Graphs | Disproved for all $p \in (0,1)$: $\limsup \Pr(\exists\text{ RHP root}) \ge 1 - e^{-(1-p)^2}$ (22.1% at $p=\frac12$), log-concavity fails $\ge 1 - e^{-(1-p)}$ (39.3% at $p=\frac12$) | Partial (`lean/Hurwitz.lean`) | [files](results/brown-cameron-random-graph-stability/) · [PR #838](https://github.com/1337isnot1337/solved-conjectures/pull/838) |
| 2 | **Graffiti.pc #369** *(Written on the Wall II, 2009)* | Graph Theory | Disproved: exact minimum 29-vertex tree ($\gamma_t = 6 < 7$) + unbounded family | Verified (`Graffiti369.lean`) | [files](results/graffiti-pc-369/) · [PR #8319](https://github.com/google-deepmind/formal-conjectures/pull/8319) |
| 3 | **Graffiti.pc #382d** *(Written on the Wall II, 2010)* | Graph Theory | Disproved: 19-vertex diameter-2 graph ($\gamma_2 = 6 > 5$) | Verified (`Graffiti2Dom.lean`) | [files](results/graffiti-pc-382d-400c/) · [PR #8320](https://github.com/google-deepmind/formal-conjectures/pull/8320) |
| 4 | **Graffiti.pc #400c** *(Written on the Wall II, 2010)* | Graph Theory | Disproved: 40-vertex graph with $\mathrm{disp}_{\min}=9$ ($\gamma_2 = 8 > 7$) | Verified (`Graffiti2Dom.lean`) | [files](results/graffiti-pc-382d-400c/) · [PR #8321](https://github.com/google-deepmind/formal-conjectures/pull/8321) |
| 5 | **Loopy Polynomial Problems 11.1 & 11.2 (looped)** *(`arXiv:2609.07728v2`)* | Graph Polynomials | Minimal 5- and 6-vertex looped pairs separating $\widehat{\mathcal{L}}, U^{\mathrm{ext}}, U, \mathcal{V}, \mathsf{GD}, Z$ *(sharpens `trureturing` #8604)* | Verified (`LoopyCounterexamples.lean`) | [files](results/loopy-polynomial-2609-07728/) |

External Lean formalization PRs:
- **Wang–Yang Fuss–Narayana conjecture** (5-module Lean 4.35.0 proof): [`1337isnot1337/solved-conjectures#840`](https://github.com/1337isnot1337/solved-conjectures/pull/840)

## Usage

```bash
python3 scripts/verify_all.py
```

Each folder in `results/` is self-contained (statement, proof/counterexample, Python verifier, Lean file, and prior-art notes). All standalone Lean certificates use only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` or `native_decide`.
