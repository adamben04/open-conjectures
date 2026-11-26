# Open Conjectures — Proofs, Counterexamples & Lean 4 Verifications

A structured collection of mathematical counterexamples, proofs, and machine-checked Lean 4 certificates across combinatorics, graph theory, algebra, and number theory.

Every entry includes:
- Exact statement and primary source reference
- Explicit scope and prior-art / novelty audit notes
- Standalone reproducible verification script(s)
- Lean 4 formalization with axiom audit (`propext`, `Classical.choice`, `Quot.sound` only — no `sorry`, no `native_decide`, no custom axioms)

## Catalogue

| # | Problem | Area | Result | Lean 4 | Directory |
|---:|---|---|---|---|---|
| 1 | **Brown–Cameron Random Graph Stability & Sector Conjecture** *(EJC 2018 Problem 2, `arXiv:1802.02478`; `arXiv:1709.08236v1` Conj. 3.2)* | Random Graphs & Graph Polynomials | Disproved for every fixed $p \in (0,1)$: $\limsup \Pr(\exists\text{ RHP root}) \ge 1 - e^{-(1-p)^2}$ (22.1% at $p=\frac12$) and $\limsup \Pr(\text{non-log-concave}) \ge 1 - e^{-(1-p)}$ (39.3% at $p=\frac12$) | 🟡 Partial (`lean/Hurwitz.lean` — deterministic root obstruction) | [`results/brown-cameron-random-graph-stability/`](results/brown-cameron-random-graph-stability/) |
| 2 | **Graffiti.pc Conjecture #369** *(Written on the Wall II, 2009)* | Graph Theory (Trees) | Disproved (exact minimum 29-vertex tree + unbounded infinite family) | ✅ Verified (`Graffiti369.lean`) | [`results/graffiti-pc-369/`](results/graffiti-pc-369/) |
| 3 | **Graffiti.pc Conjecture #382d** *(Written on the Wall II, 2010)* | Graph Theory (2-Domination) | Disproved (19-vertex diameter-2 witness: $\gamma_2 = 6 > 5$) | ✅ Verified (`Graffiti2Dom.lean`) | [`results/graffiti-pc-382d-400c/`](results/graffiti-pc-382d-400c/) |
| 4 | **Graffiti.pc Conjecture #400c** *(Written on the Wall II, 2010)* | Graph Theory (2-Domination) | Disproved (40-vertex witness with $\mathrm{disp}_{\min}=9$: $\gamma_2 = 8 > 7$) | ✅ Verified (`Graffiti2Dom.lean`) | [`results/graffiti-pc-382d-400c/`](results/graffiti-pc-382d-400c/) |
| 5 | **Loopy Polynomial Problems 11.1 & 11.2 (looped)** *(Kirillov–Nenashev–Shapiro–Vaintrob, `arXiv:2609.07728v2`)* | Algebraic Combinatorics (Graph Polynomials) | Minimal 5- and 6-vertex looped witnesses separating $\widehat{\mathcal{L}}, U^{\mathrm{ext}}, U, \mathcal{V}, \mathsf{GD}, Z$ *(sharpening `trureturing` PR #8604)* | ✅ Verified (`LoopyCounterexamples.lean`) | [`results/loopy-polynomial-2609-07728/`](results/loopy-polynomial-2609-07728/) |

## Repository Layout

- `results/<slug>/` — Self-contained package for each result (`README.md`, proof/counterexample `.lean`, reproducible verifier `.py`, certificate data).
- `scripts/verify_all.py` — Runs all standalone Python verifiers (and Lean 4 checks when `lean` is available) across `results/`.

## Verification

Run all standalone verifiers:

```bash
python3 scripts/verify_all.py
```

Individual Lean 4 certificates can be checked directly with `lean <file>.lean` (see each result's `README.md` for the exact toolchain version and `#print axioms` output).

## Notes on Credit & Scope

These notes are unrefereed working mathematical records with reproducible code and formal proofs. Prior work, inspirations, and any bounded prior-art caveats are credited explicitly inside each result's `README.md`.
