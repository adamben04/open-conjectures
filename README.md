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
| 1 | **Graffiti.pc Conjecture #369** *(Written on the Wall II, 2009)* | Graph Theory (Trees) | Disproved (exact minimum 29-vertex tree + unbounded infinite family) | ✅ Verified (`Graffiti369.lean`) | [`results/graffiti-pc-369/`](results/graffiti-pc-369/) |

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
