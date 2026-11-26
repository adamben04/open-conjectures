# Brown–Cameron: almost all graphs need not have stable independence polynomials

**Local research package, 26 November 2026.** Complete written disproof, with an exact computational cross-check and a bounded priority audit. No public submission or independent referee endorsement.

For each fixed $0<p<1$, let $G\sim G(n,p)$ and let $I_G(z)=\sum_j i_j(G)z^j$ count independent sets by size. Then

$$\limsup_{n\to\infty}\Pr\big(I_G\text{ has a zero with positive real part}\big)\ge 1-e^{-(1-p)^2}.$$

This answers **Problem 2** of [Brown and Cameron, EJC (2018)](https://doi.org/10.37236/7280) in the negative for every density they specify, and disproves their negative-real-axis sector **Conjecture 3.2** in [arXiv:1709.08236v1](https://arxiv.org/abs/1709.08236v1). Even the latter's weaker log-concavity assertion fails: the limsup failure probability is at least $1-e^{-(1-p)}$.

**Why it works.** Vary the graph order so the expected number of independent $k$-sets is a small constant. An independent $k$-set still occurs with probability bounded away from zero, though the counts at the three preceding ranks are sharply concentrated and larger sets disappear. On that event, the top four coefficients violate a necessary inequality for all polynomials whose roots are in the closed left half-plane. For the uniform graph the lower bounds are 22.1% for a right-half-plane zero and 39.3% for failure of log-concavity; these are subsequential probability bounds, not claims about every order.

| File | Contents |
|---|---|
| [PROOF.md](PROOF.md) | Exact statements, elementary counting and avoidance estimates, deterministic root obstruction, labelled/unlabelled convention. |
| [REVIEW.md](REVIEW.md) | Adversarial review, separate shorter qualitative proof, verification scope. |
| [AUDIT.md](AUDIT.md) | Five-target screen, earlier disproofs, close literature, GitHub and formal-library search coverage and limitations. |
| [verify.py](verify.py), [verify_z3.py](verify_z3.py) | Independent exact finite counting and algebraic checks. |
| [Hurwitz.lean](Hurwitz.lean), [check_lean.ps1](check_lean.ps1) | Lean 4.35.0 proves the root obstruction for real polynomials and for the actual independent-set counts of every finite labelled graph. Both theorems compiled with standard axioms only, and `leanchecker` replayed the module. The probability bounds are proved on paper. |
| [receipts/](receipts/) | Search responses, source extracts, branch/issue reconciliation and computational logs. |

From this folder, run `python verify.py` and `python verify_z3.py` (tested with Python 3.11.9; `z3.get_version_string()` reported `5.4.1`). For Lean, use the repository's pinned Mathlib v4.35.0 package environment, or `powershell -ExecutionPolicy Bypass -File .\check_lean.ps1 -Replay` with the supplied local default path. The script accepts `-PackageRoot <path-to-.lake/packages>` when moved. Raw repository policy snapshots are `main-AGENTS.md` and `research-AGENTS.md`.
