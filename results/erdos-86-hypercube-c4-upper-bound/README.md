# Erdős Problem #86 — Upper Bound `< 0.594454`

A machine-verified exact integer certificate proving that the asymptotic edge density of $C_4$-free subgraphs of the $n$-dimensional hypercube $Q_n$ satisfies:

$$\pi_e(C_4) := \lim_{n\to\infty}\frac{\mathrm{ex}(Q_n, C_4)}{n 2^{n-1}} \le \frac{1902251278011123}{3200000000000000} = 0.5944535243784759375 < 0.594454.$$

This breaks the `0.60` barrier and improves Rahil Baber's 2012 bound (`0.6031730739618…`, rounded `0.60318`, `arXiv:1201.3587v2`) by **`0.00871955`**. Erdős's conjectured limit of $1/2$ remains open.

## Key Idea

The bound combines full-$Q_4$ averaging across all four partial projections, full-square / shared-vertex / shared-edge flag blocks, and **mixed-size shared-direction flags** (conditioning on shared coordinate directions so two $Q_3$ flags contribute to a PSD block while fitting inside $Q_4$). The exact integer verifier checks all **13,150,453** canonical legal $C_4$-free $Q_4$ completions (covering all **1,226,436,381** labelled $C_4$-free $Q_4$ graphs).

## Files

- `PROOF.md` — full mathematical proof and flag-algebra formulation
- `certificate.txt` — exact integer certificate (104 KB, 13 PSD Gram blocks)
- `full.rs` — standalone zero-dependency Rust verifier (`rustc --edition 2021 -O -C overflow-checks=yes`)
- `VERIFICATION.txt` — exact replay output
- `AUDIT.md` — independent adversarial audit (verified all 13,150,453 numerators bit-for-bit, exact rational PSDness of all 13 blocks, inclusion–exclusion coverage of all 1,226,436,381 labelled $C_4$-free $Q_4$ graphs, and 190 finite-moment checks on $Q_4, Q_5, Q_6, Q_9$, layered $Q_7, Q_{10}$)
- `SPECTRAL_PARITY.md` — companion structural parity-curvature bound $B \ge \frac32 (2p - 1)_+^4$

## Reproduce

```bash
rustc --edition 2021 -O -C overflow-checks=yes full.rs -o verify
./verify certificate.txt - - hybrid
```
