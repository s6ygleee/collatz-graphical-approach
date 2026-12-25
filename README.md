# Numerical approach on Collatz conjecture: Lean formalization and verification scripts

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634120.svg)](https://doi.org/10.5281/zenodo.25634120)

Companion material for

> Youngik Lee, *Numerical approach on Collatz conjecture*, Preprints 202404.1570 (revised version, 2026),
> doi:10.20944/preprints202404.1570.

The manuscript is in `paper/`. This repository contains a Lean 4 formalization of basic lemmas and the Python
scripts that reproduce every table, figure and finite computation of the paper.

## Lean 4 (`CollatzLee.lean`)

Toolchain `leanprover/lean4:v4.32.1`, Mathlib `v4.32.1`. No `sorry`, no additional axioms.

| Lean name | Statement |
|---|---|
| `descent_implies_collatz` | if every `n > 1` has an iterate below `n`, every `n ≥ 1` reaches `1` |
| `iterate_run` | `T^[r] (2^r * w - 1) = 3^r * w - 1` for `w ≥ 1` (odd runs, Eq. (9)) |
| `iterate_partial_run` | `T^[j] (2^K * t - 1) = 3^j * (2^(K-j) * t) - 1` for `j ≤ K` |
| `no_uniform_descent_horizon` | `2^K - 1 < T^[j] (2^K - 1)` for `1 ≤ j ≤ K` |
| `one_block_cycle_equation` | `x + 1 = 2^L w` and `3^L w - 1 = 2^K x` imply `x (2^(K+L) - 3^L) = 3^L - 2^L` (Eq. (19)) |

Build:

```
lake exe cache get
lake build
```

## Python scripts (`code/`)

Python 3 with `numpy`, `scipy`, `matplotlib`. Exact rational or high-precision decimal arithmetic is used wherever
a proof depends on the result. Run from the repository root, e.g. `python code/lemma5_full_certificate.py`.

| Script | Reproduces |
|---|---|
| `gk_table_check.py` | Table 1 (levels `G_k`) |
| `draft_items_check.py` | Table 2 entries, Proposition 3 (digit structure), Lemma 7, Remark 2, Remark 3 |
| `lee_mu_table_check.py` | Proposition 2 and Table 3 (residues `mu`) |
| `region_figure.py` | Figure on `Col_2(X) < X` |
| `sine_figures.py` | Figures 4-7 (`s(N,L)` and its limit) |
| `sine_route_failures.py`, `sine_exception_classes.py` | range of the sine-integral lemma; classes A, B_j, C for `L ≤ 10^6` |
| `lemma5_exact.py` | Eq. (46) for `2 ≤ L ≤ 2500`, exact |
| `lemma5_full_certificate.py` | continued fraction of `log2 3`, best approximation, explicit bound `L_1 = 58,359,589` |
| `first_crossing_check.py` | Proposition 1 (first crossing) for odd `n < 2^20` |
| `uniform_d_check.py` | Lemma 8 and Theorem 3 for `d ∈ {-5,-3,-1,1,5,7}` |
| `integrality_coordinate.py` | least residues of long parity words (imports `decay_law_exact.py`, `decay_law.py`, `transient_chaos_tools.py`) |

## License

Code: MIT (see `LICENSE`). Manuscript in `paper/`: CC BY 4.0.

## Citation

Archive: Y. Lee, *Numerical approach on Collatz conjecture: Lean formalization and verification scripts*,
version 1.0.0, Zenodo (2026), doi:10.5281/zenodo.25634120. See also `CITATION.cff`.
