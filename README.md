# Universal occupancy laws for random Latin walks without replacement

[Manuscript (PDF)](paper/main.pdf) · [Markdown](paper/main.md) · [LaTeX](paper/main.tex) · [Proof audit and exact statements](AUDIT.md)

Let $F_t$ be any predetermined sequence of Latin squares with $n$ states and $n$ colors. From a fixed state, apply every color once in a uniformly random permutation. This model includes **every finite group**, not just abelian groups.

## Results

| Uniform limit | Lean declaration |
|---|---|
| $\mathbb E[\max_{0\le m\le n}d_{\mathrm{TV}}(H_m,\mathrm{Pois}(m/n))]\to0$ | [`uniformOccupancy`, `rawUniformOccupancy`](FiniteGroupBirthday/Latin/MainTheorem.lean) |
| $\mathbb E[\max_{0\le m\le n}\lvert N_m/n-(1-e^{-m/n})\rvert^2]\to0$ | [`uniformRangeL2`](FiniteGroupBirthday/Latin/MainTheorem.lean) |
| $\mathbb E[\lvert N_n/n-(1-e^{-1})\rvert^2]\to0$ for arbitrary finite groups | [`finiteGroupRangeL2`](FiniteGroupBirthday/Latin/MainTheorem.lean) |
| $M_n/(\log n/\log\log n)\to1$ in probability | [`extremeClaim`](FiniteGroupBirthday/Latin/Stronger/ExtremeMain.lean) |
| Empirical count vectors for every fixed number of arbitrary deterministic time bins converge to product Poisson, with actual bin proportions as rates | [`empirical_product_poisson`](FiniteGroupBirthday/Latin/Stronger/FiniteBinsMain.lean) |

$H_m$ is the empirical local-count histogram over all $n$ sites, $N_m$ is the positive-prefix range, and $M_n$ is the largest full-time visit count. The initial state is not counted unless revisited. All assertions include the terminal visit and are uniform over schedules fixed before drawing the permutation. The finite-bin contract is the finite positive-excess sum (ordinary total variation for normalized laws); its vector event-supremum equivalence is not a separate Lean theorem.

The numerical constants and independent-allocation analogues are classical. The contribution is transfer to arbitrary deterministic Latin schedules under global depletion. See the paper's related-work section. The original abelian expectation theorem is kept separately in [lev-conjecture-lean](https://github.com/onemunanoyo/lev-conjecture-lean).

## Reproduce

Lean **4.28.0**, Mathlib commit **8f9d9cff6bd728b17a24e163c9402775d9e6a365**; the complete dependency manifest is locked.

```sh
lake exe cache get
bash scripts/replay.sh
```

Do not run `lake update` for a pinned replay. The replay checks every copied file's Git blob digest, builds the complete project, rejects proof placeholders and custom axioms, and prints axiom dependencies for all seven key declarations. The axiom audit matches fully qualified declaration names exactly and rejects duplicate or unexpected reports. The permitted axioms are only `Classical.choice`, `propext`, and `Quot.sound`.

The source files and dependency lock are byte-for-byte copies of a successful research build (source commit `0dcad580685204386e52b720e0a208455f2cdd9e`, 8089 build jobs). The [independent repository's replay](https://github.com/onemunanoyo/latin-walk-occupancy-lean/actions/runs/53167809839) also passed all 8089 build jobs and the seven-declaration axiom audit at commit `67b429dd88de6524d6429b42b1eb08124e56a8b8`. No human peer review is claimed. See [SOURCE-BLOBS.txt](SOURCE-BLOBS.txt) for the exact file identities. The legacy `Atoms.lean` and `Hybrid.lean` modules are retained to preserve this exact validated snapshot; they are not dependencies of the seven principal declarations.

## Paper

`paper/main.md` is the manuscript source, and `paper/main.tex` is the standalone LaTeX version. Build via `bash scripts/build-paper.sh` with Pandoc and XeLaTeX installed.

The PDF in this repository was generated from the LaTeX source and compiled successfully with XeLaTeX (12 pages).

## License

- The manuscript and its source (`paper/main.pdf`, `paper/main.tex`, `paper/main.md`) are licensed under [CC BY 4.0](paper/LICENSE). For attribution, cite the manuscript title and the [onemunanoyo/latin-walk-occupancy-lean repository](https://github.com/onemunanoyo/latin-walk-occupancy-lean), link the license, and indicate any changes.
- The original Lean source, scripts, and other repository files are licensed under the [Apache License, Version 2.0](LICENSE), except where otherwise indicated. Third-party dependencies retain their own licenses.
