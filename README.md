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
| Fixed interior density $0<\alpha<1$: joint atom probabilities at finitely many distinct prescribed sites converge to those of independent Poisson variables | [`fixedSiteAtom_real`](FiniteGroupBirthday/Latin/Stronger/RealInterior.lean) |
| Empirical count vectors for every fixed number of arbitrary deterministic time bins converge to product Poisson, with actual bin proportions as rates | [`empirical_product_poisson`](FiniteGroupBirthday/Latin/Stronger/FiniteBinsMain.lean) |

$H_m$ is the empirical local-count histogram over all $n$ sites, $N_m$ is the positive-prefix range, and $M_n$ is the largest full-time visit count. The initial state is not counted unless revisited. The empirical and maximum-load assertions include the terminal visit. All assertions are uniform over schedules fixed before drawing the permutation. The finite-bin positive-excess sum is now formally identified with ordinary total variation over all count-vector events in [`FiniteBinsTV.lean`](FiniteGroupBirthday/Latin/Stronger/FiniteBinsTV.lean). The maximum-load and finite-bin laws are also explicitly transported to arbitrary finite labels and arbitrary finite groups in [`ExtremeTransport.lean`](FiniteGroupBirthday/Latin/Stronger/ExtremeTransport.lean) and [`FiniteBinsTransport.lean`](FiniteGroupBirthday/Latin/Stronger/FiniteBinsTransport.lean). The prescribed-site atom limit excludes the terminal density $\alpha=1$.

The numerical constants and independent-allocation analogues are classical. The contribution is transfer to arbitrary deterministic Latin schedules under global depletion. See the paper's related-work section. The original abelian expectation theorem is kept separately in [lev-conjecture-lean](https://github.com/onemunanoyo/lev-conjecture-lean).

## Reproduce

Lean **4.28.0**, Mathlib commit **8f9d9cff6bd728b17a24e163c9402775d9e6a365**; the complete dependency manifest is locked.

```sh
lake exe cache get
bash scripts/replay.sh
```

Do not run `lake update` for a pinned replay. The replay checks every copied file's Git blob digest, builds the complete project, rejects proof placeholders and custom axioms, and prints axiom dependencies for all 17 principal and seven supporting declarations. The axiom audit matches fully qualified declaration names exactly and rejects duplicate or unexpected reports. The permitted axioms are only `Classical.choice`, `propext`, and `Quot.sound`.

The original source snapshot (`0dcad580685204386e52b720e0a208455f2cdd9e`) passed 8089 build jobs. The extended source snapshot (`c625277451e65f20696899462e9d2f4268df1ed7`) passed 8094 build jobs and an audit of 17 principal and seven supporting declarations. Five modules were added and only the root import file was modified; all other pinned source files are unchanged. This repository replays that extended snapshot in its own [CI](https://github.com/onemunanoyo/latin-walk-occupancy-lean/actions/workflows/lean.yml). No human peer review is claimed. See [SOURCE-BLOBS.txt](SOURCE-BLOBS.txt) for exact file identities. The legacy `Atoms.lean` and `Hybrid.lean` modules remain to preserve the original validated source closure.

## Paper

`paper/main.md` is the manuscript source, and `paper/main.tex` is the standalone LaTeX version. Build via `bash scripts/build-paper.sh` with Pandoc and XeLaTeX installed.

The PDF in this repository was generated from the LaTeX source and compiled successfully with XeLaTeX (12 pages).

## License

- The manuscript and its source (`paper/main.pdf`, `paper/main.tex`, `paper/main.md`) are licensed under [CC BY 4.0](paper/LICENSE). For attribution, cite the manuscript title and the [onemunanoyo/latin-walk-occupancy-lean repository](https://github.com/onemunanoyo/latin-walk-occupancy-lean), link the license, and indicate any changes.
- The original Lean source, scripts, and other repository files are licensed under the [Apache License, Version 2.0](LICENSE), except where otherwise indicated. Third-party dependencies retain their own licenses.
