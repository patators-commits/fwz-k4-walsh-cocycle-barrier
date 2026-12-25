# Antipodal Walsh `3`-Box Discrepancy, Extremal Equality Classification, Orthogonal-Array Parity, and Iterative $K_4$ Blowup Extraction Barriers

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of algebraic, spectral, and operational barriers separating $K_3$ from $K_4$ in iterative one-vertex-at-a-time graph blowup extraction (in the setting of Fox, Wigderson, and Zhou, `arXiv:2605.23301`).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`FwzK4WalshCocycleBarrier.walsh_antipodal_box_discrepancy_and_extremal_equality`** — Proves the antipodal Fourier–Parseval Walsh `3`-box discrepancy bound `disc(X,Y,Z)^2 ≤ 2^k |X| (|Z|^2 ν(Y) + |Y|^2 ν(Z)) ≤ 2^k |X||Y||Z|(|Y|+|Z|)`, establishes sharpness of the global constant `1/2` on non-empty monochromatic boxes (`Sharp k`), and characterizes exact equality (`Extremal X Y Z`) via simultaneous Cauchy–Parseval saturation and equal signed sums across both half-rectangles.
2. **`FwzK4WalshCocycleBarrier.orthogonal_array_parity_obstruction`** — Proves over `ZMod t` (`t > 0`) that a general `4`-column linear orthogonal array `OA t` (`x, y, a x + b y, c x + d y` with pairwise Latin projections) exists **if and only if** `t` is odd (`OA 3` holds, `¬ OA 4`).
3. **`FwzK4WalshCocycleBarrier.ballast_dense_K4_vs_common_neighborhood_collapse`** — Proves in the ballast $K_4$ construction on `V k` (`|V k| = 2^{k+1}`) that `64 · countK4 k = |V k|^4 + 6 |V k|^3 ≥ |V k|^4` (uniform `≥ 1/64` global $K_4$ density), while for every fourth-part vertex set `S ⊆ V k`, common-neighborhood active fibers satisfy `|S| · |active S| ≤ 2^k` and induced common-neighborhood triangle density decays cubically as `ballastGamma S ≤ 1 / (|S| + 1)^3`.
4. **`FwzK4WalshCocycleBarrier.iterative_one_vertex_blowup_extraction_barrier`** — Links common-neighborhood decay and Walsh `3`-box discrepancy directly to iterative one-vertex-at-a-time blowup extraction (`Picks k t S`): (i) any stepwise fourth-part selector requiring common-neighborhood triangle density `ballastGamma S ≥ γ > 0` halts within `(t + 1)^3 ≤ 1 / γ` steps (`O(γ^{-1/3})` stoppage independent of `|V k| = 2^{k+1}`), and (ii) in the Walsh tripartite phase hypergraph, every monochromatic box `Mono X Y Z` satisfies `|X||Y||Z| ≤ 2^k (|Y| + |Z|)` (capping balanced `t × t × t` monochromatic blowups at `t^2 ≤ 2^{k+1} = |V k|`), while every `(1/2 + ε)`-dense box (`ε > 0`) satisfies `(2ε)^2 |X||Y||Z| ≤ 2^k (|Y| + |Z|)`.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
