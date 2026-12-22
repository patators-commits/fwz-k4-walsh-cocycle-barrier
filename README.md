# Walsh Cocycle Discrepancy, Orthogonal-Array Parity, and Ballast $K_4$ Barriers for Iterative Graph Blowups

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of algebraic and spectral $K_4$ barriers in iterative graph-blowup extraction (`arXiv:2605.23301`): `ZMod t` orthogonal-array parity (`OA 3` vs. `¬ OA 4`), Walsh `3`-box discrepancy, and dense `≥ 1/64` $K_4$ ballast constructions with `(|S| + 1)^{{-3}}` common-neighborhood triangle decay.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`FwzK4WalshCocycleBarrier.orthogonal_array_iff_odd`** — `OA t ↔ Odd t` (`OA 3` and `¬ OA 4`).
2. **`FwzK4WalshCocycleBarrier.walsh_row_orthogonality`** — exact Walsh row-orthogonality on `Bool × (ZMod 2)^k`.
3. **`FwzK4WalshCocycleBarrier.walsh_box_discrepancy_and_half_density`** — `3`-box Parseval discrepancy and global `1/2` density.
4. **`FwzK4WalshCocycleBarrier.ballast_active_shrinkage_and_gamma_decay`** — `|S| · |active S| ≤ |U_k|` and `ballastGamma S ≤ (|S|+1)^{{-3}}`.
5. **`FwzK4WalshCocycleBarrier.ballast_countK4_exact_and_dense`** — `64 · countK4 k = |V_k|^4 + 6|V_k|^3 ≥ |V_k|^4`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `FwzK4WalshCocycleBarrier/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `FwzK4WalshCocycleBarrier/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `FwzK4WalshCocycleBarrier.lean` — top-level bridge connecting `FwzK4WalshCocycleBarrier/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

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
