# Extremal Subspace Structure of Walsh Discrepancy, Sharp $2^{\lfloor k/2 \rfloor}$ $K_4$-Blowup Ceilings on Regular Walsh Graphs, and Clean-Subset Obstructions to Iterative $K_3 \to K_4$ Blowup Extraction

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization establishing spectral, extremal, and graph-theoretic barriers separating $K_3$ from $K_4$ in iterative one-vertex-at-a-time graph blowup extraction (in the setting of Fox, Wigderson, and Zhou, `arXiv:2605.23301`).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`FwzK4WalshCocycleBarrier.walsh_subspace_and_antipodal_3box_extremizer_classification`** — Proves `walshBoxSum(A, B)^2 ≤ |A| |B| 2^k` with exact structural equality characterization `IsSubspace A ∧ B = perp A` for non-empty sets in $\mathbb{F}_2^k$, together with symmetric `3`-box discrepancy `triadDisc(X, Y, Z)^2 ≤ |X| |Y| |Z| min(|X|, |Y|, |Z|) 2^k`, sharpness witnesses, and complete `3`-box extremizer classification (`IsAntipodallyPure X, Y, Z`, convolution-fiber energy saturation, and row-indicator proportionality).
2. **`FwzK4WalshCocycleBarrier.walsh_regular_graph_dense_K4_and_sharp_sqrt_blowup_ceiling`** — On the $2^k$-regular `2`-graph `walshAdj` over `V k` ($|V_k| = 2^{k+1}$), proves exact `4`-clique count $64 |\mathrm{K4Set}(k)| = |V_k|^4 + 3 \cdot 2^{3k+4} > |V_k|^4$, proves the **sharp two-sided $K_4[t]$ blowup ceiling** $t \le 2^{\lfloor k/2 \rfloor}$ ($2 t^2 \le |V_k|$) across all `4`-partite blowups with constructive isotropic attainment, and proves $2 |S| |\mathrm{commonNbr}(S)| \le |V_k|$ and $8 |S|^3 |\mathrm{commonK3Set}(S)| \le |V_k|^3$ seed-neighborhood shrinkage.
3. **`FwzK4WalshCocycleBarrier.ballast_clean_subset_k3_to_k4_lifting_obstruction`** — Formalizes the $K_3 \to K_4$ clean-subset lifting reduction (`TriangleOracle ∧ CleanSubsetSelection → ∃ Complete4 K_4[t]`) and proves that on `BallastGraph4 k` ($\ge 1/64$ global $K_4$ density and $|\mathrm{common}(S)| \ge |V_k|/2$ for all $S$), **every** triple of cleaned subsets `X, Y, Z` inside `S`'s common neighborhood satisfies $8 |S|^3 \mathrm{TriCount}(X, Y, Z) \le |V_k|^3$, rendering `CleanSubsetSelection` impossible for all linear subset floors $M_0 \ge \alpha |V_k|$ whenever $8 \alpha^3 \gamma_0 t^3 > 1$.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
