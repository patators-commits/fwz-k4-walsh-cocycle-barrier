module

public import FwzK4WalshCocycleBarrier.Defs
public import FwzK4WalshCocycleBarrier.Core

@[expose] public section

namespace FwzK4WalshCocycleBarrier

open Finset

theorem orthogonal_array_iff_odd :
    (∀ t : ℕ, 0 < t → (OA t ↔ Odd t)) ∧ OA 3 ∧ ¬ OA 4 :=
  ⟨fun _ ht => Core.A2.oa_iff_odd ht, Core.A2.oa_three, Core.A2.not_oa_four⟩

theorem walsh_row_orthogonality (k : ℕ) (x y : U k) :
    (∑ b : V k, W x b) = 0 ∧
    (∑ b : V k, W x b * W y b) = if x = y then (Fintype.card (V k) : ℝ) else 0 :=
  ⟨Core.A3.row_zero x, Core.A3.row_orthogonal x y⟩

theorem walsh_box_discrepancy_and_half_density (k : ℕ) (X Y Z : Finset (V k)) :
    (2 * edges X Y Z - volume X Y Z) ^ 2 ≤
      (Fintype.card (V k) : ℝ) * volume X Y Z * ((Y.card : ℝ) + (Z.card : ℝ)) ∧
    2 * edges (Finset.univ : Finset (V k)) Finset.univ Finset.univ =
      (Fintype.card (V k) : ℝ) ^ 3 :=
  ⟨Core.A3.rectangle X Y Z, (Core.A3.exact_halves k).1⟩

theorem ballast_active_shrinkage_and_gamma_decay (k : ℕ) (S : Finset (V k)) :
    (S.card : ℝ) * ((active S).card : ℝ) ≤ (Fintype.card (U k) : ℝ) ∧
    ballastGamma S ≤ (1 / ((S.card : ℝ) + 1)) ^ 3 :=
  ⟨Core.Ballast.common_active_bound S, Core.Ballast.gamma_bound S⟩

theorem ballast_countK4_exact_and_dense (k : ℕ) :
    64 * countK4 k = (Fintype.card (V k) : ℝ) ^ 4 + 6 * (Fintype.card (V k) : ℝ) ^ 3 ∧
    (Fintype.card (V k) : ℝ) ^ 4 ≤ 64 * countK4 k :=
  ⟨Core.Ballast.countK4_exact k, Core.Ballast.countK4_dense k⟩

end FwzK4WalshCocycleBarrier
