module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Walsh `2`-Cocycle Discrepancy, Orthogonal-Array Parity Obstructions, and Ballast `K_4` Barriers for One-Vertex-at-a-Time Blowups

Standalone statement surface formalizing structural obstructions to lifting `K_3` blowup methods
to `4`-cliques `K_4` (in the context of Fox, Wigderson, and Zhou, `arXiv:2605.23301`): orthogonal
array parity (`OA t ↔ Odd t`, `¬ OA 4`), Parseval Walsh `3`-box discrepancy, common-neighborhood
ballast triangle decay `≤ (|S| + 1)^{-3}`, and exact `1/64` dense `K_4` fiber counts.
-/

namespace FwzK4WalshCocycleBarrier

open Finset
open scoped BigOperators Classical

def Sep {R : Type*} (f g : R → R → R) : Prop :=
  ∀ i j u v, f i j = f u v → g i j = g u v → i = u ∧ j = v

def OA (t : ℕ) : Prop :=
  let x : ZMod t → ZMod t → ZMod t := fun i _ => i
  let y : ZMod t → ZMod t → ZMod t := fun _ j => j
  let z : ZMod t → ZMod t → ZMod t := fun i j => i + j
  let w : ZMod t → ZMod t → ZMod t := fun i j => i + 2 * j
  Sep x y ∧ Sep x z ∧ Sep x w ∧ Sep y z ∧ Sep y w ∧ Sep z w

abbrev Bit := ZMod 2
abbrev U (k : ℕ) := Fin k → Bit
abbrev V (k : ℕ) := Bool × U k

def dot {k : ℕ} (x y : U k) : Bit := ∑ i : Fin k, x i * y i
def sign (a : Bit) : ℝ := if a = 0 then 1 else -1

def W {k : ℕ} (x : U k) (b : V k) : ℝ :=
  if b.1 then -sign (dot x b.2) else sign (dot x b.2)

def phase {k : ℕ} (a b c : V k) : ℝ :=
  if a.1 then W a.2 c else W a.2 b

def H {k : ℕ} (a b c : V k) : Prop := phase a b c = -1

def boxSum {k : ℕ} (X Y Z : Finset (V k)) (f : V k → V k → V k → ℝ) : ℝ :=
  ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, f a b c

def volume {k : ℕ} (X Y Z : Finset (V k)) : ℝ :=
  (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ)

noncomputable def edges {k : ℕ} (X Y Z : Finset (V k)) : ℝ :=
  boxSum X Y Z (fun a b c => if H a b c then 1 else 0)

noncomputable def active {k : ℕ} (S : Finset (V k)) : Finset (U k) :=
  Finset.univ.filter (fun x => ∀ b ∈ S, W x b = 1)

noncomputable def ballastGamma {k : ℕ} (S : Finset (V k)) : ℝ :=
  (((active S).card : ℝ) / ((Fintype.card (U k) : ℝ) + ((active S).card : ℝ))) ^ 3

noncomputable def degree {k : ℕ} (b : V k) : ℝ :=
  ∑ x : U k, if W x b = 1 then (1 : ℝ) else 0

noncomputable def countK4 (k : ℕ) : ℝ :=
  ∑ b : V k, degree b ^ 3


/-- Linear `4`-constraint orthogonal-array parity characterization over `ZMod t`: `OA t` holds
if and only if `t` is odd (`OA 3` holds, while `OA 4` is impossible). -/
theorem orthogonal_array_iff_odd :
    (∀ t : ℕ, 0 < t → (OA t ↔ Odd t)) ∧ OA 3 ∧ ¬ OA 4 := by
  sorry

/-- Exact Walsh row-orthogonality on `V k = Bool × (ZMod 2)^k` (`|V k| = 2^(k + 1)`). -/
theorem walsh_row_orthogonality (k : ℕ) (x y : U k) :
    (∑ b : V k, W x b) = 0 ∧
    (∑ b : V k, W x b * W y b) = if x = y then (Fintype.card (V k) : ℝ) else 0 := by
  sorry

/-- Tripartite `3`-box Parseval discrepancy bound and exact global `1/2` edge density for the
Walsh phase hypergraph `H`. -/
theorem walsh_box_discrepancy_and_half_density (k : ℕ) (X Y Z : Finset (V k)) :
    (2 * edges X Y Z - volume X Y Z) ^ 2 ≤
      (Fintype.card (V k) : ℝ) * volume X Y Z * ((Y.card : ℝ) + (Z.card : ℝ)) ∧
    2 * edges (Finset.univ : Finset (V k)) Finset.univ Finset.univ =
      (Fintype.card (V k) : ℝ) ^ 3 := by
  sorry

/-- Ballast common-neighborhood active-fiber shrinkage `|S| · |active S| ≤ |U k|` and cubic
triangle-density decay `ballastGamma S ≤ (1 / (|S| + 1))^3` across fourth-part subsets `S`. -/
theorem ballast_active_shrinkage_and_gamma_decay (k : ℕ) (S : Finset (V k)) :
    (S.card : ℝ) * ((active S).card : ℝ) ≤ (Fintype.card (U k) : ℝ) ∧
    ballastGamma S ≤ (1 / ((S.card : ℝ) + 1)) ^ 3 := by
  sorry

/-- Exact `K_4` fiber count `64 · countK4 k = |V k|^4 + 6 |V k|^3 ≥ |V k|^4` confirming uniform
`≥ 1/64` global `4`-clique density despite `(|S| + 1)^{-3}` common-neighborhood triangle decay. -/
theorem ballast_countK4_exact_and_dense (k : ℕ) :
    64 * countK4 k = (Fintype.card (V k) : ℝ) ^ 4 + 6 * (Fintype.card (V k) : ℝ) ^ 3 ∧
    (Fintype.card (V k) : ℝ) ^ 4 ≤ 64 * countK4 k := by
  sorry

end FwzK4WalshCocycleBarrier
