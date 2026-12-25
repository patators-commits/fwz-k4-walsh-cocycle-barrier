module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Antipodal Walsh `3`-Box Discrepancy, Extremal Equality Classification, Orthogonal-Array Parity, and Iterative One-Vertex-at-a-Time `K_4` Blowup Extraction Barriers

Standalone statement surface formalizing algebraic, spectral, and operational barriers separating
`3`-clique from `4`-clique iterative vertex-by-vertex blowup extraction (in the setting of Fox,
Wigderson, and Zhou, `arXiv:2605.23301`, and Chapter 5 / companion analysis of
`doi:10.5281/zenodo.25601139`):
1. Antipodal Fourier–Parseval Walsh `3`-box discrepancy `disc(X,Y,Z)^2 ≤ 2^k |X| (|Z|^2 ν(Y) + |Y|^2 ν(Z)) ≤ 2^k |X||Y||Z|(|Y|+|Z|)`
   with exact optimal global constant `1/2` (`Sharp k`) and exact `3`-condition extremal rectangle
   equality characterization (`Extremal X Y Z`);
2. General linear `4`-constraint orthogonal-array parity over `ZMod t` (`OA t ↔ Odd t`, `OA 3`, `¬ OA 4`);
3. Ballast `4`-partite construction with exact global `K_4` count `64 · countK4 k = |V_k|^4 + 6 |V_k|^3 ≥ |V_k|^4`
   (`≥ 1/64` density) alongside common-neighborhood active-fiber shrinkage `|S| · |active S| ≤ 2^k`
   and cubic induced triangle-density collapse `ballastGamma S ≤ (|S| + 1)^{-3}`; and
4. Operational iterative one-vertex-at-a-time blowup extraction barrier (`Picks k t S`): any stepwise
   fourth-part blowup extractor requiring common-neighborhood triangle density `≥ γ > 0` halts at
   `(t + 1)^3 ≤ 1 / γ` (`O(1)` stoppage independent of `|V_k| = 2^{k+1}`), while inside the Walsh
   tripartite phase hypergraph any monochromatic blowup box `X × Y × Z` satisfies
   `|X||Y||Z| ≤ 2^k (|Y| + |Z|)` (capping balanced `t × t × t` monochromatic extraction at
   `t^2 ≤ 2^{k+1} = |V_k|`, and `(1/2 + ε)`-dense boxes at `(2ε)^2 |X||Y||Z| ≤ 2^k (|Y| + |Z|)`).
-/

namespace FwzK4WalshCocycleBarrier

open Finset
open scoped Classical

noncomputable section

abbrev U (k : ℕ) := Fin k → Bool
abbrev V (k : ℕ) := Bool × U k
abbrev n (k : ℕ) : ℤ := 2 ^ k

variable {k : ℕ}

def bitSign (a b : Bool) : ℤ :=
  if a = true ∧ b = true then -1 else 1

def H (x u : U k) : ℤ := ∏ i : Fin k, bitSign (x i) (u i)

def W (x : U k) (b : V k) : ℤ :=
  if b.1 = true then -H x b.2 else H x b.2

def phase (a b c : V k) : ℤ :=
  if a.1 = true then W a.2 c else W a.2 b

def half (T : Finset (V k)) (s : Bool) : Finset (U k) :=
  univ.filter fun u => (s, u) ∈ T

def delta (T : Finset (V k)) (u : U k) : ℤ :=
  (if (false, u) ∈ T then 1 else 0) -
  (if (true, u) ∈ T then 1 else 0)

def nu (T : Finset (V k)) : ℤ :=
  ((univ : Finset (U k)).filter fun u =>
    ¬ ((false, u) ∈ T ↔ (true, u) ∈ T)).card

def row (T : Finset (V k)) (x : U k) : ℤ := ∑ b ∈ T, W x b

def R (P : Finset (U k)) (T : Finset (V k)) : ℤ :=
  ∑ x ∈ P, row T x

def edges (X Y Z : Finset (V k)) : ℕ :=
  ((X ×ˢ (Y ×ˢ Z)).filter fun p =>
    phase p.1 p.2.1 p.2.2 = -1).card

def vol (X Y Z : Finset (V k)) : ℤ :=
  (X.card : ℤ) * Y.card * Z.card

def disc (X Y Z : Finset (V k)) : ℤ :=
  vol X Y Z - 2 * (edges X Y Z : ℤ)

def BoxBound (X Y Z : Finset (V k)) : Prop :=
  disc X Y Z =
    (Z.card : ℤ) * R (half X false) Y + (Y.card : ℤ) * R (half X true) Z ∧
  disc X Y Z ^ 2 ≤ n k * (X.card : ℤ) *
    ((Z.card : ℤ) ^ 2 * nu Y + (Y.card : ℤ) ^ 2 * nu Z) ∧
  n k * (X.card : ℤ) *
    ((Z.card : ℤ) ^ 2 * nu Y + (Y.card : ℤ) ^ 2 * nu Z) ≤
    n k * vol X Y Z * ((Y.card : ℤ) + Z.card)

def Extremal (X Y Z : Finset (V k)) : Prop :=
  disc X Y Z ^ 2 = n k * vol X Y Z * ((Y.card : ℤ) + Z.card) ↔
  R (half X false) Y ^ 2 = n k * ((half X false).card : ℤ) * Y.card ∧
  R (half X true) Z ^ 2 = n k * ((half X true).card : ℤ) * Z.card ∧
  R (half X false) Y = R (half X true) Z

def Sharp (k : ℕ) : Prop :=
  (∀ X Y Z : Finset (V k), 2 * disc X Y Z ^ 2 ≤
    (Fintype.card (V k) : ℤ) * vol X Y Z * ((Y.card : ℤ) + Z.card)) ∧
  ∃ X Y Z : Finset (V k), 0 < vol X Y Z ∧ edges X Y Z = 0 ∧
    2 * disc X Y Z ^ 2 =
      (Fintype.card (V k) : ℤ) * vol X Y Z * ((Y.card : ℤ) + Z.card)

/-- Two-variable linear Latin constraint `a * x + b * y` over `ZMod t`. -/
def Latin {t : ℕ} (a b : ZMod t) : Prop :=
  (∀ x : ZMod t, Function.Bijective (fun y : ZMod t => a * x + b * y)) ∧
  (∀ y : ZMod t, Function.Bijective (fun x : ZMod t => a * x + b * y))

/-- Linear `4`-constraint orthogonal array over `ZMod t` (`x, y, a x + b y, c x + d y`). -/
def OA (t : ℕ) : Prop :=
  ∃ a b c d : ZMod t, Latin a b ∧ Latin c d ∧
    Function.Bijective (fun p : ZMod t × ZMod t =>
      (a * p.1 + b * p.2, c * p.1 + d * p.2))

def spoke (a b : V k) : Prop := a.1 = true ∨ W a.2 b = 1

def crossEdge (a b : V k) : Prop := a.1 = false ∧ b.1 = false

def common (S : Finset (V k)) : Finset (V k) :=
  univ.filter fun a => ∀ b ∈ S, spoke a b

def active (S : Finset (V k)) : Finset (U k) := half (common S) false

def triangles (S : Finset (V k)) : Finset (U k × U k × U k) :=
  (active S).product ((active S).product (active S))

def countK4 (k : ℕ) : ℕ := ∑ b : V k, (triangles {b}).card

def ballastGamma (S : Finset (V k)) : ℝ :=
  ((triangles S).card : ℝ) / ((common S).card : ℝ) ^ 3

/-- Operational one-vertex-at-a-time fourth-part blowup selection process inserting `t` distinct vertices. -/
inductive Picks (k : ℕ) : ℕ → Finset (V k) → Prop
  | start : Picks k 0 ∅
  | step {t : ℕ} {S : Finset (V k)} {b : V k} :
      Picks k t S → b ∉ S → Picks k (t + 1) (insert b S)

def Mono (X Y Z : Finset (V k)) : Prop :=
  edges X Y Z = 0 ∨ (edges X Y Z : ℤ) = vol X Y Z

/-- **Antipodal Walsh `3`-Box Discrepancy, Sharp `1/2` Constant & Exact Extremal Equality Classification**:
for all `k : ℕ` and all tripartite boxes `X, Y, Z ⊆ V k` (`|V k| = 2^(k + 1)`), the signed discrepancy
`disc X Y Z = vol X Y Z - 2 * edges X Y Z` satisfies the antipodal Parseval inequality `BoxBound X Y Z`,
achieves exact global constant `1/2` on non-empty monochromatic witnesses (`Sharp k`), and for non-empty
`Y, Z` attains `disc X Y Z ^ 2 = 2^k * vol X Y Z * (|Y| + |Z|)` **if and only if** both half-rectangles
saturate Cauchy–Parseval with equal signed sum (`Extremal X Y Z`). -/
theorem walsh_antipodal_box_discrepancy_and_extremal_equality (k : ℕ) :
    (∀ X Y Z : Finset (V k), BoxBound X Y Z ∧
      (Y.Nonempty → Z.Nonempty → Extremal X Y Z)) ∧ Sharp k := by
  sorry

/-- **General Linear `4`-Constraint Orthogonal-Array Parity Obstruction over `ZMod t`**:
a `4`-column linear orthogonal array `OA t` (`x, y, a x + b y, c x + d y` with pairwise Latin projections)
exists over `ZMod t` (`t > 0`) **if and only if** `t` is odd; in particular `OA 3` holds whereas `OA 4` is impossible. -/
theorem orthogonal_array_parity_obstruction :
    (∀ t : ℕ, 0 < t → (OA t ↔ Odd t)) ∧ OA 3 ∧ ¬ OA 4 := by
  sorry

/-- **Dense `≥ 1/64` Global `K_4` Count vs. Cubic Common-Neighborhood Triangle Collapse**:
in the ballast construction on `V k` (`|V k| = 2^(k + 1)`), global `4`-cliques satisfy the exact identity
`64 * countK4 k = |V k|^4 + 6 * |V k|^3 ≥ |V k|^4`, yet for every fourth-part vertex set `S ⊆ V k`,
common-neighborhood active fibers obey `|S| * |active S| ≤ 2^k` and induced common-neighborhood triangle
density decays cubically as `ballastGamma S ≤ 1 / (|S| + 1)^3`. -/
theorem ballast_dense_K4_vs_common_neighborhood_collapse (k : ℕ) :
    (64 * countK4 k =
       Fintype.card (V k) ^ 4 + 6 * Fintype.card (V k) ^ 3 ∧
     Fintype.card (V k) ^ 4 ≤ 64 * countK4 k) ∧
    ∀ S : Finset (V k),
      (S.card : ℤ) * (active S).card ≤ n k ∧
      ballastGamma S ≤ 1 / ((S.card : ℝ) + 1) ^ 3 := by
  sorry

/-- **Operational Iterative One-Vertex-at-a-Time `K_4` Blowup Extraction Barrier**:
(1) every `t`-step one-vertex-at-a-time fourth-part selection `Picks k t S` maintaining common-neighborhood
triangle density `ballastGamma S ≥ γ > 0` halts within `(t + 1)^3 ≤ 1 / γ` steps (constant `O(γ^{-1/3})`
fourth-part ceiling independent of `|V k| = 2^(k + 1)`); and
(2) in the Walsh tripartite phase hypergraph on `V k`, every monochromatic box `Mono X Y Z` satisfies
`|X||Y||Z| ≤ 2^k (|Y| + |Z|)` — capping every balanced `t × t × t` monochromatic blowup at the square-root
barrier `t^2 ≤ 2^(k + 1) = |V k|` — while every `(1/2 + ε)`-dense box (`ε > 0`) obeys
`(2ε)^2 |X||Y||Z| ≤ 2^k (|Y| + |Z|)`. -/
theorem iterative_one_vertex_blowup_extraction_barrier (k : ℕ) :
    (∀ (t : ℕ) (S : Finset (V k)), Picks k t S →
      S.card = t ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ ballastGamma S →
        ((t : ℝ) + 1) ^ 3 ≤ 1 / γ) ∧
    (∀ X Y Z : Finset (V k),
      (Mono X Y Z →
        (X.card : ℤ) * Y.card * Z.card ≤ n k * ((Y.card : ℤ) + Z.card) ∧
        ∀ t : ℕ, X.card = t → Y.card = t → Z.card = t →
          t ^ 2 ≤ 2 ^ (k + 1) ∧ 2 ^ (k + 1) = Fintype.card (V k)) ∧
      (∀ ε : ℝ, 0 < ε →
        (1 / 2 + ε) * (vol X Y Z : ℝ) ≤ (edges X Y Z : ℝ) →
        (2 * ε) ^ 2 * (vol X Y Z : ℝ) ≤
          (n k : ℝ) * ((Y.card : ℝ) + Z.card))) := by
  sorry

end

end FwzK4WalshCocycleBarrier
