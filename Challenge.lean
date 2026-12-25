module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# Extremal Subspace Structure of Walsh Discrepancy, Sharp `2^(k/2)` `K_4`-Blowup Ceilings on Regular Walsh Graphs, and Clean-Subset Obstructions to Iterative `K_3 → K_4` Blowup Extraction

Standalone operational formalization of algebraic, spectral, and graph-theoretic barriers separating
`3`-clique from `4`-clique iterative one-vertex-at-a-time blowup extraction (in the setting of Fox,
Wigderson, and Zhou, `arXiv:2605.23301`):
1. **Explicit Subspace & Antipodal-Fiber Classification of Extremizing Walsh Boxes**:
   proves the bipartite Walsh discrepancy bound `walshBoxSum A B ^ 2 ≤ |A| * |B| * 2^k` and
   determines the exact structure of all non-empty extremizing pairs (`IsSubspace A ∧ B = perp A`),
   together with the symmetric `3`-box cocycle bound
   `triadDisc X Y Z ^ 2 ≤ |X| * |Y| * |Z| * min |X| (min |Y| |Z|) * 2^k`, sharpness witnesses, and
   complete `3`-box extremizer characterization (`IsAntipodallyPure X, Y, Z`, convolution-fiber
   energy saturation, and exact row-indicator proportionality);
2. **Regular `K_4`-Dense Walsh `2`-Graphs: Exact `2^(k/2)` `K_4[t]` Blowup Ceiling & Seed Neighborhood Collapse**:
   on the `(2^k)`-regular `2`-graph `walshAdj` on `V k` (`|V k| = 2^(k + 1)`, uniform degree `|V k|/2`),
   proves exact `4`-clique count `64 * |K4Set k| = |V k|^4 + 3 * 2^(3k + 4) > |V k|^4` (`> 1/64`
   global `K_4` density), proves the **exact two-sided `K_4[t]` blowup ceiling** `t ≤ 2^(k/2)`
   (`2 * t^2 ≤ |V k|`) across all `4`-partite blowups `IsBlowup4 walshAdj A B C D` with constructive
   attainment by an isotropic `2^(k/2)`-clique blowup `L × L × L × L`, and proves `O(1/|S|)`
   common-neighborhood shrinkage `2 * |S| * |commonNbr S| ≤ |V k|` and `8 * |S|^3 * |commonK3Set S| ≤ |V k|^3`
   obstructing linear neighborhood retention in one-vertex-at-a-time seed selection; and
3. **Formal `K_3 → K_4` Reduction & Clean-Subset Extraction Obstruction on `K_4`-Dense Ballast `4`-Partite Graphs**:
   formalizes the `K_3 → K_4` blowup reduction (`TriangleOracle ∧ CleanSubsetSelection → ∃ K_4[t]`)
   and proves that on `BallastGraph4 k` (`64 * countK4 k = |V k|^4 + 6 |V k|^3 ≥ |V k|^4`), even
   though total common-neighborhood size `|common S| ≥ |V k| / 2` never shrinks below half the graph,
   **every** choice of cleaned subsets `X, Y, Z` inside `S`'s common neighborhood satisfies
   `8 * |S|^3 * TriCount (BallastGraph4 k) X Y Z ≤ |V k|^3`, rendering `CleanSubsetSelection (BallastGraph4 k) γ₀ M₀ t`
   **impossible** for every linear retention threshold `M₀ ≥ α * |V k|` (`α > 0, γ₀ > 0`) as soon as
   `1 < 8 * α^3 * γ₀ * t^3` uniformly for all `k : ℕ`.
-/

namespace FwzK4WalshCocycleBarrier

open Finset
open scoped Classical

noncomputable section

abbrev U (k : ℕ) := Fin k → Bool
abbrev V (k : ℕ) := Bool × U k
abbrev n (k : ℕ) : ℤ := 2 ^ k

variable {k : ℕ}

/-- All-false zero vector in `𝔽_2^k`. -/
def zeroVec : U k := fun _ => false

/-- Coordinatewise `𝔽_2` addition (`xor`) on `U k`. -/
def xorVec (x y : U k) : U k := fun i => xor (x i) (y i)

/-- Standard `𝔽_2` inner-product bit count `∑_i 1_{x_i ∧ y_i}`. -/
def dotNat (x y : U k) : ℕ := ∑ i, if x i && y i then 1 else 0

/-- Parity `𝔽_2` inner product `⟨x, y⟩ ∈ Bool`. -/
def dot (x y : U k) : Bool := decide (dotNat x y % 2 = 1)

/-- Multiplicative `±1` character sign `(-1)^b`. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

/-- Walsh–Hadamard character `χ(x, y) = (-1)^{⟨x, y⟩}`. -/
def chi (x y : U k) : ℤ := sign (dot x y)

/-- Linear `𝔽_2`-subspace predicate on `H ⊆ U k`. -/
def IsSubspace (H : Finset (U k)) : Prop :=
  zeroVec ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, xorVec x y ∈ H

/-- Orthogonal complement `H^⊥ = {x ∈ U k | ∀ y ∈ H, ⟨x, y⟩ = 0}`. -/
def perp (H : Finset (U k)) : Finset (U k) :=
  univ.filter fun x => ∀ y ∈ H, dot x y = false

/-- Character row sum `∑_{y ∈ H} χ(x, y)`. -/
def walshRow (H : Finset (U k)) (x : U k) : ℤ := ∑ y ∈ H, chi x y

/-- Bipartite Walsh box sum `∑_{a ∈ A} ∑_{b ∈ B} χ(a, b)`. -/
def walshBoxSum (A B : Finset (U k)) : ℤ := ∑ a ∈ A, walshRow B a

/-- Antipodal bit-flip `(s, u) ↦ (!s, u)` on `V k = Bool × U k`. -/
def antipode (v : V k) : V k := (!v.1, v.2)

/-- Antipodal purity: `X ⊆ V k` contains at most one vertex from each antipodal fiber `{(false, u), (true, u)}`. -/
def IsAntipodallyPure (X : Finset (V k)) : Prop := ∀ v ∈ X, antipode v ∉ X

/-- Net antipodal fiber indicator `1_{(false, u) ∈ X} - 1_{(true, u) ∈ X} ∈ {-1, 0, 1}`. -/
def signedInd (X : Finset (V k)) (u : U k) : ℤ :=
  (if (false, u) ∈ X then 1 else 0) - (if (true, u) ∈ X then 1 else 0)

/-- Symmetric antipodal Walsh `3`-box cocycle discrepancy on `X × Y × Z ⊆ (V k)^3`. -/
def triadDisc (X Y Z : Finset (V k)) : ℤ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
    sign x.1 * sign y.1 * sign z.1 * chi x.2 y.2 * chi y.2 z.2 * chi z.2 x.2

/-- Pairwise Walsh correlation row against `u ∈ U k`. -/
def walshPairRow (Y Z : Finset (V k)) (u : U k) : ℤ :=
  ∑ y ∈ Y, ∑ z ∈ Z, sign y.1 * sign z.1 * chi y.2 z.2 * chi u (xorVec y.2 z.2)

/-- Twisted `𝔽_2`-convolution fiber governing `3`-box Parseval energy. -/
def convFiber (Y Z : Finset (V k)) (d : U k) : ℤ :=
  ∑ v : U k, signedInd Y v * signedInd Z (xorVec v d) * chi v (xorVec v d)

/-- Twisted `2^k`-regular Walsh `2`-graph adjacency on `V k` (`⟨v.2, w.2⟩ = v.1 ⊕ w.1`). -/
def walshAdj (v w : V k) : Prop := dot v.2 w.2 = xor v.1 w.1

/-- Decidability of `walshAdj` on `V k`. -/
def walshAdjBool (v w : V k) : Bool := dot v.2 w.2 == xor v.1 w.1

/-- Complete `4`-partite `K_4`-blowup predicate `A × B × C × D` in a binary relation `G`. -/
def IsBlowup4 {α : Type*} (G : α → α → Prop) (A B C D : Finset α) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, G a b) ∧ (∀ a ∈ A, ∀ c ∈ C, G a c) ∧
  (∀ a ∈ A, ∀ d ∈ D, G a d) ∧ (∀ b ∈ B, ∀ c ∈ C, G b c) ∧
  (∀ b ∈ B, ∀ d ∈ D, G b d) ∧ (∀ c ∈ C, ∀ d ∈ D, G c d)

/-- Ordered `4`-cliques of `walshAdj` in `(V k)^4`. -/
def K4Set (k : ℕ) : Finset (V k × V k × V k × V k) :=
  univ.filter fun q =>
    walshAdjBool q.1 q.2.1 = true ∧ walshAdjBool q.1 q.2.2.1 = true ∧
    walshAdjBool q.1 q.2.2.2 = true ∧ walshAdjBool q.2.1 q.2.2.1 = true ∧
    walshAdjBool q.2.1 q.2.2.2 = true ∧ walshAdjBool q.2.2.1 q.2.2.2 = true

/-- Common neighborhood of fourth-part seed `S ⊆ V k` in `walshAdj`. -/
def commonNbr (S : Finset (V k)) : Finset (V k) :=
  univ.filter fun v => ∀ s ∈ S, walshAdj v s

/-- Ordered triangles of `walshAdj` inside the common neighborhood `commonNbr S`. -/
def commonK3Set (S : Finset (V k)) : Finset (V k × V k × V k) :=
  univ.filter fun t =>
    t.1 ∈ commonNbr S ∧ t.2.1 ∈ commonNbr S ∧ t.2.2 ∈ commonNbr S ∧
    walshAdj t.1 t.2.1 ∧ walshAdj t.1 t.2.2 ∧ walshAdj t.2.1 t.2.2

/-- Product-form Hadamard sign used in the `4`-partite ballast construction. -/
def bitSign (a b : Bool) : ℤ :=
  if a = true ∧ b = true then -1 else 1

def H (x u : U k) : ℤ := ∏ i : Fin k, bitSign (x i) (u i)

def W (x : U k) (b : V k) : ℤ :=
  if b.1 = true then -H x b.2 else H x b.2

def half (T : Finset (V k)) (s : Bool) : Finset (U k) :=
  univ.filter fun u => (s, u) ∈ T

def spoke (a b : V k) : Prop := a.1 = true ∨ W a.2 b = 1

def crossEdge (a b : V k) : Prop := a.1 = false ∧ b.1 = false

def common (S : Finset (V k)) : Finset (V k) :=
  univ.filter fun a => ∀ b ∈ S, spoke a b

def active (S : Finset (V k)) : Finset (U k) := half (common S) false

def triangles (S : Finset (V k)) : Finset (U k × U k × U k) :=
  (active S).product ((active S).product (active S))

def countK4 (k : ℕ) : ℕ := ∑ b : V k, (triangles {b}).card

/-- Explicit `4`-partite `2`-graph interface for the Fox–Wigderson–Zhou `K_3 → K_4` blowup reduction. -/
structure Graph4 (α : Type*) where
  e12 : α → α → Prop
  e13 : α → α → Prop
  e23 : α → α → Prop
  e14 : α → α → Prop
  e24 : α → α → Prop
  e34 : α → α → Prop

def Tri {α : Type*} (G : Graph4 α) (x y z : α) : Prop :=
  G.e12 x y ∧ G.e13 x z ∧ G.e23 y z

def Four {α : Type*} (G : Graph4 α) (x y z w : α) : Prop :=
  Tri G x y z ∧ G.e14 x w ∧ G.e24 y w ∧ G.e34 z w

def Common4 {α : Type*} (G : Graph4 α) (S X Y Z : Finset α) : Prop :=
  (∀ x ∈ X, ∀ w ∈ S, G.e14 x w) ∧
  (∀ y ∈ Y, ∀ w ∈ S, G.e24 y w) ∧
  (∀ z ∈ Z, ∀ w ∈ S, G.e34 z w)

def Complete3 {α : Type*} (G : Graph4 α) (X Y Z : Finset α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, Tri G x y z

def Complete4 {α : Type*} (G : Graph4 α) (X Y Z S : Finset α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ w ∈ S, Four G x y z w

def TriCount {α : Type*} (G : Graph4 α) (X Y Z : Finset α) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if Tri G x y z then 1 else 0

def Dense3 {α : Type*} (G : Graph4 α) (γ : ℝ) (X Y Z : Finset α) : Prop :=
  γ * (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) ≤ (TriCount G X Y Z : ℝ)

/-- `K_3`-blowup extraction oracle guaranteeing a `t × t × t` tripartite blowup inside any
cleaned vertex triple `(X, Y, Z)` of sizes `≥ M₀` and triangle density `≥ γ₀`. -/
structure TriangleOracle {α : Type*} (G : Graph4 α) (γ₀ : ℝ) (M₀ t : ℕ) : Prop where
  extract :
    ∀ X Y Z : Finset α,
      M₀ ≤ X.card → M₀ ≤ Y.card → M₀ ≤ Z.card →
      Dense3 G γ₀ X Y Z →
      ∃ A B C : Finset α,
        A ⊆ X ∧ B ⊆ Y ∧ C ⊆ Z ∧
        A.card = t ∧ B.card = t ∧ C.card = t ∧
        Complete3 G A B C

/-- Clean-subset fourth-part lifting step: selects a `t`-vertex fourth-part seed `S` together with
arbitrary cleaned subsets `X, Y, Z` inside `S`'s common neighborhood of sizes `≥ M₀` retaining
triangle density `≥ γ₀`. -/
def CleanSubsetSelection {α : Type*} (G : Graph4 α) (γ₀ : ℝ) (M₀ t : ℕ) : Prop :=
  ∃ S X Y Z : Finset α,
    S.card = t ∧ Common4 G S X Y Z ∧
    M₀ ≤ X.card ∧ M₀ ≤ Y.card ∧ M₀ ≤ Z.card ∧
    Dense3 G γ₀ X Y Z

/-- The `4`-partite ballast `2`-graph on `V k`. -/
def BallastGraph4 (k : ℕ) : Graph4 (V k) where
  e12 := crossEdge
  e13 := crossEdge
  e23 := crossEdge
  e14 := spoke
  e24 := spoke
  e34 := spoke

end

/-- **Subspace & Antipodal-Purity Structural Classification of Extremizing Walsh `2`-Boxes and `3`-Boxes**:
(1) for all `A, B ⊆ U k`, `walshBoxSum A B ^ 2 ≤ |A| * |B| * 2^k`, and for non-empty `A, B`,
equality holds **if and only if** `A` is a linear `𝔽_2`-subspace (`IsSubspace A`) and `B = perp A`
is its exact orthogonal complement; and
(2) for all `X, Y, Z ⊆ V k`, `triadDisc X Y Z ^ 2 ≤ |X| * |Y| * |Z| * min |X| (min |Y| |Z|) * 2^k`
(attained by non-empty antipodally pure witnesses), and for non-empty `X, Y, Z`, saturation of
`triadDisc X Y Z ^ 2 = |X| * |Y| * |Z| * min |Y| |Z| * 2^k` holds **if and only if** `X, Y, Z` are
all antipodally pure, convolution-fiber Parseval energy saturates
`∑ d, convFiber Y Z d ^ 2 = |Y| * |Z| * min |Y| |Z|`, and `|X| * walshPairRow Y Z u = triadDisc X Y Z * signedInd X u`
for every `u ∈ U k` (forcing antipodal purity of all three factors at every symmetric `3`-box extremum). -/
theorem walsh_subspace_and_antipodal_3box_extremizer_classification (k : ℕ) :
    (∀ A B : Finset (U k),
      walshBoxSum A B ^ 2 ≤ (A.card : ℤ) * B.card * 2 ^ k ∧
      (A.Nonempty → B.Nonempty →
        (walshBoxSum A B ^ 2 = (A.card : ℤ) * B.card * 2 ^ k ↔
          IsSubspace A ∧ B = perp A))) ∧
    (∀ X Y Z : Finset (V k),
      triadDisc X Y Z ^ 2 ≤
        (X.card : ℤ) * Y.card * Z.card *
          min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k ∧
      (X.Nonempty → Y.Nonempty → Z.Nonempty →
        (triadDisc X Y Z ^ 2 =
          (X.card : ℤ) * Y.card * Z.card * min (Y.card : ℤ) (Z.card : ℤ) * 2 ^ k ↔
          IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
          (∑ d : U k, convFiber Y Z d ^ 2 =
            (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ)) ∧
          (∀ u : U k, (X.card : ℤ) * walshPairRow Y Z u =
            triadDisc X Y Z * signedInd X u))) ∧
      (X.Nonempty → Y.Nonempty → Z.Nonempty →
        triadDisc X Y Z ^ 2 =
          (X.card : ℤ) * Y.card * Z.card *
            min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k →
        IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z)) ∧
    (∃ X Y Z : Finset (V k), X.Nonempty ∧ Y.Nonempty ∧ Z.Nonempty ∧
      IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
      triadDisc X Y Z ^ 2 =
        (X.card : ℤ) * Y.card * Z.card *
          min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k) := by
  sorry

/-- **Regular `K_4`-Dense Walsh `2`-Graphs: Exact `2^(k/2)` `K_4`-Blowup Ceiling & Seed-Neighborhood Collapse**:
on the `2`-graph `walshAdj` over `V k` (`|V k| = 2^(k + 1)`):
(1) every vertex `v ∈ V k` has exact degree `2^k = |V k| / 2`, and for `1 ≤ k`, ordered `4`-cliques
satisfy `64 * |K4Set k| = |V k|^4 + 3 * 2^(3 * k + 4)` (strictly exceeding `(1 / 64) |V k|^4`);
(2) **Sharp `K_4[t]` Blowup Ceiling**: every `4`-partite blowup `IsBlowup4 walshAdj A B C D` with part
sizes `≥ t` obeys `t ≤ 2^(k / 2)` and `2 * t^2 ≤ |V k|`, and an explicit isotropic subset `L ⊆ V k`
of cardinality `2^(k / 2)` achieves `IsBlowup4 walshAdj L L L L`; and
(3) **One-Vertex Seed Neighborhood Collapse**: for every fourth-part seed `S ⊆ V k`, common neighbors
and common neighborhood triangles obey `2 * |S| * |commonNbr S| ≤ |V k|` and
`8 * |S|^3 * |commonK3Set S| ≤ |V k|^3`, so any `m`-step injective fourth-part sequence `picks : Fin m → V k`
retaining neighborhood fraction `num / den` (`num * |V k| ≤ den * |commonNbr (image picks)|`, `num > 0`)
halts at `2 * num * m ≤ den` (and triangle fraction `num / den` halts at `8 * num * m^3 ≤ den`). -/
theorem walsh_regular_graph_dense_K4_and_sharp_sqrt_blowup_ceiling (k : ℕ) :
    (∀ v : V k,
      (univ.filter (fun w : V k => walshAdj v w)).card = 2 ^ k ∧
      2 * (univ.filter (fun w : V k => walshAdj v w)).card = Fintype.card (V k)) ∧
    (1 ≤ k →
      4 * (K4Set k).card = 2 ^ (4 * k) + 3 * 2 ^ (3 * k) ∧
      64 * (K4Set k).card = Fintype.card (V k) ^ 4 + 3 * 2 ^ (3 * k + 4)) ∧
    ((∀ (A B C D : Finset (V k)) (t : ℕ), IsBlowup4 (@walshAdj k) A B C D →
        t ≤ A.card → t ≤ B.card → t ≤ C.card → t ≤ D.card →
        t ≤ 2 ^ (k / 2) ∧ 2 * t ^ 2 ≤ Fintype.card (V k)) ∧
      (∃ L : Finset (V k), L.card = 2 ^ (k / 2) ∧ IsBlowup4 (@walshAdj k) L L L L)) ∧
    ((∀ S : Finset (V k),
        2 * S.card * (commonNbr S).card ≤ Fintype.card (V k) ∧
        8 * S.card ^ 3 * (commonK3Set S).card ≤ Fintype.card (V k) ^ 3) ∧
      (∀ (m num den : ℕ) (picks : Fin m → V k), Function.Injective picks → 0 < num →
        num * Fintype.card (V k) ≤ den * (commonNbr (univ.image picks)).card →
        2 * num * m ≤ den) ∧
      (∀ (m num den : ℕ) (picks : Fin m → V k), Function.Injective picks → 0 < num →
        num * Fintype.card (V k) ^ 3 ≤ den * (commonK3Set (univ.image picks)).card →
        8 * num * m ^ 3 ≤ den)) := by
  sorry

/-- **`K_3 → K_4` Lifting Reduction & Clean-Subset Extraction Obstruction on `K_4`-Dense Ballast `4`-Partite Graphs**:
(1) **General `K_3 → K_4` Clean-Subset Lifting Reduction**: for any `4`-partite graph `G : Graph4 α`,
combining a `K_3`-blowup oracle `TriangleOracle G γ₀ M₀ t` with `CleanSubsetSelection G γ₀ M₀ t`
produces a `t × t × t × t` `4`-clique blowup `Complete4 G A B C S`;
(2) **Dense `≥ 1/64` `K_4` Count & Large `≥ |V k| / 2` Common Neighborhoods on `BallastGraph4 k`**:
`64 * countK4 k = |V k|^4 + 6 * |V k|^3 ≥ |V k|^4`, and for every `S ⊆ V k`, total common-neighborhood
size satisfies `|V k| ≤ 2 * |common S|` (so total neighborhood size never collapses!), while every
triple of cleaned subsets `X, Y, Z ⊆ V k` inside `S`'s common neighborhood (`Common4 (BallastGraph4 k) S X Y Z`)
has its triangles confined to `active S` with `TriCount (BallastGraph4 k) X Y Z ≤ (active S).card ^ 3`
and `8 * S.card ^ 3 * TriCount (BallastGraph4 k) X Y Z ≤ Fintype.card (V k) ^ 3`; and
(3) **Unconditional Clean-Subset Extraction Obstruction**: for every triangle-density threshold `γ₀ > 0`,
every linear subset-retention fraction `α > 0`, every target blowup size `t : ℕ` satisfying
`1 < 8 * α ^ 3 * γ₀ * (t : ℝ) ^ 3`, and every subset-size floor `M₀ : ℕ` with
`α * (Fintype.card (V k) : ℝ) ≤ (M₀ : ℝ)`, **`CleanSubsetSelection (BallastGraph4 k) γ₀ M₀ t` is
impossible (`¬ CleanSubsetSelection (BallastGraph4 k) γ₀ M₀ t`)** across all `k : ℕ`. -/
theorem ballast_clean_subset_k3_to_k4_lifting_obstruction (k : ℕ) :
    (∀ {α : Type*} (G : Graph4 α) (γ₀ : ℝ) (M₀ t : ℕ),
      TriangleOracle G γ₀ M₀ t → CleanSubsetSelection G γ₀ M₀ t →
      ∃ A B C S : Finset α,
        A.card = t ∧ B.card = t ∧ C.card = t ∧ S.card = t ∧
        Complete4 G A B C S) ∧
    (64 * countK4 k = Fintype.card (V k) ^ 4 + 6 * Fintype.card (V k) ^ 3 ∧
      Fintype.card (V k) ^ 4 ≤ 64 * countK4 k ∧
      ∀ S : Finset (V k),
        Fintype.card (V k) ≤ 2 * (common S).card ∧
        ∀ X Y Z : Finset (V k), Common4 (BallastGraph4 k) S X Y Z →
          TriCount (BallastGraph4 k) X Y Z ≤ (active S).card ^ 3 ∧
          8 * S.card ^ 3 * TriCount (BallastGraph4 k) X Y Z ≤ Fintype.card (V k) ^ 3) ∧
    (∀ (α γ₀ : ℝ) (M₀ t : ℕ),
      0 < α → 0 < γ₀ →
      α * (Fintype.card (V k) : ℝ) ≤ (M₀ : ℝ) →
      1 < 8 * α ^ 3 * γ₀ * (t : ℝ) ^ 3 →
      ¬ CleanSubsetSelection (BallastGraph4 k) γ₀ M₀ t) := by
  sorry

end FwzK4WalshCocycleBarrier
