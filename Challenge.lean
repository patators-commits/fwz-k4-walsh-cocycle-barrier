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
# Walsh Signed-Support Cosets and `K_3 → K_4` Extraction Barriers
Write `D = triadDisc X Y Z` and `N = |V k| = 2^(k+1)`.
1. Walsh 2-box discrepancy has the exact nonempty subspace/orthogonal-complement equality case.
   The symmetric 3-box bound is `D² ≤ |X||Y||Z| min(|X|,|Y|,|Z|) 2^k`.
   For nonempty factors with `|Y| ≤ |Z|`, equality `D² = |X||Y|²|Z|2^k` is classified by
   antipodal purity, even subspaces, quadratic cocycles, coset supports, and exact signed Walsh
   proportionality with `M > 0`, `M ∣ 2^k`, and `|X|M² = |Z|2^k`.
   Equal-size equality is classified by cosets of even `H` with `H^⊥ ⊆ H` and compatible cocycles.
   Its positive size spectrum is: `2 ∣ k`, `s = 2^d`, `k/2 ≤ d ≤ k`, and `k = 0 ∨ d < k`.
   Monochromatic `walshTri` boxes satisfy `t ≤ 2^(k/2)` and `t² ≤ 2^k`; for equal sizes with
   `t² = 2^k`, an exact Lagrangian coset classification specifies the linear sign laws.
2. `walshAdj` has `2^k` neighbors per vertex; for `k ≥ 1`,
   `64 |K4Set k| = N^4 + 3·2^(3k+4)`. Every `IsBlowup4` with sizes at least `t` satisfies
   `t ≤ 2^(k/2)` and `2t² ≤ N`, with attainment by `L × L × L × L`, `|L| = 2^(k/2)`.
   Seeds satisfy `2|S||commonNbr S| ≤ N` and `8|S|³|commonK3Set S| ≤ N³`.
3. `TriangleOracle` and `CleanSubsetSelection` imply a `Complete4` blowup with part sizes `t`.
   Ballast graphs satisfy `64 countK4 k = N^4 + 6N³` and `N ≤ 2|common S|`.
   Every cleaned triple satisfies `8|S|³ TriCount ≤ N³`; selection is impossible when
   `α, γ₀ > 0`, `M₀ ≥ αN`, and `8α³γ₀t³ > 1`.
Here `k/2` denotes natural-number division. Graph counts use ordered coordinates;
coordinate distinctness and disjointness between parts are not required. `N` is one part's size.
Original statements motivated by Fox–Wigderson–Zhou, arXiv:2605.23301; implementations target `Solution`.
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


/-- Projection of `X ⊆ V k` onto `U k = 𝔽_2^k`. -/
def proj {k : ℕ} (X : Finset (V k)) : Finset (U k) := X.image Prod.snd

/-- Affine coset `a ⊕ H` in `U k`. -/
def coset {k : ℕ} (a : U k) (H : Finset (U k)) : Finset (U k) := H.image (xorVec a)

/-- Even-weight linear `𝔽_2`-subspace (`H ⊆ 1^⊥`, where `⟨·,·⟩` is alternating). -/
def IsEvenSubspace {k : ℕ} (H : Finset (U k)) : Prop :=
  IsSubspace H ∧ ∀ t ∈ H, dot t t = false

/-- `H`-invariance: `S ⊆ U k` is a disjoint union of affine cosets of `H`. -/
def IsCosetUnion {k : ℕ} (H S : Finset (U k)) : Prop :=
  ∀ x ∈ S, ∀ t ∈ H, xorVec x t ∈ S

/-- Quadratic refinement `ψ(s ⊕ t) = ψ(s) ψ(t) χ(s, t)` of the Walsh bilinear form on `H`. -/
def IsQuadraticCocycle {k : ℕ} (H : Finset (U k)) (ψ : U k → ℤ) : Prop :=
  (∀ t ∈ H, ψ t = 1 ∨ ψ t = -1) ∧
  ∀ s ∈ H, ∀ t ∈ H, ψ (xorVec s t) = ψ s * ψ t * chi s t

/-- Walsh–Hadamard transform of the signed antipodal indicator `signedInd Z`. -/
def signedWalsh {k : ℕ} (Z : Finset (V k)) (w : U k) : ℤ :=
  ∑ u : U k, signedInd Z u * chi w u

/-- Monochromatic `+1` `3`-uniform Walsh cocycle hypergraph on `V k`. -/
def walshTri {k : ℕ} (x y z : V k) : Prop :=
  sign x.1 * sign y.1 * sign z.1 * chi x.2 y.2 * chi y.2 z.2 * chi z.2 x.2 = 1
end

/-- Complete structural classification of 2-box and 3-box Walsh cocycle extremizers:
1. Classical 2-box Walsh discrepancy bound and exact subspace classification;
2. Universal 3-box Walsh cocycle upper bound;
3. Complete explicit `↔` structural classification of general ordered 3-box extremizers
   (`|Y| ≤ |Z|`) in terms of an even-weight subspace `H ⊆ 1^⊥`, a quadratic refinement `ψ` of `χ`
   on `H`, affine coset containment `proj Y ⊆ b₀ ⊕ H`, `H`-coset-union invariance of `proj X` and
   `proj Z`, quadratic-cocycle sign laws, and exact Walsh–Hadamard proportionality with dyadic
   amplitude `M ∣ 2^k`;
4. Exact symmetric equal-cardinality (`|X| = |Y| = |Z|`) classification via co-isotropic even
   subspaces (`H^⊥ ⊆ H`) and quadratic cocycles matching `χ(a₀ ⊕ b₀ ⊕ c₀, ·)` on `H^⊥`;
5. Exact realizable cardinality spectrum for equal-cardinality 3-box extremizers
   (`2 ∣ k` and `s = 2^d` with `k / 2 ≤ d ≤ k`, and `d < k` when `k ≠ 0`);
6. Sharp `2^(k/2)` ceiling and exact Lagrangian (`H^⊥ = H`) linear-character classification of
   maximal monochromatic `walshTri` blowups. -/
theorem walsh_subspace_and_3box_signed_support_coset_classification (k : ℕ) :
    -- (1) Classical 2-box Walsh subspace classification
    (∀ A B : Finset (U k),
      walshBoxSum A B ^ 2 ≤ (A.card : ℤ) * B.card * 2 ^ k ∧
      (A.Nonempty → B.Nonempty →
        (walshBoxSum A B ^ 2 = (A.card : ℤ) * B.card * 2 ^ k ↔
          IsSubspace A ∧ B = perp A))) ∧
    -- (2) Universal 3-box upper bound
    (∀ X Y Z : Finset (V k),
      triadDisc X Y Z ^ 2 ≤
        (X.card : ℤ) * Y.card * Z.card *
          min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k) ∧
    -- (3) Complete explicit `↔` structural classification of general ordered 3-box extremizers
    (∀ X Y Z : Finset (V k),
      X.Nonempty → Y.Nonempty → Z.Nonempty → Y.card ≤ Z.card →
      (triadDisc X Y Z ^ 2 =
        (X.card : ℤ) * Y.card * Z.card * Y.card * 2 ^ k ↔
        IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
        ∃ (H : Finset (U k)) (b₀ : U k) (ψ : U k → ℤ) (σ : ℤ) (M : ℕ),
          IsEvenSubspace H ∧ IsQuadraticCocycle H ψ ∧
          b₀ ∈ proj Y ∧ proj Y ⊆ coset b₀ H ∧
          IsCosetUnion H (proj Z) ∧ IsCosetUnion H (proj X) ∧
          H.card ∣ X.card ∧ H.card ∣ Z.card ∧
          (∀ b ∈ proj Y,
            signedInd Y b = signedInd Y b₀ * ψ (xorVec b b₀) * chi b₀ (xorVec b b₀)) ∧
          (∀ c ∈ proj Z, ∀ t ∈ H,
            signedInd Z (xorVec c t) = signedInd Z c * ψ t * chi c t) ∧
          (∀ a ∈ proj X, ∀ t ∈ H,
            signedInd X (xorVec a t) = signedInd X a * ψ t * chi a t) ∧
          (σ = 1 ∨ σ = -1) ∧ 0 < M ∧ M ∣ 2 ^ k ∧
          X.card * M ^ 2 = Z.card * 2 ^ k ∧
          (∀ u : U k, signedWalsh Z (xorVec u b₀) = σ * (M : ℤ) * chi u b₀ * signedInd X u))) ∧
    -- (4) Exact symmetric equal-cardinality (`|X| = |Y| = |Z|`) co-isotropic coset & quadratic-cocycle classification
    (∀ X Y Z : Finset (V k),
      X.Nonempty → Y.Nonempty → Z.Nonempty → X.card = Y.card → Y.card = Z.card →
      (triadDisc X Y Z ^ 2 =
        (X.card : ℤ) * Y.card * Z.card *
          min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k ↔
        IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
        ∃ (H : Finset (U k)) (a₀ b₀ c₀ : U k) (ψ : U k → ℤ),
          IsEvenSubspace H ∧ perp H ⊆ H ∧ IsQuadraticCocycle H ψ ∧
          (∀ s ∈ perp H, ψ s = chi (xorVec a₀ (xorVec b₀ c₀)) s) ∧
          proj X = coset a₀ H ∧ proj Y = coset b₀ H ∧ proj Z = coset c₀ H ∧
          (∀ t ∈ H, signedInd X (xorVec a₀ t) = signedInd X a₀ * ψ t * chi a₀ t) ∧
          (∀ t ∈ H, signedInd Y (xorVec b₀ t) = signedInd Y b₀ * ψ t * chi b₀ t) ∧
          (∀ t ∈ H, signedInd Z (xorVec c₀ t) = signedInd Z c₀ * ψ t * chi c₀ t))) ∧
    -- (5) Exact realizable size spectrum for equal-cardinality 3-box extremizers (parity + dyadic range)
    (∀ s : ℕ, 0 < s →
      ((∃ X Y Z : Finset (V k),
          X.card = s ∧ Y.card = s ∧ Z.card = s ∧
          triadDisc X Y Z ^ 2 = (s : ℤ) ^ 4 * 2 ^ k) ↔
        2 ∣ k ∧ ∃ d : ℕ, s = 2 ^ d ∧ k / 2 ≤ d ∧ d ≤ k ∧ (k = 0 ∨ d < k))) ∧
    -- (6) Application: sharp `2^(k/2)` ceiling & Lagrangian classification of maximal `walshTri` blowups
    ((∀ (X Y Z : Finset (V k)) (t : ℕ),
        (∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, walshTri x y z) →
        t ≤ X.card → t ≤ Y.card → t ≤ Z.card →
        t ^ 2 ≤ 2 ^ k ∧ t ≤ 2 ^ (k / 2)) ∧
      (∀ (X Y Z : Finset (V k)) (t : ℕ),
        X.card = t → Y.card = t → Z.card = t → t ^ 2 = 2 ^ k →
        ((∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, walshTri x y z) ↔
          IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
          ∃ (H : Finset (U k)) (a₀ b₀ c₀ : U k),
            IsSubspace H ∧ perp H = H ∧
            proj X = coset a₀ H ∧ proj Y = coset b₀ H ∧ proj Z = coset c₀ H ∧
            signedInd X a₀ * signedInd Y b₀ * signedInd Z c₀ *
              chi a₀ b₀ * chi b₀ c₀ * chi c₀ a₀ = 1 ∧
            (∀ u ∈ H, signedInd X (xorVec a₀ u) = signedInd X a₀ * chi (xorVec b₀ c₀) u) ∧
            (∀ u ∈ H, signedInd Y (xorVec b₀ u) = signedInd Y b₀ * chi (xorVec a₀ c₀) u) ∧
            (∀ u ∈ H, signedInd Z (xorVec c₀ u) = signedInd Z c₀ * chi (xorVec a₀ b₀) u)))) := by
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
