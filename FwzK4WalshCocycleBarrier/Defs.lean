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

end FwzK4WalshCocycleBarrier
