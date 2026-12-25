module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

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

end

end FwzK4WalshCocycleBarrier
