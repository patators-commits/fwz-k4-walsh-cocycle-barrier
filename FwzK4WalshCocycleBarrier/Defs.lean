module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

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

end FwzK4WalshCocycleBarrier
