module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators Classical

noncomputable section

namespace FwzK4WalshCocycleBarrier.Core
/- ================================================================
   A1. Finite palette, exact partition, pigeonhole and lift
   ================================================================ -/

namespace A1

abbrev Pattern (K : ℕ) :=
  Fin K × Fin K × Fin K × Fin K × Fin K × Fin K

abbrev Quad (V : Type*) := V × V × V × V

structure Colours (V : Type*) (K : ℕ) where
  c12 : V → V → Fin K
  c13 : V → V → Fin K
  c14 : V → V → Fin K
  c23 : V → V → Fin K
  c24 : V → V → Fin K
  c34 : V → V → Fin K

structure Accept (K : ℕ) where
  a123 : Fin K → Fin K → Fin K → Prop
  a124 : Fin K → Fin K → Fin K → Prop
  a134 : Fin K → Fin K → Fin K → Prop
  a234 : Fin K → Fin K → Fin K → Prop

variable {V : Type*} {K : ℕ}

def pattern (c : Colours V K) (x : Quad V) : Pattern K :=
  (c.c12 x.1 x.2.1,
   c.c13 x.1 x.2.2.1,
   c.c14 x.1 x.2.2.2,
   c.c23 x.2.1 x.2.2.1,
   c.c24 x.2.1 x.2.2.2,
   c.c34 x.2.2.1 x.2.2.2)

def Good (A : Accept K) (p : Pattern K) : Prop :=
  A.a123 p.1 p.2.1 p.2.2.2.1 ∧
  A.a124 p.1 p.2.2.1 p.2.2.2.2.1 ∧
  A.a134 p.2.1 p.2.2.1 p.2.2.2.2.2 ∧
  A.a234 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

def Tet (c : Colours V K) (A : Accept K) (x : Quad V) : Prop :=
  Good A (pattern c x)

def Clique (c : Colours V K) (p : Pattern K) (x : Quad V) : Prop :=
  pattern c x = p

theorem card_pattern (K : ℕ) :
    Fintype.card (Pattern K) = K ^ 6 := by
  simp only [Pattern, Fintype.card_prod, Fintype.card_fin]
  ring

section Counting

variable [Fintype V]

def accepted (c : Colours V K) (A : Accept K) : Finset (Quad V) :=
  univ.filter (Tet c A)

def used (c : Colours V K) (A : Accept K) : Finset (Pattern K) :=
  (accepted c A).image (pattern c)

def countH (c : Colours V K) (A : Accept K) : ℕ :=
  (accepted c A).card

def countG (c : Colours V K) (p : Pattern K) : ℕ :=
  ∑ x : Quad V, if pattern c x = p then 1 else 0

theorem used_good (c : Colours V K) (A : Accept K)
    {p : Pattern K} (hp : p ∈ used c A) :
    Good A p := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  exact (Finset.mem_filter.mp hx).2

theorem used_iff (c : Colours V K) (A : Accept K)
    (x : Quad V) :
    pattern c x ∈ used c A ↔ Tet c A x := by
  constructor
  · intro h
    exact used_good c A h
  · intro h
    exact Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem partition (c : Colours V K) (A : Accept K) :
    (∑ p ∈ used c A, countG c p) = countH c A := by
  classical
  unfold countG countH accepted
  rw [Finset.sum_comm]
  have h :
      (∑ x : Quad V, if Tet c A x then (1 : ℕ) else 0) =
        (univ.filter (Tet c A)).card := by
    rw [← Finset.sum_filter]
    simp
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  simp only [used_iff]

theorem pigeonhole (c : Colours V K) (A : Accept K)
    (hpos : 0 < countH c A) :
    ∃ p ∈ used c A,
      Good A p ∧
      countH c A ≤ (used c A).card * countG c p ∧
      (used c A).card * countG c p ≤ K ^ 6 * countG c p := by
  classical
  have hn : (used c A).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨pattern c x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨p, hp, hmax⟩ :=
    Finset.exists_max_image (used c A) (countG c) hn
  refine ⟨p, hp, used_good c A hp, ?_, ?_⟩
  · calc
      countH c A = ∑ q ∈ used c A, countG c q :=
        (partition c A).symm
      _ ≤ ∑ _q ∈ used c A, countG c p :=
        Finset.sum_le_sum (fun q hq => hmax q hq)
      _ = (used c A).card * countG c p := by simp
  · apply Nat.mul_le_mul_right
    rw [← card_pattern K]
    exact Finset.card_le_univ _

theorem reduction (c : Colours V K) (A : Accept K)
    (hpos : 0 < countH c A) :
    ∃ p : Pattern K, Good A p ∧
      countH c A ≤ K ^ 6 * countG c p := by
  obtain ⟨p, _, hg, h₁, h₂⟩ := pigeonhole c A hpos
  exact ⟨p, hg, h₁.trans h₂⟩

end Counting

structure Block (V : Type*) (t : ℕ) where
  X : Finset V
  Y : Finset V
  Z : Finset V
  W : Finset V
  sizeX : X.card = t
  sizeY : Y.card = t
  sizeZ : Z.card = t
  sizeW : W.card = t

def Complete {t : ℕ} (B : Block V t) (R : Quad V → Prop) : Prop :=
  ∀ x ∈ B.X, ∀ y ∈ B.Y, ∀ z ∈ B.Z, ∀ w ∈ B.W,
    R (x, y, z, w)

theorem lift {t : ℕ} (c : Colours V K) (A : Accept K)
    (p : Pattern K) (hp : Good A p) (B : Block V t)
    (h : Complete B (Clique c p)) :
    Complete B (Tet c A) := by
  intro x hx y hy z hz w hw
  have he := h x hx y hy z hz w hw
  unfold Clique at he
  unfold Tet
  rw [he]
  exact hp

theorem lift_injective {t : ℕ} (c : Colours V K) (A : Accept K)
    (p : Pattern K) (hp : Good A p) :
    Function.Injective
      (fun B : {B : Block V t // Complete B (Clique c p)} =>
        (⟨B.val, lift c A p hp B.val B.property⟩ :
          {B : Block V t // Complete B (Tet c A)})) := by
  rintro ⟨B, hB⟩ ⟨B', hB'⟩ h
  injection h with hval
  subst hval
  rfl

theorem no_single_colour :
    ∃ p : Pattern 2,
      ¬ ∃ z : Fin 2, p = (z, z, z, z, z, z) := by
  refine ⟨(0, 0, 0, 0, 0, 1), ?_⟩
  rintro ⟨z, h⟩
  simp only [Prod.mk.injEq] at h
  omega

theorem graph_transfer [Fintype V]
    (c : Colours V K) (A : Accept K)
    (t L : ℕ)
    (hpos : 0 < countH c A)
    (hdense : L ≤ countH c A)
    (hK4 : ∀ p : Pattern K,
      L ≤ K ^ 6 * countG c p →
      ∃ B : Block V t, Complete B (Clique c p)) :
    ∃ B : Block V t, Complete B (Tet c A) := by
  obtain ⟨p, hp, hc⟩ := reduction c A hpos
  obtain ⟨B, hB⟩ := hK4 p (hdense.trans hc)
  exact ⟨B, lift c A p hp B hB⟩

end A1

/- ================================================================
   A2. Explicit trivialisation of a 2-cocycle
   ================================================================ -/

namespace A2

variable {A B C D G : Type*} [AddCommGroup G]

def IsCocycle
    (f : A → B → C → G)
    (g : A → B → D → G)
    (h : A → C → D → G)
    (i : B → C → D → G) : Prop :=
  ∀ a b c d, i b c d - h a c d + g a b d - f a b c = 0

theorem coboundary
    (a₀ : A) (b₀ : B) (c₀ : C) (d₀ : D)
    (f : A → B → C → G)
    (g : A → B → D → G)
    (h : A → C → D → G)
    (i : B → C → D → G)
    (hc : IsCocycle f g h i) :
    ∃ (p : A → B → G) (q : A → C → G) (r : B → C → G)
      (u : A → D → G) (v : B → D → G) (w : C → D → G),
      (∀ a b c, f a b c = r b c - q a c + p a b) ∧
      (∀ a b d, g a b d = v b d - u a d + p a b) ∧
      (∀ a c d, h a c d = w c d - u a d + q a c) ∧
      (∀ b c d, i b c d = w c d - v b d + r b c) := by
  let G₁ := fun a b d => g a b d - g a b d₀
  let H₁ := fun a c d => h a c d - h a c d₀
  let I₁ := fun b c d => i b c d - i b c d₀

  have rel (a : A) (b : B) (c : C) (d : D) :
      I₁ b c d - H₁ a c d + G₁ a b d = 0 := by
    calc
      _ = (i b c d - h a c d + g a b d - f a b c) -
          (i b c d₀ - h a c d₀ + g a b d₀ - f a b c) := by
            dsimp [I₁, H₁, G₁]
            abel
      _ = 0 := by
        rw [hc a b c d, hc a b c d₀, sub_zero]

  have diff (a : A) (b : B) (c : C) (d : D) :
      H₁ a c d - H₁ a₀ c d =
        G₁ a b d - G₁ a₀ b d := by
    calc
      _ = H₁ a c d - H₁ a₀ c d +
          (I₁ b c d - H₁ a c d + G₁ a b d) -
          (I₁ b c d - H₁ a₀ c d + G₁ a₀ b d) := by
            rw [rel a b c d, rel a₀ b c d]
            abel
      _ = _ := by abel

  refine ⟨
    (fun a b => g a b d₀),
    (fun a c => h a c d₀),
    (fun b c => i b c d₀),
    (fun a d => H₁ a₀ c₀ d - H₁ a c₀ d),
    (fun b d => G₁ a₀ b d),
    (fun c d => H₁ a₀ c d),
    ?_, ?_, ?_, ?_⟩
  · intro a b c
    exact (sub_eq_zero.mp (hc a b c d₀)).symm
  · intro a b d
    calc
      g a b d = G₁ a b d + g a b d₀ := by
        dsimp [G₁]
        abel
      _ = G₁ a₀ b d + (G₁ a b d - G₁ a₀ b d) +
          g a b d₀ := by abel
      _ = _ := by
        rw [← diff a b c₀ d]
        dsimp only
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_left_comm, add_comm, add_assoc]
  · intro a c d
    have he :
        H₁ a c d - H₁ a₀ c d =
        H₁ a c₀ d - H₁ a₀ c₀ d :=
      (diff a b₀ c d).trans (diff a b₀ c₀ d).symm
    calc
      h a c d = H₁ a₀ c d +
          (H₁ a c d - H₁ a₀ c d) + h a c d₀ := by
            dsimp [H₁]
            abel
      _ = _ := by
        rw [he]
        dsimp only
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_left_comm, add_comm, add_assoc]
  · intro b c d
    have he : I₁ b c d = H₁ a₀ c d - G₁ a₀ b d := by
      calc
        _ = I₁ b c d -
            (I₁ b c d - H₁ a₀ c d + G₁ a₀ b d) := by
              rw [rel a₀ b c d, sub_zero]
        _ = _ := by abel
    calc
      i b c d = I₁ b c d + i b c d₀ := by
        dsimp [I₁]
        abel
      _ = _ := by rw [he]

theorem boundary_is_cocycle
    (p : A → B → G) (q : A → C → G) (r : B → C → G)
    (u : A → D → G) (v : B → D → G) (w : C → D → G) :
    IsCocycle
      (fun a b c => r b c - q a c + p a b)
      (fun a b d => v b d - u a d + p a b)
      (fun a c d => w c d - u a d + q a c)
      (fun b c d => w c d - v b d + r b c) := by
  intro a b c d
  dsimp only [IsCocycle]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

/- The six pair projections of the specified array. -/

def Sep {R : Type*} (f g : R → R → R) : Prop :=
  ∀ i j u v, f i j = f u v → g i j = g u v → i = u ∧ j = v

def OA (t : ℕ) : Prop :=
  let x : ZMod t → ZMod t → ZMod t := fun i _ => i
  let y : ZMod t → ZMod t → ZMod t := fun _ j => j
  let z : ZMod t → ZMod t → ZMod t := fun i j => i + j
  let w : ZMod t → ZMod t → ZMod t := fun i j => i + 2 * j
  Sep x y ∧ Sep x z ∧ Sep x w ∧ Sep y z ∧ Sep y w ∧ Sep z w

theorem sep_bijective {R : Type*} [Finite R]
    (f g : R → R → R) (h : Sep f g) :
    Function.Bijective
      (fun p : R × R => (f p.1 p.2, g p.1 p.2)) := by
  have hi : Function.Injective
      (fun p : R × R => (f p.1 p.2, g p.1 p.2)) := by
    rintro ⟨i, j⟩ ⟨u, v⟩ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := h i j u v h₁ h₂
    rfl
  exact ⟨hi, Finite.surjective_of_injective hi⟩

theorem double_injective_of_odd {t : ℕ} (ht : Odd t) :
    Function.Injective (fun x : ZMod t => 2 * x) := by
  obtain ⟨k, hk⟩ := ht
  have hz : ((2 * k + 1 : ℕ) : ZMod t) = 0 := by
    rw [show 2 * k + 1 = t from hk.symm]
    exact ZMod.natCast_self t
  push_cast at hz
  intro x y hxy
  change 2 * x = 2 * y at hxy
  linear_combination (x - y) * hz - (k : ZMod t) * hxy

theorem oa_of_odd {t : ℕ} (ht : Odd t) : OA t := by
  have hi := double_injective_of_odd ht
  dsimp only [OA, Sep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j u v h₁ h₂
    exact ⟨h₁, h₂⟩
  · intro i j u v h₁ h₂
    exact ⟨h₁, by linear_combination h₂ - h₁⟩
  · intro i j u v h₁ h₂
    refine ⟨h₁, hi ?_⟩
    change 2 * j = 2 * v
    linear_combination h₂ - h₁
  · intro i j u v h₁ h₂
    exact ⟨by linear_combination h₂ - h₁, h₁⟩
  · intro i j u v h₁ h₂
    exact ⟨by linear_combination h₂ - 2 * h₁, h₁⟩
  · intro i j u v h₁ h₂
    constructor
    · linear_combination 2 * h₁ - h₂
    · linear_combination h₂ - h₁

theorem odd_of_oa {t : ℕ} (ht : 0 < t) (h : OA t) : Odd t := by
  by_cases hodd : t % 2 = 1
  · exact ⟨t / 2, by omega⟩
  · let k := t / 2
    have he : 2 * k = t := by
      dsimp [k]
      omega
    have hk : 0 < k := by omega
    have hkt : k < t := by omega
    have hz : 2 * (k : ZMod t) = 0 := by
      have hh : ((2 * k : ℕ) : ZMod t) = 0 := by
        rw [he]
        exact ZMod.natCast_self t
      push_cast at hh
      exact hh
    have h14 := h.2.2.1
    have hzero : (k : ZMod t) = 0 :=
      (h14 0 (k : ZMod t) 0 0 rfl (by simp [hz])).2
    have hdvd : t ∣ k :=
      (ZMod.natCast_eq_zero_iff k t).mp hzero
    exact False.elim ((not_le.mpr hkt) (Nat.le_of_dvd hk hdvd))

theorem oa_iff_odd {t : ℕ} (ht : 0 < t) : OA t ↔ Odd t :=
  ⟨odd_of_oa ht, oa_of_odd⟩

theorem oa_three : OA 3 :=
  oa_of_odd ⟨1, by norm_num⟩

theorem not_oa_four : ¬ OA 4 := by
  intro h
  obtain ⟨k, hk⟩ := odd_of_oa (t := 4) (by norm_num) h
  omega

/- Exact first-moment algebra. -/

theorem moment_factor (N a : ℝ) (t : ℕ) :
    N ^ (4 * t) * a ^ (t ^ 2) = (N ^ 4 * a ^ t) ^ t := by
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_two t]

theorem positive_power_lt_one_iff
    {x : ℝ} (hx : 0 ≤ x) {t : ℕ} (ht : 0 < t) :
    x ^ t < 1 ↔ x < 1 := by
  constructor
  · intro h
    by_contra hn
    exact (not_le.mpr h) (one_le_pow₀ (le_of_not_gt hn))
  · intro h
    exact pow_lt_one₀ hx h (Nat.ne_of_gt ht)

theorem moment_iff {N a : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a)
    {t : ℕ} (ht : 0 < t) :
    N ^ (4 * t) * a ^ (t ^ 2) < 1 ↔ N ^ 4 * a ^ t < 1 := by
  rw [moment_factor]
  exact positive_power_lt_one_iff (by positivity) ht

theorem moment_log_iff {N a : ℝ}
    (hN : 0 < N) (ha : 0 < a) (ha1 : a < 1)
    {t : ℕ} (ht : 0 < t) :
    N ^ (4 * t) * a ^ (t ^ 2) < 1 ↔
      4 * Real.log N / Real.log (1 / a) < (t : ℝ) := by
  rw [moment_iff hN.le ha.le ht]
  have hlog : 0 < Real.log (1 / a) :=
    Real.log_pos (by
      rw [lt_div_iff₀ ha]
      simpa using ha1)
  rw [div_lt_iff₀ hlog]
  rw [← Real.log_lt_log_iff
    (show 0 < N ^ 4 * a ^ t by positivity)
    (show (0 : ℝ) < 1 by norm_num)]
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_one,
      Real.log_div one_ne_zero ha.ne', Real.log_one]
  norm_num <;> constructor <;> intro h <;> nlinarith

theorem moment_counterexample_exponent :
    4 * 4096 * 32 - 4 * 32 ^ 2 = (520192 : ℕ) := by
  norm_num

theorem moment_counterexample_threshold :
    (∀ t : ℕ, 0 < t →
      (4 * 4096 * t < 4 * t ^ 2 ↔ 4096 < t)) := by
  intro t ht
  have h : 0 < 4 * t := by positivity
  calc
    4 * 4096 * t < 4 * t ^ 2 ↔ 4096 * (4 * t) < t * (4 * t) := by
      ring_nf
    _ ↔ 4096 < t := Nat.mul_lt_mul_right h

end A2

/- ================================================================
   Shared finite-vector algebra
   ================================================================ -/

namespace Vector

abbrev Vec (F : Type*) (k : ℕ) := Fin k → F

variable {F : Type*} [Field F] {k : ℕ}

def dot (x y : Vec F k) : F :=
  ∑ i, x i * y i

def bump (i : Fin k) (a : F) : Vec F k :=
  fun j => if j = i then a else 0

theorem dot_comm (x y : Vec F k) :
    dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem dot_add_left (x y z : Vec F k) :
    dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (x y z : Vec F k) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_sub_left (x y z : Vec F k) :
    dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_bump (x : Vec F k) (i : Fin k) (a : F) :
    dot x (bump i a) = x i * a := by
  simp [dot, bump, mul_ite]

theorem bump_dot (x : Vec F k) (i : Fin k) (a : F) :
    dot (bump i a) x = a * x i := by
  simp [dot, bump, ite_mul]

omit [Field F] in
theorem coordinate_ne {x y : Vec F k} (h : x ≠ y) :
    ∃ i, x i ≠ y i := by
  by_contra hn
  apply h
  funext i
  by_contra hi
  exact hn ⟨i, hi⟩

end Vector

/- ================================================================
   A3. Walsh construction, exact complement and rectangle bound
   ================================================================ -/

namespace A3

open _root_.FwzK4WalshCocycleBarrier.Core.Vector

abbrev Bit := ZMod 2
abbrev U (k : ℕ) := Vec Bit k
abbrev V (k : ℕ) := Bool × U k

variable {k : ℕ}

def sign (a : Bit) : ℝ := if a = 0 then 1 else -1

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h a

theorem sign_cases (a : Bit) : sign a = 1 ∨ sign a = -1 := by
  unfold sign
  split <;> simp

theorem sign_add (a b : Bit) :
    sign (a + b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl
  · norm_num [sign]
  · norm_num [sign]
  · norm_num [sign]
  · rw [show (1 : Bit) + 1 = 0 by decide]
    norm_num [sign]

theorem sign_sq (a : Bit) : sign a ^ 2 = 1 := by
  rcases sign_cases a with h | h <;> rw [h] <;> norm_num

theorem sign_sub (a b : Bit) :
    sign (a - b) = sign a * sign b := by
  calc
    sign (a - b) = sign (a - b) * sign b ^ 2 := by
      rw [sign_sq, mul_one]
    _ = (sign (a - b) * sign b) * sign b := by ring
    _ = sign a * sign b := by
      rw [← sign_add, sub_add_cancel]

theorem walsh_zero (x : U k) (hx : x ≠ 0) :
    (∑ u : U k, sign (dot x u)) = 0 := by
  obtain ⟨i, hi⟩ := coordinate_ne hx
  change x i ≠ 0 at hi
  have hxi : x i = 1 := (bit_cases _).resolve_left hi
  let v : U k := bump i 1
  have hflip (u : U k) :
      sign (dot x (u + v)) = -sign (dot x u) := by
    rw [dot_add_right, sign_add]
    dsimp [v]
    rw [dot_bump, hxi]
    norm_num [sign]
  have he :
      (∑ u : U k, sign (dot x (u + v))) =
      ∑ u : U k, sign (dot x u) :=
    Equiv.sum_comp (Equiv.addRight v) (fun u => sign (dot x u))
  simp_rw [hflip] at he
  rw [Finset.sum_neg_distrib] at he
  linarith

def W (x : U k) (b : V k) : ℝ :=
  if b.1 then -sign (dot x b.2) else sign (dot x b.2)

theorem W_cases (x : U k) (b : V k) :
    W x b = 1 ∨ W x b = -1 := by
  rcases b with ⟨s, y⟩
  cases s <;>
    rcases sign_cases (dot x y) with h | h <;>
    simp [W, h]

theorem W_sq (x : U k) (b : V k) : W x b ^ 2 = 1 := by
  rcases W_cases x b with h | h <;> rw [h] <;> norm_num

theorem card_U (k : ℕ) : Fintype.card (U k) = 2 ^ k := by
  simp [U, Vec, Bit, ZMod.card]

theorem card_V (k : ℕ) : Fintype.card (V k) = 2 ^ (k + 1) := by
  rw [Fintype.card_prod, card_U]
  simp [pow_succ, Nat.mul_comm]

theorem row_zero (x : U k) :
    (∑ b : V k, W x b) = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [W, Finset.sum_neg_distrib]

theorem row_orthogonal (x y : U k) :
    (∑ b : V k, W x b * W y b) =
      if x = y then (Fintype.card (V k) : ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    simp [← pow_two, W_sq]
  · have hs : (∑ u : U k, sign (dot x u) * sign (dot y u)) = 0 := by
      simp_rw [← sign_sub, ← dot_sub_left]
      exact walsh_zero _ (sub_ne_zero.mpr h)
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [W, hs, h]

/- Parseval for arbitrary real row coefficients. -/

theorem row_energy (S : Finset (U k)) (f : U k → ℝ) :
    (∑ b : V k, (∑ x ∈ S, f x * W x b) ^ 2) =
      (Fintype.card (V k) : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  classical
  calc
    _ = ∑ b : V k, ∑ x ∈ S, ∑ y ∈ S,
        f x * f y * (W x b * W y b) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [pow_two, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = ∑ x ∈ S, ∑ y ∈ S, f x * f y *
        (∑ b : V k, W x b * W y b) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
    _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          simp_rw [row_orthogonal, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq, if_pos hx]
          ring

theorem walsh_energy (Y : Finset (V k)) :
    (∑ x : U k, (∑ b ∈ Y, W x b) ^ 2) ≤
      (Fintype.card (V k) : ℝ) * (Y.card : ℝ) := by
  classical
  let f : U k → ℝ := fun x => ∑ b ∈ Y, W x b
  let g : V k → ℝ := fun b => ∑ x : U k, f x * W x b
  let E : ℝ := ∑ x : U k, f x ^ 2
  have hE : 0 ≤ E := by
    dsimp [E]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum : (∑ b ∈ Y, g b) = E := by
    dsimp [g, E]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum]
    change f x * f x = f x ^ 2
    ring
  have hfull : (∑ b : V k, g b ^ 2) =
      (Fintype.card (V k) : ℝ) * E :=
    row_energy univ f
  have hsub : (∑ b ∈ Y, g b ^ 2) ≤ ∑ b : V k, g b ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Y
    (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hb : E ^ 2 ≤ (Y.card : ℝ) *
      ((Fintype.card (V k) : ℝ) * E) := by
    exact hcs.trans
      (mul_le_mul_of_nonneg_left (hsub.trans_eq hfull)
        (Nat.cast_nonneg _))
  change E ≤ _
  by_cases he : E = 0
  · rw [he]
    positivity
  · have hp := lt_of_le_of_ne hE (Ne.symm he)
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hb]

/- The selector uses both nontrivial Walsh halves. -/

def phase (a b c : V k) : ℝ :=
  if a.1 then W a.2 c else W a.2 b

def H (a b c : V k) : Prop := phase a b c = -1

def LAB (a b : V k) : Prop := a.1 = true ∨ W a.2 b = 1
def LAC (a c : V k) : Prop := a.1 = false ∨ W a.2 c = 1
def LBC (_b _c : V k) : Prop := True

def Triad (a b c : V k) : Prop :=
  LAB a b ∧ LAC a c ∧ LBC b c

theorem phase_cases (a b c : V k) :
    phase a b c = 1 ∨ phase a b c = -1 := by
  unfold phase
  split <;> exact W_cases _ _

theorem triad_iff (a b c : V k) :
    Triad a b c ↔ phase a b c = 1 := by
  rcases a with ⟨s, x⟩
  cases s <;> simp [Triad, LAB, LAC, LBC, phase]

theorem complement (a b c : V k) :
    Triad a b c ↔ ¬ H a b c := by
  rw [triad_iff]
  unfold H
  rcases phase_cases a b c with h | h <;> rw [h] <;> norm_num

theorem disjoint (a b c : V k) :
    ¬ (H a b c ∧ Triad a b c) := by
  rw [complement]
  exact fun h => h.2 h.1

def boxSum (X Y Z : Finset (V k)) (f : V k → V k → V k → ℝ) : ℝ :=
  ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, f a b c

def volume (X Y Z : Finset (V k)) : ℝ :=
  (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ)

def edges (X Y Z : Finset (V k)) : ℝ :=
  boxSum X Y Z (fun a b c => if H a b c then 1 else 0)

def linkEdges (X Y Z : Finset (V k)) : ℝ :=
  boxSum X Y Z (fun a b c => if Triad a b c then 1 else 0)

theorem signed_indicator (a b c : V k) :
    1 - 2 * (if H a b c then (1 : ℝ) else 0) = phase a b c := by
  unfold H
  rcases phase_cases a b c with h | h <;> rw [h] <;> norm_num

theorem centered (X Y Z : Finset (V k)) :
    volume X Y Z - 2 * edges X Y Z = boxSum X Y Z phase := by
  have he :
      boxSum X Y Z phase =
      boxSum X Y Z
        (fun a b c => 1 - 2 * (if H a b c then (1 : ℝ) else 0)) := by
    simp_rw [signed_indicator]
  rw [he]
  simp only [edges, boxSum, volume, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

theorem complement_count (X Y Z : Finset (V k)) :
    edges X Y Z + linkEdges X Y Z = volume X Y Z := by
  have h (a b c : V k) :
      (if H a b c then (1 : ℝ) else 0) +
      (if Triad a b c then (1 : ℝ) else 0) = 1 := by
    by_cases hh : H a b c <;> simp [complement, hh]
  unfold edges linkEdges boxSum volume
  simp only [← Finset.sum_add_distrib, h, Finset.sum_const,
    nsmul_eq_mul]
  ring

def score (Y Z : Finset (V k)) (a : V k) : ℝ :=
  if a.1 then
    (Y.card : ℝ) * ∑ c ∈ Z, W a.2 c
  else
    (Z.card : ℝ) * ∑ b ∈ Y, W a.2 b

theorem score_identity (X Y Z : Finset (V k)) :
    boxSum X Y Z phase = ∑ a ∈ X, score Y Z a := by
  unfold boxSum
  apply Finset.sum_congr rfl
  rintro ⟨s, x⟩ _
  cases s
  · change (∑ b ∈ Y, ∑ _c ∈ Z, W x b) =
      (Z.card : ℝ) * ∑ b ∈ Y, W x b
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  · change (∑ _b ∈ Y, ∑ c ∈ Z, W x c) =
      (Y.card : ℝ) * ∑ c ∈ Z, W x c
    rw [Finset.sum_const, nsmul_eq_mul]

theorem score_energy (Y Z : Finset (V k)) :
    (∑ a : V k, score Y Z a ^ 2) ≤
      (Fintype.card (V k) : ℝ) *
        (Y.card : ℝ) * (Z.card : ℝ) *
        ((Y.card : ℝ) + (Z.card : ℝ)) := by
  have hy := walsh_energy Y
  have hz := walsh_energy Z
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue (x : U k) :
      score Y Z (true, x) =
        (Y.card : ℝ) * ∑ c ∈ Z, W x c := by
    rfl
  have hfalse (x : U k) :
      score Y Z (false, x) =
        (Z.card : ℝ) * ∑ b ∈ Y, W x b := by
    rfl
  simp only [htrue, hfalse, mul_pow, ← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left hy
    (sq_nonneg (Z.card : ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hz
    (sq_nonneg (Y.card : ℝ))
  nlinarith only [h₁, h₂]

theorem rectangle (X Y Z : Finset (V k)) :
    (2 * edges X Y Z - volume X Y Z) ^ 2 ≤
      (Fintype.card (V k) : ℝ) * volume X Y Z *
        ((Y.card : ℝ) + (Z.card : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq X
    (fun _ => (1 : ℝ)) (score Y Z)
  simp only [one_mul, one_pow, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hcs
  have hsub :
      (∑ a ∈ X, score Y Z a ^ 2) ≤
      ∑ a : V k, score Y Z a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  calc
    _ = (volume X Y Z - 2 * edges X Y Z) ^ 2 := by ring
    _ = (∑ a ∈ X, score Y Z a) ^ 2 := by
      rw [centered, score_identity]
    _ ≤ (X.card : ℝ) * ∑ a ∈ X, score Y Z a ^ 2 := hcs
    _ ≤ (X.card : ℝ) *
        ((Fintype.card (V k) : ℝ) *
          (Y.card : ℝ) * (Z.card : ℝ) *
          ((Y.card : ℝ) + (Z.card : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (hsub.trans (score_energy Y Z)) (Nat.cast_nonneg _)
    _ = _ := by
      unfold volume
      ring

theorem full_phase :
    boxSum (univ : Finset (V k)) univ univ phase = 0 := by
  rw [score_identity]
  apply Finset.sum_eq_zero
  intro a _
  unfold score
  split <;> rw [row_zero] <;> ring

theorem exact_halves (k : ℕ) :
    2 * edges (univ : Finset (V k)) univ univ =
      (Fintype.card (V k) : ℝ) ^ 3 ∧
    2 * linkEdges (univ : Finset (V k)) univ univ =
      (Fintype.card (V k) : ℝ) ^ 3 := by
  have h := centered (univ : Finset (V k)) univ univ
  rw [full_phase] at h
  have g := complement_count (univ : Finset (V k)) univ univ
  simp only [volume, Finset.card_univ] at h g
  constructor <;> nlinarith only [h, g]

theorem triad_correlation (a b c : V k) :
    ((if H a b c then (1 : ℝ) else 0) - 1 / 2) *
      (if Triad a b c then (1 : ℝ) else 0) =
    -(1 / 2 : ℝ) * (if Triad a b c then (1 : ℝ) else 0) := by
  by_cases h : H a b c <;> simp [complement, h]

theorem erroneous_factor_four :
    ¬ (4 * (2 * 0 - 1 * 1 * 2 : ℤ) ^ 2 ≤
      2 * 1 * 1 * 2 * (1 + 2)) := by
  norm_num

end A3

/- ================================================================
   B. Finite averaging and the variance core of the cylinder lemma
   ================================================================ -/

namespace Mean

variable {A B : Type*} [Fintype A] [Fintype B]

def av (f : A → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card A : ℝ)

theorem congr {f g : A → ℝ} (h : ∀ x, f x = g x) :
    av f = av g := by
  rw [funext h]

theorem constant [Nonempty A] (c : ℝ) :
    av (fun _ : A => c) = c := by
  unfold av
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  field_simp

theorem add (f g : A → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, add_div]

theorem sub (f g : A → ℝ) :
    av (fun x => f x - g x) = av f - av g := by
  simp only [av, Finset.sum_sub_distrib, sub_div]

theorem smul (c : ℝ) (f : A → ℝ) :
    av (fun x => c * f x) = c * av f := by
  unfold av
  rw [← Finset.mul_sum]
  ring

theorem mul_const (f : A → ℝ) (c : ℝ) :
    av (fun x => f x * c) = av f * c := by
  unfold av
  rw [← Finset.sum_mul]
  ring

theorem swap (f : A → B → ℝ) :
    av (fun x => av (fun y => f x y)) =
    av (fun y => av (fun x => f x y)) := by
  simp only [av, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem perm (e : A ≃ A) (f : A → ℝ) :
    av (fun x => f (e x)) = av f := by
  unfold av
  rw [Equiv.sum_comp e f]

theorem mono {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g := by
  unfold av
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem cs (f g : A → ℝ) :
    av (fun x => f x * g x) ^ 2 ≤
      av (fun x => f x ^ 2) * av (fun x => g x ^ 2) := by
  unfold av
  rw [div_pow, div_mul_div_comm, pow_two (Fintype.card A : ℝ)]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

theorem square_mean [Nonempty A] (f : A → ℝ) :
    av f ^ 2 ≤ av (fun x => f x ^ 2) := by
  have h := cs (fun _ : A => (1 : ℝ)) f
  simp only [one_mul, one_pow, constant] at h
  exact h

theorem variance_indicator [Nonempty A] (f : A → ℝ)
    (hf : ∀ x, f x ^ 2 = f x) :
    av (fun x => (f x - av f) ^ 2) = av f * (1 - av f) := by
  calc
    _ = av (fun x => f x - (2 * av f) * f x + av f ^ 2) := by
      apply congr
      intro x
      nlinarith [hf x]
    _ = _ := by
      rw [add, sub, smul, constant]
      ring

theorem diagonal
    (f : A → B → ℝ)
    (hoff : ∀ x y, x ≠ y →
      av (fun t => f t x * f t y) = 0) :
    av (fun t => av (f t) ^ 2) =
      av (fun x => av (fun t => f t x ^ 2)) /
        (Fintype.card B : ℝ) := by
  classical
  calc
    _ = av (fun t => av (fun x =>
          av (fun y => f t x * f t y))) := by
      apply congr
      intro t
      rw [pow_two, ← mul_const]
      apply congr
      intro x
      rw [smul]
    _ = av (fun x => av (fun y =>
          av (fun t => f t x * f t y))) := by
      rw [swap]
      apply congr
      intro x
      rw [swap]
    _ = av (fun x => av (fun t => f t x ^ 2) /
          (Fintype.card B : ℝ)) := by
      apply congr
      intro x
      unfold av
      congr 1
      rw [Finset.sum_eq_single x]
      · simp only [pow_two]
      · intro y _ hy
        exact hoff x y (Ne.symm hy)
      · simp
    _ = _ := by
      simp only [av, ← Finset.sum_div]

end Mean

namespace Cylinder

open Mean

variable {T X C : Type*}
  [Fintype T] [Fintype X] [Fintype C]

/- Pairwise uniformity is proved for the concrete field model below. -/

structure PairUniform (Y : T → X → C) : Prop where
  uniform : ∀ (x : X) (f : C → ℝ),
    av (fun t => f (Y t x)) = av f
  independent : ∀ (x y : X), x ≠ y →
    ∀ (f g : C → ℝ),
      av (fun t => f (Y t x) * g (Y t y)) = av f * av g

def density (D : X → C → ℝ) : ℝ :=
  av (fun x => av (D x))

def profile (Y : T → X → C) (D : X → C → ℝ) (t : T) : ℝ :=
  av (fun x => D x (Y t x))

def joint (Y : T → X → C) (D : X → C → ℝ) (S : T → ℝ) : ℝ :=
  av (fun t => S t * profile Y D t)

theorem profile_mean (Y : T → X → C) (hu : PairUniform Y)
    (D : X → C → ℝ) :
    av (profile Y D) = density D := by
  unfold profile density
  rw [Mean.swap]
  apply Mean.congr
  intro x
  exact hu.uniform x (D x)

theorem profile_variance [Nonempty X] [Nonempty C]
    (Y : T → X → C) (hu : PairUniform Y)
    (D : X → C → ℝ) (hD : ∀ x c, D x c ^ 2 = D x c) :
    av (fun t => (profile Y D t - density D) ^ 2) ≤
      density D * (1 - density D) / (Fintype.card X : ℝ) := by
  let f : T → X → ℝ := fun t x => D x (Y t x) - av (D x)
  let d : X → ℝ := fun x => av (D x)
  have hf (t : T) :
      profile Y D t - density D = av (f t) := by
    dsimp [profile, density, f]
    rw [Mean.sub]
  have hoff (x y : X) (hxy : x ≠ y) :
      av (fun t => f t x * f t y) = 0 := by
    let g : C → ℝ := fun c => D x c - av (D x)
    let h : C → ℝ := fun c => D y c - av (D y)
    change av (fun t => g (Y t x) * h (Y t y)) = 0
    rw [hu.independent x y hxy g h]
    have hg : av g = 0 := by
      dsimp [g]
      rw [Mean.sub, Mean.constant, sub_self]
    rw [hg, zero_mul]
  have hdiag (x : X) :
      av (fun t => f t x ^ 2) = d x * (1 - d x) := by
    change av (fun t => (D x (Y t x) - av (D x)) ^ 2) =
      av (D x) * (1 - av (D x))
    exact (hu.uniform x (fun c => (D x c - av (D x)) ^ 2)).trans
      (Mean.variance_indicator (D x) (hD x))
  simp_rw [hf]
  rw [Mean.diagonal f hoff]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [hdiag]
  calc
    _ = av (fun x => d x - d x ^ 2) := by
      apply Mean.congr
      intro x
      ring
    _ = av d - av (fun x => d x ^ 2) := Mean.sub _ _
    _ ≤ av d * (1 - av d) := by
      nlinarith [Mean.square_mean d]
    _ = _ := rfl

theorem star [Nonempty T] [Nonempty X] [Nonempty C]
    (Y : T → X → C) (hu : PairUniform Y)
    (D : X → C → ℝ) (S : T → ℝ)
    (hD : ∀ x c, D x c ^ 2 = D x c)
    (hS : ∀ t, S t ^ 2 = S t) :
    (joint Y D S - av S * density D) ^ 2 ≤
      (av S * (1 - av S)) *
        (density D * (1 - density D) / (Fintype.card X : ℝ)) := by
  have he :
      av (fun t => (S t - av S) * (profile Y D t - density D)) =
      joint Y D S - av S * density D := by
    calc
      _ = av (fun t =>
          (S t * profile Y D t - S t * density D) -
          av S * profile Y D t + av S * density D) := by
            apply Mean.congr
            intro t
            ring
      _ = _ := by
            rw [Mean.add, Mean.sub, Mean.sub, Mean.mul_const,
                Mean.smul, Mean.constant, profile_mean Y hu D]
            unfold joint
            ring
  have hcs := Mean.cs (fun t => S t - av S)
    (fun t => profile Y D t - density D)
  rw [he, Mean.variance_indicator S hS] at hcs
  have hn : 0 ≤ av S * (1 - av S) := by
    rw [← Mean.variance_indicator S hS]
    unfold av
    exact div_nonneg
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Nat.cast_nonneg _)
  exact hcs.trans
    (mul_le_mul_of_nonneg_left (profile_variance Y hu D hD) hn)

theorem star_normalized
    (e σ δ M : ℝ) (hσ : 0 < σ) (hδ : 0 < δ) (hM : 0 < M)
    (h : (e - σ * δ) ^ 2 ≤
      σ * (1 - σ) * (δ * (1 - δ) / M)) :
    (e / (σ * δ) - 1) ^ 2 ≤
      (1 - σ) * (1 - δ) / (M * σ * δ) := by
  have hs : σ ≠ 0 := hσ.ne'
  have hd : δ ≠ 0 := hδ.ne'
  have hm : M ≠ 0 := hM.ne'
  have he :
      (e / (σ * δ) - 1) ^ 2 =
      (e - σ * δ) ^ 2 / (σ * δ) ^ 2 := by
    field_simp
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < (σ * δ) ^ 2)).mpr
  calc
    _ ≤ σ * (1 - σ) * (δ * (1 - δ) / M) := h
    _ = _ := by
      field_simp

theorem cylinder_barrier
    {σ δ M gain : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) (hM : 0 < M)
    (hσ₁ : σ ≤ 1) (hδ₁ : δ ≤ 1)
    (hg : 0 < gain)
    (hstar : gain ^ 2 ≤
      (1 - σ) * (1 - δ) / (M * σ * δ)) :
    σ * δ ≤ 1 / (M * gain ^ 2) := by
  have h := (le_div_iff₀ (by positivity : 0 < M * σ * δ)).mp hstar
  have hb : (1 - σ) * (1 - δ) ≤ 1 := by
    have h₁ : 0 ≤ 1 - σ := sub_nonneg.mpr hσ₁
    have h₂ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
    nlinarith [mul_nonneg h₁ hδ.le, mul_nonneg hσ.le h₂]
  apply (le_div_iff₀ (by positivity : 0 < M * gain ^ 2)).mpr
  calc
    _ = gain ^ 2 * (M * σ * δ) := by ring
    _ ≤ (1 - σ) * (1 - δ) := h
    _ ≤ 1 := hb

end Cylinder

/- ================================================================
   B. Concrete finite-field complex and pairwise independence
   ================================================================ -/

namespace FieldComplex

open _root_.FwzK4WalshCocycleBarrier.Core.Vector
open Mean Cylinder

variable {F : Type*} [Field F] {m : ℕ}

abbrev C (F : Type*) := Fin 3 → F
abbrev X (F : Type*) (m : ℕ) := Vec F m
abbrev U (F : Type*) (m : ℕ) := Fin 3 → X F m
abbrev T (F : Type*) (m : ℕ) := (U F m × C F) × C F
abbrev Vertex (F : Type*) (m : ℕ) := X F m × C F

/- In t = ((u,h),b), h stores the three free internal labels.
   The vector b stores the three labels directed to part four. -/

def Y (t : T F m) (x : X F m) : C F :=
  fun i => dot (t.1.1 i) x - t.2 i

def back (t : T F m) : C F :=
  ![dot (t.1.1 0) (t.1.1 1) - t.1.2 0,
    dot (t.1.1 0) (t.1.1 2) - t.1.2 1,
    dot (t.1.1 1) (t.1.1 2) - t.1.2 2]

abbrev Triangle (F : Type*) [Field F] (m : ℕ) :=
  {p : T F m × C F // p.2 = back p.1}

abbrev Tetrahedron (F : Type*) [Field F] (m : ℕ) :=
  {p : Triangle F m × Vertex F m //
    p.2.2 = Y p.1.val.1 p.2.1}

def triangleEquiv :
    Triangle F m ≃ T F m where
  toFun p := p.val.1
  invFun t := ⟨(t, back t), rfl⟩
  left_inv := by
    rintro ⟨⟨t, c⟩, hc⟩
    change c = back t at hc
    subst c
    rfl
  right_inv := by
    intro t
    rfl

def tetraEquiv :
    Tetrahedron F m ≃ Triangle F m × X F m where
  toFun p := (p.val.1, p.val.2.1)
  invFun p := ⟨(p.1, (p.2, Y p.1.val.1 p.2)), rfl⟩
  left_inv := by
    rintro ⟨⟨t, x, c⟩, hc⟩
    change c = Y t.val.1 x at hc
    subst c
    rfl
  right_inv := by
    rintro ⟨t, x⟩
    rfl

theorem unique_extension (t : T F m) (x : X F m) :
    ∃! c : C F, ∀ i, dot (t.1.1 i) x = t.2 i + c i := by
  refine ⟨Y t x, ?_, ?_⟩
  · intro i
    unfold Y
    ring
  · intro c hc
    funext i
    unfold Y
    rw [hc i]
    ring

theorem card_X (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card (X F m) = Fintype.card F ^ m := by
  simp [X, Vec]

theorem card_C (F : Type*) [Field F] [Fintype F] :
    Fintype.card (C F) = Fintype.card F ^ 3 := by
  simp [C]

theorem card_vertex (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card (Vertex F m) = Fintype.card F ^ (m + 3) := by
  rw [Fintype.card_prod, card_X, card_C, pow_add]

theorem card_triangle (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card (Triangle F m) =
      (Fintype.card F ^ m) ^ 3 * (Fintype.card F ^ 3) ^ 2 := by
  rw [Fintype.card_congr (triangleEquiv (F := F) (m := m))]
  simp only [T, U, C, X, Vec, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  ring

theorem card_tetrahedron (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card (Tetrahedron F m) =
      (Fintype.card F ^ m) ^ 4 * (Fintype.card F ^ 3) ^ 2 := by
  rw [Fintype.card_congr (tetraEquiv (F := F) (m := m)),
    Fintype.card_prod, card_triangle, card_X]
  ring

theorem triangle_density_cross (F : Type*) [Field F] [Fintype F]
    (m : ℕ) :
    Fintype.card (Triangle F m) * Fintype.card F ^ 3 =
      Fintype.card (Vertex F m) ^ 3 := by
  rw [card_triangle, card_vertex, pow_add]
  ring

theorem tetra_density_cross (F : Type*) [Field F] [Fintype F]
    (m : ℕ) :
    Fintype.card (Tetrahedron F m) * Fintype.card F ^ 6 =
      Fintype.card (Vertex F m) ^ 4 := by
  rw [card_tetrahedron, card_vertex, pow_add]
  ring

theorem Y_add (t v : T F m) (x : X F m) :
    Y (t + v) x = Y t x + Y v x := by
  funext i
  change dot (t.1.1 i + v.1.1 i) x - (t.2 i + v.2 i) =
    (dot (t.1.1 i) x - t.2 i) + (dot (v.1.1 i) x - v.2 i)
  rw [dot_add_left]
  ring

theorem shift_one (x : X F m) (c : C F) :
    ∃ v : T F m, Y v x = c := by
  refine ⟨((0, 0), -c), ?_⟩
  funext i
  simp [Y, dot]

theorem shift_pair (x y : X F m) (hxy : x ≠ y) (c : C F) :
    ∃ v : T F m, Y v x = c ∧ Y v y = 0 := by
  obtain ⟨j, hj⟩ := coordinate_ne hxy
  have hn : x j - y j ≠ 0 := sub_ne_zero.mpr hj
  let u : U F m := fun i => bump j (c i / (x j - y j))
  let b : C F := fun i => dot (u i) y
  refine ⟨((u, 0), b), ?_, ?_⟩
  · funext i
    change dot (u i) x - dot (u i) y = c i
    dsimp [u]
    rw [bump_dot, bump_dot, ← mul_sub, div_mul_cancel₀ _ hn]
  · funext i
    change dot (u i) y - dot (u i) y = 0
    ring

variable [Fintype F]

theorem uniform (x : X F m) (f : C F → ℝ) :
    av (fun t : T F m => f (Y t x)) = av f := by
  have hs (c : C F) :
      av (fun t : T F m => f (Y t x + c)) =
      av (fun t : T F m => f (Y t x)) := by
    obtain ⟨v, hv⟩ := shift_one x c
    have he := Mean.perm (Equiv.addRight v)
      (fun t : T F m => f (Y t x))
    change av (fun t : T F m => f (Y (t + v) x)) = _ at he
    simp_rw [Y_add, hv] at he
    exact he
  calc
    _ = av (fun _ : C F =>
          av (fun t : T F m => f (Y t x))) :=
      (Mean.constant _).symm
    _ = av (fun c : C F =>
          av (fun t : T F m => f (Y t x + c))) :=
      Mean.congr (fun c => (hs c).symm)
    _ = av (fun t : T F m =>
          av (fun c : C F => f (Y t x + c))) := Mean.swap _
    _ = av (fun _ : T F m => av f) := by
      apply Mean.congr
      intro t
      exact Mean.perm (Equiv.addLeft (Y t x)) f
    _ = _ := Mean.constant _

theorem pair_independent (x y : X F m) (hxy : x ≠ y)
    (f g : C F → ℝ) :
    av (fun t : T F m => f (Y t x) * g (Y t y)) =
      av f * av g := by
  have hs (c : C F) :
      av (fun t : T F m => f (Y t x + c) * g (Y t y)) =
      av (fun t : T F m => f (Y t x) * g (Y t y)) := by
    obtain ⟨v, hv, hw⟩ := shift_pair x y hxy c
    have he := Mean.perm (Equiv.addRight v)
      (fun t : T F m => f (Y t x) * g (Y t y))
    change av (fun t : T F m =>
      f (Y (t + v) x) * g (Y (t + v) y)) = _ at he
    simp_rw [Y_add, hv, hw, add_zero] at he
    exact he
  calc
    _ = av (fun _ : C F =>
          av (fun t : T F m => f (Y t x) * g (Y t y))) :=
      (Mean.constant _).symm
    _ = av (fun c : C F =>
          av (fun t : T F m => f (Y t x + c) * g (Y t y))) :=
      Mean.congr (fun c => (hs c).symm)
    _ = av (fun t : T F m =>
          av (fun c : C F => f (Y t x + c) * g (Y t y))) :=
      Mean.swap _
    _ = av (fun t : T F m => av f * g (Y t y)) := by
      apply Mean.congr
      intro t
      rw [Mean.mul_const]
      have he : av (fun c : C F => f (Y t x + c)) = av f :=
        Mean.perm (Equiv.addLeft (Y t x)) f
      rw [he]
    _ = _ := by rw [Mean.smul, uniform y g]

theorem pair_uniform (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    PairUniform (Y (F := F) (m := m)) where
  uniform := uniform
  independent := pair_independent

theorem concrete_star
    (D : X F m → C F → ℝ) (S : T F m → ℝ)
    (hD : ∀ x c, D x c ^ 2 = D x c)
    (hS : ∀ t, S t ^ 2 = S t) :
    (joint Y D S - av S * density D) ^ 2 ≤
      (av S * (1 - av S)) *
      (density D * (1 - density D) /
        ((Fintype.card F : ℝ) ^ m)) := by
  have h := Cylinder.star Y (pair_uniform F m) D S hD hS
  rw [card_X] at h
  push_cast at h
  exact h

end FieldComplex

/- ================================================================
   B. Ballast counterexample, using the same Walsh rows
   ================================================================ -/

namespace Ballast

open A3
open _root_.FwzK4WalshCocycleBarrier.Core.Vector

variable {k : ℕ}

/- The active vertices common to all fourth-part vertices in S. -/

def active (S : Finset (V k)) : Finset (U k) :=
  univ.filter (fun x => ∀ b ∈ S, W x b = 1)

def flip (b : V k) : V k := (!b.1, b.2)

theorem flip_injective :
    Function.Injective (flip (k := k)) := by
  rintro ⟨s, x⟩ ⟨t, y⟩ h
  cases s <;> cases t <;> simp [flip] at h ⊢ <;> assumption

theorem W_flip (x : U k) (b : V k) :
    W x (flip b) = -W x b := by
  rcases b with ⟨s, y⟩
  cases s <;> simp [flip, W]

theorem common_active_bound (S : Finset (V k)) :
    (S.card : ℝ) * ((active S).card : ℝ) ≤
      (Fintype.card (U k) : ℝ) := by
  classical
  let A := active S
  let g : V k → ℝ := fun b => ∑ x ∈ A, W x b
  have hg (b : V k) (hb : b ∈ S) :
      g b = (A.card : ℝ) := by
    have h₁ : ∀ x ∈ A, W x b = 1 := by
      intro x hx
      exact (Finset.mem_filter.mp hx).2 b hb
    dsimp [g]
    rw [Finset.sum_congr rfl h₁]
    simp
  have hflip (b : V k) : g (flip b) = -g b := by
    simp [g, W_flip, Finset.sum_neg_distrib]
  have hfull : (∑ b : V k, g b ^ 2) =
      (Fintype.card (V k) : ℝ) * (A.card : ℝ) := by
    simpa [g] using row_energy A (fun _ => (1 : ℝ))
  by_cases ha : A.card = 0
  · change (S.card : ℝ) * (A.card : ℝ) ≤ _
    simp [ha]
  have hpos : (0 : ℝ) < A.card := by
    exact_mod_cast Nat.pos_of_ne_zero ha
  have hd : Disjoint S (S.image flip) := by
    rw [Finset.disjoint_left]
    intro b hb hi
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hi
    have h₁ := hg (flip b') hb
    have h₂ := hg b' hb'
    have h₃ := hflip b'
    linarith only [h₁, h₂, h₃, hpos]
  have hsum :
      (∑ b ∈ S ∪ S.image flip, g b ^ 2) =
      2 * (S.card : ℝ) * (A.card : ℝ) ^ 2 := by
    rw [Finset.sum_union hd,
      Finset.sum_image flip_injective.injOn]
    have he : (∑ b ∈ S, g b ^ 2) =
        (S.card : ℝ) * (A.card : ℝ) ^ 2 := by
      calc
        _ = ∑ _b ∈ S, (A.card : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [hg b hb]
        _ = _ := by simp
    simp_rw [hflip, neg_sq]
    rw [he]
    ring
  have hsub :
      (∑ b ∈ S ∪ S.image flip, g b ^ 2) ≤
      ∑ b : V k, g b ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [hsum, hfull, Fintype.card_prod, Fintype.card_bool] at hsub
  push_cast at hsub
  change (S.card : ℝ) * (A.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hsub]

/- In each common neighbourhood the ballast has size |U|.
   All triangles lie in the active triple product. -/

def gamma (S : Finset (V k)) : ℝ :=
  (((active S).card : ℝ) /
    ((Fintype.card (U k) : ℝ) + ((active S).card : ℝ))) ^ 3

theorem gamma_bound (S : Finset (V k)) :
    gamma S ≤ (1 / ((S.card : ℝ) + 1)) ^ 3 := by
  have h := common_active_bound S
  have hp : (0 : ℝ) < Fintype.card (U k) := by positivity
  unfold gamma
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [h]

/- Exact fibre counts for the balanced-label construction. -/

def degree (b : V k) : ℝ :=
  ∑ x : U k, if W x b = 1 then (1 : ℝ) else 0

theorem degree_centered (b : V k) :
    2 * degree b - (Fintype.card (U k) : ℝ) =
      ∑ x : U k, W x b := by
  have h (x : U k) :
      2 * (if W x b = 1 then (1 : ℝ) else 0) - 1 = W x b := by
    rcases W_cases x b with h | h <;> rw [h] <;> norm_num
  have hcard :
      (∑ _x : U k, (1 : ℝ)) = (Fintype.card (U k) : ℝ) := by
    simp
  calc
    _ = ∑ x : U k,
          (2 * (if W x b = 1 then (1 : ℝ) else 0) - 1) := by
      unfold degree
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcard]
    _ = _ := Finset.sum_congr rfl (fun x _ => h x)

theorem degree_nonzero (y : U k) (hy : y ≠ 0) (s : Bool) :
    degree (s, y) = (Fintype.card (U k) : ℝ) / 2 := by
  have h := degree_centered (s, y)
  have hz : (∑ x : U k, sign (dot x y)) = 0 := by
    simp_rw [fun x => dot_comm x y]
    exact walsh_zero y hy
  have hw : (∑ x : U k, W x (s, y)) = 0 := by
    cases s
    · change (∑ x : U k, sign (dot x y)) = 0
      exact hz
    · change (∑ x : U k, -sign (dot x y)) = 0
      rw [Finset.sum_neg_distrib, hz, neg_zero]
  rw [hw] at h
  linarith only [h]

theorem degree_zero_false :
    degree (false, (0 : U k)) = (Fintype.card (U k) : ℝ) := by
  simp [degree, W, dot, sign]

theorem degree_zero_true :
    degree (true, (0 : U k)) = 0 := by
  unfold degree
  apply Finset.sum_eq_zero
  intro x _
  have hw : W x (true, (0 : U k)) = -1 := by
    simp [W, dot, sign]
  rw [hw]
  norm_num

def countK4 (k : ℕ) : ℝ :=
  ∑ b : V k, degree b ^ 3

theorem countK4_exact (k : ℕ) :
    64 * countK4 k =
      (Fintype.card (V k) : ℝ) ^ 4 +
      6 * (Fintype.card (V k) : ℝ) ^ 3 := by
  classical
  let s : ℝ := Fintype.card (U k)
  have hpair (y : U k) :
      degree (true, y) ^ 3 + degree (false, y) ^ 3 =
      s ^ 3 / 4 + (if y = 0 then 3 * s ^ 3 / 4 else 0) := by
    by_cases hy : y = 0
    · subst y
      rw [degree_zero_true, degree_zero_false]
      simp only [ite_true]
      dsimp [s]
      ring
    · rw [degree_nonzero y hy true, degree_nonzero y hy false]
      simp only [hy, ite_false]
      dsimp [s]
      ring
  have hcount :
      countK4 k = s * (s ^ 3 / 4) + 3 * s ^ 3 / 4 := by
    unfold countK4
    rw [Fintype.sum_prod_type, Fintype.sum_bool,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ y : U k,
          (s ^ 3 / 4 + if y = 0 then 3 * s ^ 3 / 4 else 0) :=
        Finset.sum_congr rfl (fun y _ => hpair y)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [s]
  rw [hcount, Fintype.card_prod, Fintype.card_bool]
  push_cast
  dsimp [s]
  ring

theorem countK4_dense (k : ℕ) :
    (Fintype.card (V k) : ℝ) ^ 4 ≤ 64 * countK4 k := by
  rw [countK4_exact]
  exact le_add_of_nonneg_right (by positivity)

theorem jensen_without_replacement_fails :
    ((Nat.choose 2 3 : ℕ) : ℚ) / (Nat.choose 16 3 : ℕ) <
      ((2 : ℚ) / 16) ^ 3 := by
  norm_num [Nat.choose]

end Ballast

/- ================================================================
   B. Honest finite K3 -> K4 lifting interface
   ================================================================ -/

namespace Transfer

variable {V : Type*}

structure Graph4 (V : Type*) where
  e12 : V → V → Prop
  e13 : V → V → Prop
  e23 : V → V → Prop
  e14 : V → V → Prop
  e24 : V → V → Prop
  e34 : V → V → Prop

def Tri (G : Graph4 V) (x y z : V) : Prop :=
  G.e12 x y ∧ G.e13 x z ∧ G.e23 y z

def Four (G : Graph4 V) (x y z w : V) : Prop :=
  Tri G x y z ∧ G.e14 x w ∧ G.e24 y w ∧ G.e34 z w

def Common (G : Graph4 V)
    (S X Y Z : Finset V) : Prop :=
  (∀ x ∈ X, ∀ w ∈ S, G.e14 x w) ∧
  (∀ y ∈ Y, ∀ w ∈ S, G.e24 y w) ∧
  (∀ z ∈ Z, ∀ w ∈ S, G.e34 z w)

def Complete3 (G : Graph4 V) (X Y Z : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, Tri G x y z

def Complete4 (G : Graph4 V) (X Y Z S : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ w ∈ S, Four G x y z w

def TriCount (G : Graph4 V) (X Y Z : Finset V) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
    if Tri G x y z then 1 else 0

def Dense3 (G : Graph4 V) (γ : ℝ) (X Y Z : Finset V) : Prop :=
  γ * (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) ≤
    (TriCount G X Y Z : ℝ)

theorem lift_common (G : Graph4 V)
    (S X Y Z A B C : Finset V)
    (hc : Common G S X Y Z)
    (ha : A ⊆ X) (hb : B ⊆ Y) (hcc : C ⊆ Z)
    (ht : Complete3 G A B C) :
    Complete4 G A B C S := by
  intro x hx y hy z hz w hw
  exact ⟨ht x hx y hy z hz,
    hc.1 x (ha hx) w hw,
    hc.2.1 y (hb hy) w hw,
    hc.2.2 z (hcc hz) w hw⟩

/- γ₀ and M₀ are fixed before the particular neighbourhood is chosen.
   The K3 input is stated for three possibly unequal parts. -/

structure TriangleInput (G : Graph4 V)
    (γ₀ : ℝ) (M₀ t : ℕ) : Prop where
  extract :
    ∀ X Y Z : Finset V,
      M₀ ≤ X.card → M₀ ≤ Y.card → M₀ ≤ Z.card →
      Dense3 G γ₀ X Y Z →
      ∃ A B C : Finset V,
        A ⊆ X ∧ B ⊆ Y ∧ C ⊆ Z ∧
        A.card = t ∧ B.card = t ∧ C.card = t ∧
        Complete3 G A B C

/- This is the unresolved selection step for general dense K4 graphs.
   X,Y,Z are allowed to be cleaned subsets of common neighbourhoods. -/

def CleanSelection (G : Graph4 V)
    (γ₀ : ℝ) (M₀ t : ℕ) : Prop :=
  ∃ S X Y Z : Finset V,
    S.card = t ∧ Common G S X Y Z ∧
    M₀ ≤ X.card ∧ M₀ ≤ Y.card ∧ M₀ ≤ Z.card ∧
    Dense3 G γ₀ X Y Z

theorem lift_with_fixed_threshold (G : Graph4 V)
    (γ₀ : ℝ) (M₀ t : ℕ)
    (h3 : TriangleInput G γ₀ M₀ t)
    (hsel : CleanSelection G γ₀ M₀ t) :
    ∃ A B C S : Finset V,
      A.card = t ∧ B.card = t ∧ C.card = t ∧ S.card = t ∧
      Complete4 G A B C S := by
  obtain ⟨S, X, Y, Z, hs, hc, hx, hy, hz, hd⟩ := hsel
  obtain ⟨A, B, C, ha, hb, hcc, sa, sb, sc, ht⟩ :=
    h3.extract X Y Z hx hy hz hd
  exact ⟨A, B, C, S, sa, sb, sc, hs,
    lift_common G S X Y Z A B C hc ha hb hcc ht⟩

end Transfer

end FwzK4WalshCocycleBarrier.Core
