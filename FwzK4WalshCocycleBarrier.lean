module

public import FwzK4WalshCocycleBarrier.Defs
public import FwzK4WalshCocycleBarrier.Core
public import FwzK4WalshCocycleBarrier.WalshGraph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 1600000

namespace FwzK4WalshCocycleBarrier

open Finset
open scoped Classical

noncomputable section

variable {k : ℕ}

private lemma dot_eq (x y : U k) : dot x y = WalshK4Barrier.dot x y := by
  unfold dot WalshK4Barrier.dot dotNat WalshK4Barrier.dotNat
  rfl

private lemma walshAdj_iff (v w : V k) : walshAdj v w ↔ WalshK4Barrier.walshAdj v w := by
  simp only [walshAdj, WalshK4Barrier.walshAdj, dot_eq]

private lemma filter_walshAdj_eq (v : V k) :
    univ.filter (fun w : V k => walshAdj v w) =
    univ.filter (fun w : V k => WalshK4Barrier.walshGraph4 k v w) := by
  ext w
  simp only [mem_filter, mem_univ, true_and, WalshK4Barrier.walshGraph4, walshAdj_iff]

private lemma commonNbr_eq (S : Finset (V k)) :
    commonNbr S = WalshK4Barrier.commonNbr S := by
  ext v
  simp only [commonNbr, WalshK4Barrier.commonNbr, mem_filter, mem_univ, true_and, walshAdj_iff]

private lemma commonK3Set_eq (S : Finset (V k)) :
    commonK3Set S = WalshK4Barrier.commonK3Set S := by
  ext t
  simp only [commonK3Set, WalshK4Barrier.commonK3Set, mem_filter, mem_univ, true_and,
    commonNbr_eq, walshAdj_iff]

private lemma isBlowup4_iff (A B C D : Finset (V k)) :
    IsBlowup4 (@walshAdj k) A B C D ↔
      WalshK4Barrier.IsBlowup4 (WalshK4Barrier.walshGraph4 k) A B C D := by
  simp only [IsBlowup4, WalshK4Barrier.IsBlowup4, WalshK4Barrier.walshGraph4, walshAdj_iff]

private lemma k4set_eq (k : ℕ) : K4Set k = WalshK4Barrier.K4Set k := by
  ext q
  simp only [K4Set, WalshK4Barrier.K4Set, mem_filter, mem_univ, true_and,
    walshAdjBool, beq_iff_eq, ← walshAdj_iff, walshAdj]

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
  refine ⟨?_, ?_, WalshK4Barrier.disc_sharp_witness k⟩
  · intro A B
    exact ⟨WalshK4Barrier.walsh_box_discrepancy_le A B,
      fun ha hb => WalshK4Barrier.walsh_box_extremizer_iff ha hb⟩
  · intro X Y Z
    exact ⟨WalshK4Barrier.disc_discrepancy_le X Y Z,
      fun hx hy hz => WalshK4Barrier.disc_extremizer_iff hx hy hz,
      fun hx hy hz => WalshK4Barrier.disc_extremizer_antipodal_pure hx hy hz⟩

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
  have hreg := WalshK4Barrier.walshGraph4_regular k
  have hblow := WalshK4Barrier.walshGraph4_blowup_sharp k
  have hseed := WalshK4Barrier.walshGraph4_seed_collapse_and_extraction_obstruction k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    rw [filter_walshAdj_eq v]
    exact hreg v
  · intro hk
    rw [k4set_eq k]
    exact WalshK4Barrier.walshGraph4_k4_count k hk
  · refine ⟨?_, ?_⟩
    · intro A B C D t hb ha hbb hc hd
      exact hblow.1 A B C D t ((isBlowup4_iff A B C D).mp hb) ha hbb hc hd
    · obtain ⟨L, hl, hb⟩ := hblow.2
      exact ⟨L, hl, (isBlowup4_iff L L L L).mpr hb⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro S
      rw [commonNbr_eq S, commonK3Set_eq S]
      exact hseed.1 S
    · intro m num den picks hinj hnum hle
      rw [commonNbr_eq] at hle
      exact hseed.2.1 m num den picks hinj hnum hle
    · intro m num den picks hinj hnum hle
      rw [commonK3Set_eq] at hle
      exact hseed.2.2 m num den picks hinj hnum hle

/-! ### Ballast `4`-Partite Graph & Clean-Subset `K_3 → K_4` Lifting Obstruction -/

private lemma hadSq (x u : U k) : H x u * H x u = 1 := by
  unfold H
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold bitSign
  split <;> norm_num

private lemma walshSq (x : U k) (b : V k) : W x b * W x b = 1 := by
  unfold W
  split <;> simp [hadSq]

private lemma gram (u v : U k) :
    (∑ x : U k, H x u * H x v) = if u = v then n k else 0 := by
  by_cases h : u = v
  · subst v
    simp [hadSq, n, U, Fintype.card_fun, nsmul_eq_mul]
  rw [if_neg h]
  obtain ⟨i, hi⟩ : ∃ i : Fin k, u i ≠ v i := by
    by_contra hn
    apply h
    funext j
    by_contra hj
    exact hn ⟨j, hj⟩
  let τ : U k → U k := fun x j => if j = i then !(x j) else x j
  have hτ : Function.Involutive τ := by
    intro x
    funext j
    by_cases hj : j = i <;> simp [τ, hj]
  have hp : (∏ j : Fin k, if j = i then (-1 : ℤ) else 1) = -1 := by
    rw [prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have twist (x : U k) :
      H (τ x) u * H (τ x) v = -(H x u * H x v) := by
    calc
      _ = ∏ j : Fin k, (if j = i then (-1 : ℤ) else 1) *
          (bitSign (x j) (u j) * bitSign (x j) (v j)) := by
        unfold H
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          cases hu : u i <;> cases hv : v i <;> cases hx : x i <;>
            simp [τ, bitSign, hu, hv, hx] at hi ⊢
        · simp [τ, hj]
      _ = _ := by
        rw [prod_mul_distrib, hp, prod_mul_distrib]
        simp [H]
  have he := Fintype.sum_equiv (⟨τ, τ, hτ, hτ⟩ : U k ≃ U k)
    (fun x => H (τ x) u * H (τ x) v)
    (fun x => H x u * H x v) (fun _ => rfl)
  simp only [twist, sum_neg_distrib] at he
  linarith only [he]

private lemma splitSum (T : Finset (V k)) (f : V k → ℤ) :
    (∑ p ∈ T, f p) =
      (∑ u ∈ half T false, f (false, u)) +
      (∑ u ∈ half T true, f (true, u)) := by
  have ht : (univ : Finset (V k)).filter (fun p => p ∈ T) = T := by ext p; simp
  have hb : (univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
  calc
    _ = ∑ p : V k, (if p ∈ T then f p else 0) := by rw [← sum_filter, ht]
    _ = _ := by rw [Fintype.sum_prod_type, hb]; simp [half, sum_filter]

private def bDelta (T : Finset (V k)) (u : U k) : ℤ :=
  (if (false, u) ∈ T then 1 else 0) - (if (true, u) ∈ T then 1 else 0)

private def bRow (T : Finset (V k)) (x : U k) : ℤ := ∑ b ∈ T, W x b

private lemma bRow_sq_le (T : Finset (V k)) :
    (∑ x : U k, bRow T x ^ 2) ≤ n k * (T.card : ℤ) := by
  have expand (x : U k) : bRow T x = ∑ u : U k, bDelta T u * H x u := by
    unfold bRow
    rw [splitSum]
    simp only [half, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h0 : (false, u) ∈ T <;> by_cases h1 : (true, u) ∈ T <;>
      simp [W, bDelta, h0, h1] <;> ring
  have inv (v : U k) : (∑ x : U k, bRow T x * H x v) = bDelta T v * n k := by
    simp only [expand, sum_mul, mul_assoc]
    rw [sum_comm, sum_eq_single v]
    · rw [← mul_sum, gram, if_pos rfl]
    · intro u _ huv; rw [← mul_sum, gram, if_neg huv, mul_zero]
    · simp
  have he : (∑ x : U k, bRow T x ^ 2) = n k * ∑ u : U k, bDelta T u ^ 2 := by
    calc
      _ = ∑ x : U k, bRow T x * (∑ u : U k, bDelta T u * H x u) := by
        simp only [← expand, pow_two]
      _ = ∑ u : U k, bDelta T u * (∑ x : U k, bRow T x * H x u) := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [inv]; rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  have hc : (T.card : ℤ) = ∑ u : U k,
      ((if (false, u) ∈ T then (1 : ℤ) else 0) + (if (true, u) ∈ T then (1 : ℤ) else 0)) := by
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simpa only [half, sum_const, nsmul_eq_mul, mul_one] using splitSum T (fun _ => (1 : ℤ))
  have hd : (∑ u : U k, bDelta T u ^ 2) ≤ (T.card : ℤ) := by
    rw [hc]
    apply sum_le_sum
    intro u _
    by_cases h0 : (false, u) ∈ T <;> by_cases h1 : (true, u) ∈ T <;>
      norm_num [bDelta, h0, h1]
  rw [he]
  exact mul_le_mul_of_nonneg_left hd (by unfold n; positivity)

private lemma restricted_sq {ι : Type} [Fintype ι] (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℤ) * (∑ i : ι, f i ^ 2) := by
  have hp : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (f i ^ 2 + f j ^ 2 - 2 * f i * f j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by linarith only [sq_nonneg (f i - f j)]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul] at hp
  have he : (∑ i ∈ S, f i ^ 2) ≤ ∑ i : ι, f i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ (S.card : ℤ) * (∑ i ∈ S, f i ^ 2) := by linarith only [hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

private lemma active_spec (S : Finset (V k)) (x : U k) :
    x ∈ active S ↔ ∀ b ∈ S, W x b = 1 := by
  simp [active, half, common, spoke]

private lemma shrink_nat (S : Finset (V k)) :
    S.card * (active S).card ≤ 2 ^ k := by
  have hr : (∑ x ∈ active S, bRow S x) = (S.card : ℤ) * (active S).card := by
    calc
      _ = ∑ _x ∈ active S, (S.card : ℤ) := by
        apply sum_congr rfl
        intro x hx
        unfold bRow
        calc
          _ = ∑ _b ∈ S, (1 : ℤ) := sum_congr rfl (fun b hb => (active_spec S x).mp hx b hb)
          _ = _ := by simp
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have h1 := restricted_sq (active S) (bRow S)
  have h2 := mul_le_mul_of_nonneg_left (bRow_sq_le S) (Nat.cast_nonneg (active S).card)
  have h3 := h1.trans h2
  rw [hr] at h3
  have hz : (S.card : ℤ) * (active S).card ≤ n k := by
    apply le_of_not_gt
    intro bad
    have hn : 0 < n k := by unfold n; positivity
    have hmul : ((active S).card : ℤ) * (n k * (S.card : ℤ)) <
        ((S.card : ℤ) * (active S).card) ^ 2 := by
      nlinarith [hn, bad]
    linarith
  unfold n at hz
  exact_mod_cast hz

private lemma common_card_eq (S : Finset (V k)) :
    (common S).card = (active S).card + 2 ^ k := by
  have ht : half (common S) true = univ := by ext x; simp [half, common, spoke]
  have h := splitSum (common S) (fun _ => (1 : ℤ))
  rw [ht] at h
  have hz : ((common S).card : ℤ) = ((active S).card : ℤ) + 2 ^ k := by
    simpa [active, U, Fintype.card_fun, nsmul_eq_mul] using h
  exact_mod_cast hz

private lemma clique_count (k : ℕ) :
    64 * countK4 k = Fintype.card (V k) ^ 4 + 6 * Fintype.card (V k) ^ 3 := by
  let o : U k := fun _ => false
  have ho (x : U k) : H x o = 1 := by simp [H, o, bitSign]
  have hu : (Fintype.card (U k) : ℤ) = n k := by simp [U, n, Fintype.card_fun]
  have hN : (Fintype.card (V k) : ℤ) = 2 * n k := by simp [V, U, n, Fintype.card_fun]
  have degree (b : V k) :
      2 * ((active {b}).card : ℤ) = n k + ∑ x : U k, W x b := by
    have ha : active {b} = univ.filter fun x => W x b = 1 := by ext x; simp [active_spec]
    calc
      _ = ∑ x : U k, if W x b = 1 then (2 : ℤ) else 0 := by
        rw [← sum_filter, ← ha]; simp [nsmul_eq_mul, mul_comm]
      _ = ∑ x : U k, (1 + W x b) := by
        apply sum_congr rfl; intro x _
        have hp : (W x b - 1) * (W x b + 1) = 0 := by linarith only [walshSq x b]
        rcases mul_eq_zero.mp hp with h | h
        · norm_num [sub_eq_zero.mp h]
        · have hn : W x b = -1 := by linarith only [h]
          norm_num [hn]
      _ = _ := by rw [sum_add_distrib]; simp [nsmul_eq_mul, hu]
  have eight (b : V k) :
      8 * ((triangles {b}).card : ℤ) = (n k + ∑ x : U k, W x b) ^ 3 := by
    rw [← degree]
    have hcard : (triangles {b}).card = (active {b}).card ^ 3 := by
      unfold triangles
      rw [Finset.product_eq_sprod, Finset.product_eq_sprod, card_product, card_product]
      ring
    rw [hcard]
    push_cast
    ring
  have fiber (u : U k) :
      8 * ((triangles {(false, u)}).card : ℤ) +
      8 * ((triangles {(true, u)}).card : ℤ) =
      2 * n k ^ 3 + (if u = o then 6 * n k ^ 3 else 0) := by
    have hc := gram u o
    simp only [ho, mul_one] at hc
    rw [eight, eight]
    simp only [W, Bool.false_eq_true, if_false, if_true, sum_neg_distrib, hc, eq_self]
    split <;> ring
  have h8 : 8 * (countK4 k : ℤ) =
      ∑ u : U k, (2 * n k ^ 3 + (if u = o then 6 * n k ^ 3 else 0)) := by
    unfold countK4
    rw [Nat.cast_sum, splitSum]
    simp only [half, mem_univ, filter_true, ← sum_add_distrib]
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [mul_add]; exact fiber u
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, hu,
    sum_ite_eq', if_pos (mem_univ o)] at h8
  have h : 64 * (countK4 k : ℤ) =
      (Fintype.card (V k) : ℤ) ^ 4 + 6 * (Fintype.card (V k) : ℤ) ^ 3 := by
    rw [hN]; linarith only [h8]
  exact_mod_cast h

private lemma false_subset_active {S X : Finset (V k)}
    (hc : ∀ x ∈ X, ∀ w ∈ S, spoke x w) :
    (X.filter fun v => v.1 = false).card ≤ (active S).card := by
  have hinj : Function.Injective (fun u : U k => ((false, u) : V k)) :=
    fun _ _ h => congrArg Prod.snd h
  have hsub : X.filter (fun v => v.1 = false) ⊆ (active S).image (fun u => (false, u)) := by
    rintro ⟨b, u⟩ hv
    obtain ⟨hx, hb⟩ := mem_filter.mp hv
    dsimp only at hb
    subst hb
    refine mem_image.mpr ⟨u, ?_, rfl⟩
    simp only [active, half, common, mem_filter, mem_univ, true_and]
    exact fun w hw => hc (false, u) hx w hw
  calc
    (X.filter fun v => v.1 = false).card
      ≤ ((active S).image (fun u => (false, u))).card := card_le_card hsub
    _ = (active S).card := card_image_of_injective _ hinj

private lemma ballast_tricount_le_active_cube {S X Y Z : Finset (V k)}
    (hc : Common4 (BallastGraph4 k) S X Y Z) :
    TriCount (BallastGraph4 k) X Y Z ≤ (active S).card ^ 3 := by
  let Xf := X.filter fun v => v.1 = false
  let Yf := Y.filter fun v => v.1 = false
  let Zf := Z.filter fun v => v.1 = false
  have htri : TriCount (BallastGraph4 k) X Y Z ≤ Xf.card * Yf.card * Zf.card := by
    unfold TriCount
    calc
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if Tri (BallastGraph4 k) x y z then 1 else 0)
        ≤ ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
            (if x.1 = false then 1 else 0) *
            ((if y.1 = false then 1 else 0) * (if z.1 = false then 1 else 0)) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
          by_cases ht : Tri (BallastGraph4 k) x y z
          · rw [if_pos ht]
            obtain ⟨⟨hx, hy⟩, ⟨_, hz⟩, _⟩ := ht
            simp [hx, hy, hz]
          · simp [ht]
      _ = (∑ x ∈ X, if x.1 = false then 1 else 0) *
          ((∑ y ∈ Y, if y.1 = false then 1 else 0) *
           (∑ z ∈ Z, if z.1 = false then 1 else 0)) := by
          simp_rw [← mul_sum, ← sum_mul]
      _ = Xf.card * Yf.card * Zf.card := by
          simp only [Xf, Yf, Zf, ← sum_filter, sum_const, smul_eq_mul, mul_one, Nat.mul_assoc]
  have hx := false_subset_active hc.1
  have hy := false_subset_active hc.2.1
  have hz := false_subset_active hc.2.2
  calc
    TriCount (BallastGraph4 k) X Y Z ≤ Xf.card * Yf.card * Zf.card := htri
    _ ≤ (active S).card * (active S).card * (active S).card :=
        Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    _ = (active S).card ^ 3 := by ring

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
  have hcardV : Fintype.card (V k) = 2 * 2 ^ k := WalshK4Barrier.card_V k
  have hclean_bound : ∀ (S X Y Z : Finset (V k)), Common4 (BallastGraph4 k) S X Y Z →
      TriCount (BallastGraph4 k) X Y Z ≤ (active S).card ^ 3 ∧
      8 * S.card ^ 3 * TriCount (BallastGraph4 k) X Y Z ≤ Fintype.card (V k) ^ 3 := by
    intro S X Y Z hc
    have h1 := ballast_tricount_le_active_cube hc
    have hsh := shrink_nat S
    have h2 : 8 * S.card ^ 3 * TriCount (BallastGraph4 k) X Y Z ≤ Fintype.card (V k) ^ 3 := by
      calc
        8 * S.card ^ 3 * TriCount (BallastGraph4 k) X Y Z
          ≤ 8 * S.card ^ 3 * (active S).card ^ 3 := Nat.mul_le_mul_left _ h1
        _ = (2 * (S.card * (active S).card)) ^ 3 := by ring
        _ ≤ (2 * 2 ^ k) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hsh) 3
        _ = Fintype.card (V k) ^ 3 := by rw [hcardV]
    exact ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro α G γ₀ M₀ t horacle hsel
    obtain ⟨S, X, Y, Z, hs, hc, hx, hy, hz, hd⟩ := hsel
    obtain ⟨A, B, C, ha, hb, hcc, sa, sb, sc, ht⟩ := horacle.extract X Y Z hx hy hz hd
    refine ⟨A, B, C, S, sa, sb, sc, hs, ?_⟩
    intro x hxa y hyb z hzc w hws
    exact ⟨ht x hxa y hyb z hzc, hc.1 x (ha hxa) w hws, hc.2.1 y (hb hyb) w hws, hc.2.2 z (hcc hzc) w hws⟩
  · refine ⟨clique_count k, ?_, ?_⟩
    · rw [clique_count k]; exact Nat.le_add_right _ _
    · intro S
      refine ⟨?_, fun X Y Z hc => hclean_bound S X Y Z hc⟩
      rw [hcardV, common_card_eq S]
      omega
  · intro α γ₀ M₀ t hα hγ hM hgt hsel
    obtain ⟨S, X, Y, Z, hs, hc, hx, hy, hz, hd⟩ := hsel
    have hcb := (hclean_bound S X Y Z hc).2
    rw [hs] at hcb
    have hcbR : 8 * (t : ℝ) ^ 3 * (TriCount (BallastGraph4 k) X Y Z : ℝ) ≤
        (Fintype.card (V k) : ℝ) ^ 3 := by exact_mod_cast hcb
    have hVpos : (0 : ℝ) < Fintype.card (V k) := by rw [hcardV]; positivity
    have hxR : α * (Fintype.card (V k) : ℝ) ≤ (X.card : ℝ) := hM.trans (by exact_mod_cast hx)
    have hyR : α * (Fintype.card (V k) : ℝ) ≤ (Y.card : ℝ) := hM.trans (by exact_mod_cast hy)
    have hzR : α * (Fintype.card (V k) : ℝ) ≤ (Z.card : ℝ) := hM.trans (by exact_mod_cast hz)
    have ha0 : 0 ≤ α * (Fintype.card (V k) : ℝ) := by positivity
    have hvol : (α * (Fintype.card (V k) : ℝ)) ^ 3 ≤
        (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) := by
      have hxy : (α * (Fintype.card (V k) : ℝ)) * (α * (Fintype.card (V k) : ℝ)) ≤
          (X.card : ℝ) * (Y.card : ℝ) :=
        mul_le_mul hxR hyR ha0 (Nat.cast_nonneg _)
      have hxyz := mul_le_mul hxy hzR ha0 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      linarith [show (α * (Fintype.card (V k) : ℝ)) ^ 3 =
        (α * (Fintype.card (V k) : ℝ)) * (α * (Fintype.card (V k) : ℝ)) *
        (α * (Fintype.card (V k) : ℝ)) by ring]
    have hd_low : γ₀ * (α * (Fintype.card (V k) : ℝ)) ^ 3 ≤
        (TriCount (BallastGraph4 k) X Y Z : ℝ) := by
      have h1 : γ₀ * (α * (Fintype.card (V k) : ℝ)) ^ 3 ≤
          γ₀ * ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hvol hγ.le
      unfold Dense3 at hd
      linarith [show γ₀ * ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ)) =
        γ₀ * (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) by ring]
    have ht0 : 0 ≤ 8 * (t : ℝ) ^ 3 := by positivity
    have hcomb : 8 * α ^ 3 * γ₀ * (t : ℝ) ^ 3 * (Fintype.card (V k) : ℝ) ^ 3 ≤
        (Fintype.card (V k) : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hd_low ht0
      linarith [hcbR, show 8 * (t : ℝ) ^ 3 * (γ₀ * (α * (Fintype.card (V k) : ℝ)) ^ 3) =
        8 * α ^ 3 * γ₀ * (t : ℝ) ^ 3 * (Fintype.card (V k) : ℝ) ^ 3 by ring]
    have hV3 : 0 < (Fintype.card (V k) : ℝ) ^ 3 := pow_pos hVpos 3
    have hbad : (Fintype.card (V k) : ℝ) ^ 3 <
        8 * α ^ 3 * γ₀ * (t : ℝ) ^ 3 * (Fintype.card (V k) : ℝ) ^ 3 := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hgt hV3
    linarith

end

end FwzK4WalshCocycleBarrier
