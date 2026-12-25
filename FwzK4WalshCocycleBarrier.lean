module

public import FwzK4WalshCocycleBarrier.Defs
public import FwzK4WalshCocycleBarrier.Core
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 1200000

namespace FwzK4WalshCocycleBarrier

open Finset
open scoped Classical

noncomputable section

variable {k : ℕ}








@[simp] lemma card_dotProduct {α β : Type*} (s : Finset α) (t : Finset β) :
    (s.product t).card = s.card * t.card := card_product s t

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

theorem gram (u v : U k) :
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
    · intro j _ hj
      simp [hj]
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
  have ht : (univ : Finset (V k)).filter (fun p => p ∈ T) = T := by
    ext p
    simp
  have hb : (univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  calc
    _ = ∑ p : V k, (if p ∈ T then f p else 0) := by
      rw [← sum_filter, ht]
    _ = _ := by
      rw [Fintype.sum_prod_type, hb]
      simp [half, sum_filter]

theorem nuSpec (T : Finset (V k)) :
    (∑ u : U k, delta T u ^ 2) = nu T ∧
    nu T ≤ (T.card : ℤ) ∧ nu T ≤ 2 * n k - (T.card : ℤ) := by
  have he : (∑ u : U k, delta T u ^ 2) = nu T := by
    have hi (u : U k) : delta T u ^ 2 =
        if ¬ ((false, u) ∈ T ↔ (true, u) ∈ T) then (1 : ℤ) else 0 := by
      by_cases h0 : (false, u) ∈ T <;> by_cases h1 : (true, u) ∈ T <;>
        norm_num [delta, h0, h1]
    simp only [hi]
    rw [← sum_filter]
    simp [nu, nsmul_eq_mul]
  have hc : (T.card : ℤ) = ∑ u : U k,
      ((if (false, u) ∈ T then (1 : ℤ) else 0) +
       (if (true, u) ∈ T then (1 : ℤ) else 0)) := by
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simpa only [half, sum_const, nsmul_eq_mul, mul_one]
      using splitSum T (fun _ => (1 : ℤ))
  refine ⟨he, ?_, ?_⟩
  · rw [← he, hc]
    apply sum_le_sum
    intro u _
    by_cases h0 : (false, u) ∈ T <;> by_cases h1 : (true, u) ∈ T <;>
      norm_num [delta, h0, h1]
  · have hn : 2 * n k = ∑ _u : U k, (2 : ℤ) := by
      simp [n, U, Fintype.card_fun, nsmul_eq_mul, mul_comm]
    rw [← he, hc, hn, ← sum_sub_distrib]
    apply sum_le_sum
    intro u _
    by_cases h0 : (false, u) ∈ T <;> by_cases h1 : (true, u) ∈ T <;>
      norm_num [delta, h0, h1]

theorem fourier (T : Finset (V k)) :
    (∀ v : U k, (∑ x : U k, row T x * H x v) = delta T v * n k) ∧
    (∑ x : U k, row T x ^ 2) = n k * nu T := by
  have expand (x : U k) : row T x = ∑ u : U k, delta T u * H x u := by
    unfold row
    rw [splitSum]
    simp only [half, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h0 : (false, u) ∈ T <;> by_cases h1 : (true, u) ∈ T <;>
      simp [W, delta, h0, h1] <;> ring
  have inv (v : U k) :
      (∑ x : U k, row T x * H x v) = delta T v * n k := by
    simp only [expand, sum_mul, mul_assoc]
    rw [sum_comm, sum_eq_single v]
    · rw [← mul_sum, gram, if_pos rfl]
    · intro u _ huv
      rw [← mul_sum, gram, if_neg huv, mul_zero]
    · simp
  refine ⟨inv, ?_⟩
  calc
    _ = ∑ x : U k, row T x * (∑ u : U k, delta T u * H x u) := by
      simp only [← expand, pow_two]
    _ = ∑ u : U k, delta T u * (∑ x : U k, row T x * H x u) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [inv]
      rw [← (nuSpec T).1, mul_sum]
      apply sum_congr rfl
      intro u _
      ring

private lemma restricted {ι : Type} [Fintype ι] (S : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℤ) * (∑ i : ι, f i ^ 2) := by
  have hp : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      (f i ^ 2 + f j ^ 2 - 2 * f i * f j) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    linarith only [sq_nonneg (f i - f j)]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, ← mul_sum, ← sum_mul] at hp
  have he : (∑ i ∈ S, f i ^ 2) ≤ ∑ i : ι, f i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)
  calc
    _ ≤ (S.card : ℤ) * (∑ i ∈ S, f i ^ 2) := by linarith only [hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem rectangle (P : Finset (U k)) (T : Finset (V k)) :
    R P T ^ 2 ≤ n k * (P.card : ℤ) * nu T ∧
    n k * (P.card : ℤ) * nu T ≤ n k * (P.card : ℤ) * (T.card : ℤ) := by
  have h := restricted P (row T)
  rw [(fourier T).2] at h
  constructor
  · calc
      _ ≤ (P.card : ℤ) * (n k * nu T) := h
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_left (nuSpec T).2.1 (by unfold n; positivity)

private lemma signedSum (X Y Z : Finset (V k)) :
    disc X Y Z = ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, phase a b c := by
  let B := X ×ˢ (Y ×ˢ Z)
  let F : V k × V k × V k → ℤ := fun p => phase p.1 p.2.1 p.2.2
  have hs (p : V k × V k × V k) :
      F p = 1 - 2 * (if F p = -1 then (1 : ℤ) else 0) := by
    have hf : F p * F p = 1 := by
      dsimp only [F, phase]
      split <;> exact walshSq _ _
    have hp : (F p - 1) * (F p + 1) = 0 := by linarith only [hf]
    rcases mul_eq_zero.mp hp with h | h
    · norm_num [sub_eq_zero.mp h]
    · have hn : F p = -1 := by linarith only [h]
      norm_num [hn]
  calc
    _ = ∑ p ∈ B, ((1 : ℤ) - 2 * (if F p = -1 then (1 : ℤ) else 0)) := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp [disc, edges, vol, B, F, card_product, mul_assoc]
    _ = ∑ p ∈ B, F p := sum_congr rfl (fun p _ => (hs p).symm)
    _ = _ := by
      change (∑ p ∈ X ×ˢ (Y ×ˢ Z), phase p.1 p.2.1 p.2.2) = _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a _
      change (∑ p ∈ Y ×ˢ Z, phase a p.1 p.2) = _
      rw [Finset.sum_product]

theorem box (X Y Z : Finset (V k)) : BoxBound X Y Z := by
  let G : V k → ℤ := fun a =>
    if a.1 = true then (Y.card : ℤ) * row Z a.2
    else (Z.card : ℤ) * row Y a.2
  have hd : disc X Y Z = ∑ a ∈ X, G a := by
    rw [signedSum]
    apply sum_congr rfl
    rintro ⟨i, x⟩ _
    cases i <;> simp [G, phase, row, nsmul_eq_mul, ← mul_sum]
  have hg : (∑ a : V k, G a ^ 2) =
      (Z.card : ℤ) ^ 2 * (n k * nu Y) +
      (Y.card : ℤ) ^ 2 * (n k * nu Z) := by
    rw [splitSum]
    simp [half, G, mul_pow, ← mul_sum, (fourier Y).2, (fourier Z).2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, splitSum]
    simp [G, R, ← mul_sum]
  · rw [hd]
    calc
      _ ≤ (X.card : ℤ) * (∑ a : V k, G a ^ 2) := restricted X G
      _ = _ := by rw [hg]; ring
  · calc
      _ ≤ n k * (X.card : ℤ) *
          ((Z.card : ℤ) ^ 2 * (Y.card : ℤ) +
           (Y.card : ℤ) ^ 2 * (Z.card : ℤ)) := by
        apply mul_le_mul_of_nonneg_left
        · exact add_le_add
            (mul_le_mul_of_nonneg_left (nuSpec Y).2.1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (nuSpec Z).2.1 (sq_nonneg _))
        · unfold n
          positivity
      _ = _ := by unfold vol; ring

theorem equality (X Y Z : Finset (V k))
    (hY : Y.Nonempty) (hZ : Z.Nonempty) : Extremal X Y Z := by
  let a : ℤ := (half X false).card
  let b : ℤ := (half X true).card
  let y : ℤ := Y.card
  let z : ℤ := Z.card
  let r := R (half X false) Y
  let q := R (half X true) Z
  have hy : 0 < y := by dsimp only [y]; exact_mod_cast card_pos.mpr hY
  have hz : 0 < z := by dsimp only [z]; exact_mod_cast card_pos.mpr hZ
  have hx : (X.card : ℤ) = a + b := by
    simpa [a, b, nsmul_eq_mul] using splitSum X (fun _ => (1 : ℤ))
  have er : 0 ≤ n k * a * y - r ^ 2 :=
    sub_nonneg.mpr ((rectangle (half X false) Y).1.trans
      (rectangle (half X false) Y).2)
  have eq : 0 ≤ n k * b * z - q ^ 2 :=
    sub_nonneg.mpr ((rectangle (half X true) Z).1.trans
      (rectangle (half X true) Z).2)
  unfold Extremal
  rw [(box X Y Z).1, vol, hx]
  change (z * r + y * q) ^ 2 = n k * ((a + b) * y * z) * (y + z) ↔
    r ^ 2 = n k * a * y ∧ q ^ 2 = n k * b * z ∧ r = q
  have A := mul_nonneg (mul_pos (add_pos hy hz) hz).le er
  have B := mul_nonneg (mul_pos (add_pos hy hz) hy).le eq
  have C := mul_nonneg (mul_pos hy hz).le (sq_nonneg (r - q))
  have deficit :
      (y + z) * z * (n k * a * y - r ^ 2) +
      (y + z) * y * (n k * b * z - q ^ 2) + y * z * (r - q) ^ 2 =
      n k * ((a + b) * y * z) * (y + z) - (z * r + y * q) ^ 2 := by ring
  have split0 {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (h : u + v = 0) : u = 0 ∧ v = 0 := by
    constructor <;> linarith only [hu, hv, h]
  constructor
  · intro h
    obtain ⟨hab, hc⟩ := split0 (add_nonneg A B) C
      (deficit.trans (sub_eq_zero.mpr h.symm))
    obtain ⟨ha, hb⟩ := split0 A B hab
    have h1 := (mul_eq_zero.mp ha).resolve_left (mul_pos (add_pos hy hz) hz).ne'
    have h2 := (mul_eq_zero.mp hb).resolve_left (mul_pos (add_pos hy hz) hy).ne'
    have h3 := (mul_eq_zero.mp hc).resolve_left (mul_pos hy hz).ne'
    exact ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2).symm,
      sub_eq_zero.mp (sq_eq_zero_iff.mp h3)⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, sub_eq_zero.mpr h3] at deficit
    linarith only [deficit]

theorem optimal (k : ℕ) : Sharp k := by
  have hN : (Fintype.card (V k) : ℤ) = 2 * n k := by
    simp [V, U, n, Fintype.card_fun]
  constructor
  · intro X Y Z
    have h := (box X Y Z).2.1.trans (box X Y Z).2.2
    rw [hN]
    linarith only [h]
  · let p : V k := (false, fun _ => false)
    let T : Finset (V k) := {p}
    let X : Finset (V k) := univ
    have hp (a : V k) : phase a p p = 1 := by simp [phase, p, W, H, bitSign]
    have hv : vol X T T = 2 * n k := by simpa [vol, X, T] using hN
    have hd : disc X T T = 2 * n k := by
      calc
        _ = (Fintype.card (V k) : ℤ) := by
          rw [signedSum]
          simp [X, T, hp, nsmul_eq_mul]
        _ = _ := hN
    have he : edges X T T = 0 := by
      have h := hd
      unfold disc at h
      rw [hv] at h
      omega
    refine ⟨X, T, T, ?_, he, ?_⟩
    · rw [hv]
      unfold n
      positivity
    · rw [hd, hv, hN]
      simp only [T, card_singleton, Nat.cast_one]
      ring

theorem walsh_antipodal_box_discrepancy_and_extremal_equality (k : ℕ) :
    (∀ X Y Z : Finset (V k), BoxBound X Y Z ∧
      (Y.Nonempty → Z.Nonempty → Extremal X Y Z)) ∧ Sharp k :=
  ⟨fun X Y Z => ⟨box X Y Z, equality X Y Z⟩, optimal k⟩

-- The four columns are x, y, ax+by, cx+dy.
private lemma invBij {α : Type} (f g : α → α)
    (l : ∀ x, g (f x) = x) (r : ∀ x, f (g x) = x) :
    Function.Bijective f := by
  constructor
  · intro x y h
    exact (l x).symm.trans ((congrArg g h).trans (l y))
  · intro x
    exact ⟨g x, r x⟩

private lemma oa_iff (t : ℕ) (ht : 0 < t) : OA t ↔ Odd t := by
  letI : NeZero t := ⟨ht.ne'⟩
  constructor
  · rintro ⟨a, b, c, d, hab, hcd, hj⟩
    rcases Nat.even_or_odd t with ⟨m, hm⟩ | ho
    · let z : ZMod t := m
      have hz : z ≠ 0 := by
        intro h
        have hd : t ∣ m := (ZMod.natCast_eq_zero_iff m t).mp h
        have hl := Nat.le_of_dvd (show 0 < m by omega) hd
        omega
      have hz2 : z + z = 0 := by
        change (m : ZMod t) + m = 0
        rw [← Nat.cast_add, ← hm, ZMod.natCast_self]
      have fix (r : ZMod t) (hn : r * z ≠ 0) : r * z = z := by
        have hv : (r.val : ZMod t) = r := ZMod.natCast_zmod_val r
        rcases Nat.even_or_odd r.val with ⟨j, hj'⟩ | ⟨j, hj'⟩
        · rw [← hv, hj', Nat.cast_add, add_mul, ← mul_add, hz2, mul_zero] at hn
          exact (hn rfl).elim
        · rw [← hv, hj']
          push_cast
          calc
            _ = (j : ZMod t) * (z + z) + z := by ring
            _ = z := by rw [hz2, mul_zero, zero_add]
      have pair (r s : ZMod t) (h : Latin r s) : r * z + s * z = 0 := by
        have hr : r * z ≠ 0 := by
          intro he
          apply hz
          apply (h.2 0).1
          simp [he]
        have hs : s * z ≠ 0 := by
          intro he
          apply hz
          apply (h.1 0).1
          simp [he]
        rw [fix r hr, fix s hs, hz2]
      have hh : (z, z) = ((0 : ZMod t), 0) := by
        apply hj.1
        change (a * z + b * z, c * z + d * z) =
          (a * 0 + b * 0, c * 0 + d * 0)
        simp [pair a b hab, pair c d hcd]
      exact (hz (congrArg Prod.fst hh)).elim
    · exact ho
  · rintro ⟨m, hm⟩
    let r : ZMod t := (m : ZMod t) + 1
    have ht0 : ((2 * m + 1 : ℕ) : ZMod t) = 0 := by
      rw [← hm, ZMod.natCast_self]
    push_cast at ht0
    have hr : 2 * r = 1 := by
      calc
        _ = (2 * (m : ZMod t) + 1) + 1 := by unfold r; ring
        _ = 1 := by rw [ht0, zero_add]
    refine ⟨1, 1, 1, -1, ?_, ?_, ?_⟩
    · constructor
      · intro x
        apply invBij _ (fun y : ZMod t => y - x) <;> intro y <;> ring
      · intro y
        apply invBij _ (fun x : ZMod t => x - y) <;> intro x <;> ring
    · constructor
      · intro x
        apply invBij _ (fun y : ZMod t => x - y) <;> intro y <;> ring
      · intro y
        apply invBij _ (fun x : ZMod t => x + y) <;> intro x <;> ring
    · let g : ZMod t × ZMod t → ZMod t × ZMod t :=
        fun p => (r * (p.1 + p.2), r * (p.1 - p.2))
      apply invBij _ g
      all_goals
        rintro ⟨x, y⟩
        apply Prod.ext
        · dsimp only [g]
          linear_combination x * hr
        · dsimp only [g]
          linear_combination y * hr

theorem orthogonal_array_parity_obstruction :
    (∀ t : ℕ, 0 < t → (OA t ↔ Odd t)) ∧ OA 3 ∧ ¬ OA 4 := by
  refine ⟨oa_iff, (oa_iff 3 (by norm_num)).2 ⟨1, by norm_num⟩, ?_⟩
  intro h
  obtain ⟨m, hm⟩ := (oa_iff 4 (by norm_num)).1 h
  omega

-- Three copies of V have complete cross-edges on their false halves.
-- True-half vertices are ballast, adjacent to every fourth-part vertex.
theorem active_spec (S : Finset (V k)) (x : U k) :
    x ∈ active S ↔ ∀ b ∈ S, W x b = 1 := by
  simp [active, half, common, spoke]

theorem triangle_spec (S : Finset (V k)) (x y z : U k) :
    (x, y, z) ∈ triangles S ↔
    (false, x) ∈ common S ∧ (false, y) ∈ common S ∧
    (false, z) ∈ common S ∧ crossEdge (false, x) (false, y) ∧
    crossEdge (false, x) (false, z) ∧ crossEdge (false, y) (false, z) := by
  simp [triangles, active, half, crossEdge]

private lemma common_card (S : Finset (V k)) :
    ((common S).card : ℤ) = ((active S).card : ℤ) + n k := by
  have ht : half (common S) true = univ := by
    ext x
    simp [half, common, spoke]
  have h := splitSum (common S) (fun _ => (1 : ℤ))
  rw [ht] at h
  simpa [active, n, U, Fintype.card_fun, nsmul_eq_mul] using h

private lemma clique_count (k : ℕ) :
    64 * countK4 k = Fintype.card (V k) ^ 4 + 6 * Fintype.card (V k) ^ 3 := by
  let o : U k := fun _ => false
  have ho (x : U k) : H x o = 1 := by simp [H, o, bitSign]
  have hu : (Fintype.card (U k) : ℤ) = n k := by
    simp [U, n, Fintype.card_fun]
  have hN : (Fintype.card (V k) : ℤ) = 2 * n k := by
    simp [V, U, n, Fintype.card_fun]
  have degree (b : V k) :
      2 * ((active {b}).card : ℤ) = n k + ∑ x : U k, W x b := by
    have ha : active {b} = univ.filter fun x => W x b = 1 := by
      ext x
      simp [active_spec]
    calc
      _ = ∑ x : U k, if W x b = 1 then (2 : ℤ) else 0 := by
        rw [← sum_filter, ← ha]
        simp [nsmul_eq_mul, mul_comm]
      _ = ∑ x : U k, (1 + W x b) := by
        apply sum_congr rfl
        intro x _
        have hp : (W x b - 1) * (W x b + 1) = 0 := by
          linarith only [walshSq x b]
        rcases mul_eq_zero.mp hp with h | h
        · norm_num [sub_eq_zero.mp h]
        · have hn : W x b = -1 := by linarith only [h]
          norm_num [hn]
      _ = _ := by rw [sum_add_distrib]; simp [nsmul_eq_mul, hu]
  have eight (b : V k) :
      8 * ((triangles {b}).card : ℤ) = (n k + ∑ x : U k, W x b) ^ 3 := by
    rw [← degree]
    simp only [triangles, card_dotProduct, Nat.cast_mul]
    ring
  have fiber (u : U k) :
      8 * ((triangles {(false, u)}).card : ℤ) +
      8 * ((triangles {(true, u)}).card : ℤ) =
      2 * n k ^ 3 + (if u = o then 6 * n k ^ 3 else 0) := by
    have hc := gram u o
    simp only [ho, mul_one] at hc
    rw [eight, eight]
    simp only [W, Bool.false_eq_true, if_false, if_true, sum_neg_distrib,
      hc, eq_self]
    split <;> ring
  have h8 : 8 * (countK4 k : ℤ) =
      ∑ u : U k, (2 * n k ^ 3 + (if u = o then 6 * n k ^ 3 else 0)) := by
    unfold countK4
    rw [Nat.cast_sum, splitSum]
    simp only [half, mem_univ, filter_true, ← sum_add_distrib]
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    rw [mul_add]
    exact fiber u
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, hu,
    sum_ite_eq', if_pos (mem_univ o)] at h8
  have h : 64 * (countK4 k : ℤ) =
      (Fintype.card (V k) : ℤ) ^ 4 + 6 * (Fintype.card (V k) : ℤ) ^ 3 := by
    rw [hN]
    linarith only [h8]
  exact_mod_cast h

private lemma shrink (S : Finset (V k)) :
    (S.card : ℤ) * (active S).card ≤ n k := by
  have hr : R (active S) S = (S.card : ℤ) * (active S).card := by
    calc
      _ = ∑ _x ∈ active S, (S.card : ℤ) := by
        apply sum_congr rfl
        intro x hx
        unfold row
        calc
          _ = ∑ _b ∈ S, (1 : ℤ) :=
            sum_congr rfl (fun b hb => (active_spec S x).mp hx b hb)
          _ = _ := by simp
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have h := (rectangle (active S) S).1.trans (rectangle (active S) S).2
  rw [hr] at h
  apply le_of_not_gt
  intro bad
  have hn : 0 < n k := by unfold n; positivity
  linarith only [h, mul_lt_mul_of_pos_right bad (hn.trans bad)]

theorem ballast_dense_K4_vs_common_neighborhood_collapse (k : ℕ) :
    (64 * countK4 k =
       Fintype.card (V k) ^ 4 + 6 * Fintype.card (V k) ^ 3 ∧
     Fintype.card (V k) ^ 4 ≤ 64 * countK4 k) ∧
    ∀ S : Finset (V k),
      (S.card : ℤ) * (active S).card ≤ n k ∧
      ballastGamma S ≤ 1 / ((S.card : ℝ) + 1) ^ 3 := by
  refine ⟨⟨clique_count k, ?_⟩, ?_⟩
  · rw [clique_count]
    exact Nat.le_add_right _ _
  intro S
  refine ⟨shrink S, ?_⟩
  have hs : (S.card : ℝ) * (active S).card ≤ (n k : ℝ) := by
    exact_mod_cast shrink S
  have hc : ((common S).card : ℝ) = ((active S).card : ℝ) + (n k : ℝ) := by
    exact_mod_cast common_card S
  have hn : 0 < (n k : ℝ) := by unfold n; positivity
  have hp : 0 < ((common S).card : ℝ) := by rw [hc]; positivity
  unfold ballastGamma
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simp only [triangles, card_dotProduct, Nat.cast_mul]
  calc
    _ = (((active S).card : ℝ) * ((S.card : ℝ) + 1)) ^ 3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hs, hc]) 3

-- Each transition inserts exactly one fresh fourth-part vertex.
theorem picks_iff (t : ℕ) (S : Finset (V k)) :
    Picks k t S ↔ S.card = t := by
  constructor
  · intro h
    induction h with
    | start => rfl
    | step _ fresh ih => rw [card_insert_of_notMem fresh, ih]
  · intro h
    subst t
    induction S using Finset.induction_on with
    | empty => exact .start
    | @insert b S hb ih =>
      rw [card_insert_of_notMem hb]
      exact .step ih hb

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
  constructor
  · intro t S run
    have ht := (picks_iff t S).mp run
    refine ⟨ht, ?_⟩
    intro γ hγ keep
    have h := keep.trans
      ((ballast_dense_K4_vs_common_neighborhood_collapse k).2 S).2
    rw [ht] at h
    have hp : 0 < ((t : ℝ) + 1) ^ 3 := by positivity
    rw [le_div_iff₀ hp] at h
    rw [le_div_iff₀ hγ]
    linarith only [h]
  intro X Y Z
  have hb := (box X Y Z).2.1.trans (box X Y Z).2.2
  have hv : 0 ≤ vol X Y Z := by
    unfold vol
    positivity
  constructor
  · intro hm
    have hd : disc X Y Z ^ 2 = vol X Y Z ^ 2 := by
      unfold disc
      rcases hm with he | he
      · rw [he]
        simp
      · rw [he]
        ring
    rw [hd] at hb
    have hprod : vol X Y Z ≤ n k * ((Y.card : ℤ) + Z.card) := by
      rcases hv.eq_or_lt with hzero | hpos
      · rw [← hzero]
        unfold n
        positivity
      · apply le_of_not_gt
        intro hbad
        have hmul := mul_lt_mul_of_pos_right hbad hpos
        linarith only [hb, hmul]
    refine ⟨hprod, ?_⟩
    intro t hx hy hz
    have hN : 2 ^ (k + 1) = Fintype.card (V k) := by
      simp [V, U, Fintype.card_fun, pow_succ, Nat.mul_comm]
    refine ⟨?_, hN⟩
    by_cases ht : t = 0
    · simp [ht]
    have htpos : 0 < (t : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero ht
    unfold vol at hprod
    rw [hx, hy, hz] at hprod
    have hs : (t : ℤ) ^ 2 ≤ 2 * n k := by
      apply le_of_not_gt
      intro hbad
      have hmul := mul_lt_mul_of_pos_right hbad htpos
      linarith only [hprod, hmul]
    have hs' : t ^ 2 ≤ 2 * 2 ^ k := by
      unfold n at hs
      exact_mod_cast hs
    exact hs'.trans_eq (by ring)
  · intro ε hε hedge
    have hvR : 0 ≤ (vol X Y Z : ℝ) := by
      exact_mod_cast hv
    have hbR :
        (disc X Y Z : ℝ) ^ 2 ≤
          (n k : ℝ) * (vol X Y Z : ℝ) *
            ((Y.card : ℝ) + Z.card) := by
      exact_mod_cast hb
    have hdR : (disc X Y Z : ℝ) =
        (vol X Y Z : ℝ) - 2 * (edges X Y Z : ℝ) := by
      unfold disc
      push_cast
      ring
    have hlow : 2 * ε * (vol X Y Z : ℝ) ≤ -(disc X Y Z : ℝ) := by
      linarith only [hedge, hdR]
    have hnonneg : 0 ≤ 2 * ε * (vol X Y Z : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hε.le) hvR
    have hsq :
        (2 * ε * (vol X Y Z : ℝ)) ^ 2 ≤ (disc X Y Z : ℝ) ^ 2 := by
      calc
        _ ≤ (-(disc X Y Z : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hnonneg hlow 2
        _ = _ := by ring
    rcases hvR.eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      have hn : 0 ≤ (n k : ℝ) := by
        unfold n
        positivity
      exact mul_nonneg hn (by positivity)
    · apply le_of_not_gt
      intro hbad
      have hmul := mul_lt_mul_of_pos_right hbad hpos
      linarith only [hmul, hsq, hbR]

end

end FwzK4WalshCocycleBarrier
