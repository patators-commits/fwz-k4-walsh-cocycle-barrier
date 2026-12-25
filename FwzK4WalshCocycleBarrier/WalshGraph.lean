module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace WalshK4Barrier
open Finset
set_option maxHeartbeats 1600000

abbrev U (k : ℕ) := Fin k → Bool
abbrev V (k : ℕ) := Bool × U k
variable {k : ℕ}
def zeroVec : U k := fun _ => false
def xorVec (x y : U k) : U k := fun i => xor (x i) (y i)
def singleVec (i : Fin k) : U k := fun j => decide (j = i)
def dotNat (x y : U k) : ℕ := ∑ i, if x i && y i then 1 else 0
def dot (x y : U k) := decide (dotNat x y % 2 = 1)
def sign (b : Bool) : ℤ := if b then -1 else 1
def chi (x y : U k) := sign (dot x y)

lemma card_U (k : ℕ) : Fintype.card (U k) = 2 ^ k := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
lemma card_V (k : ℕ) : Fintype.card (V k) = 2 * 2 ^ k := by
  rw [Fintype.card_prod, Fintype.card_bool, card_U]
lemma cancel (a x : U k) : xorVec a (xorVec a x) = x := by
  funext i
  simp only [xorVec]
  cases a i <;> cases x i <;> rfl
lemma xx (x : U k) : xorVec x x = zeroVec := by
  funext i
  simp only [xorVec, zeroVec]
  cases x i <;> rfl
lemma xe (x y : U k) : xorVec x y = zeroVec ↔ x = y := by
  constructor
  · intro h
    have e := cancel x y
    rw [h] at e
    rw [← e]
    funext i
    simp [xorVec, zeroVec]
  · rintro rfl
    exact xx x
lemma dc (x y : U k) : dot x y = dot y x := by
  unfold dot dotNat
  simp_rw [Bool.and_comm (x _) (y _)]
lemma dx (x y z : U k) :
    dot (xorVec x y) z = xor (dot x z) (dot y z) := by
  have h : dotNat (xorVec x y) z +
      2 * (∑ i, if x i && y i && z i then 1 else 0) =
      dotNat x z + dotNat y z := by
    unfold dotNat
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have aux : ∀ a b c : Bool,
        (if xor a b && c then (1 : ℕ) else 0) + 2 * (if a && b && c then 1 else 0) =
        (if a && c then 1 else 0) + (if b && c then 1 else 0) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    exact aux (x i) (y i) (z i)
  unfold dot
  by_cases a : dotNat x z % 2 = 1 <;> by_cases b : dotNat y z % 2 = 1
  · have c : dotNat (xorVec x y) z % 2 ≠ 1 := by omega
    simp [a,b,c]
  · have c : dotNat (xorVec x y) z % 2 = 1 := by omega
    simp [a,b,c]
  · have c : dotNat (xorVec x y) z % 2 = 1 := by omega
    simp [a,b,c]
  · have c : dotNat (xorVec x y) z % 2 ≠ 1 := by omega
    simp [a,b,c]
lemma dr (x y z : U k) :
    dot x (xorVec y z) = xor (dot x y) (dot x z) := by
  rw [dc, dx, dc y x, dc z x]
lemma cc (x y : U k) : chi x y = chi y x := by
  unfold chi
  rw [dc]
lemma cx (x y z : U k) :
    chi x (xorVec y z) = chi x y * chi x z := by
  unfold chi
  rw [dr]
  cases dot x y <;> cases dot x z <;> rfl
lemma cz (x : U k) : chi zeroVec x = 1 := by
  simp [chi, sign, dot, dotNat, zeroVec]
lemma cone (x y : U k) : chi x y = 1 ↔ dot x y = false := by
  unfold chi sign
  cases dot x y <;> decide

def IsSubspace (H : Finset (U k)) : Prop :=
  zeroVec ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, xorVec x y ∈ H
def perp (H : Finset (U k)) : Finset (U k) :=
  univ.filter fun x => ∀ y ∈ H, dot x y = false
lemma mp (x : U k) (H : Finset (U k)) :
    x ∈ perp H ↔ ∀ y ∈ H, dot x y = false := by simp [perp]
lemma isSubspace_perp (H : Finset (U k)) : IsSubspace (perp H) := by
  refine ⟨(mp _ _).2 fun y _ => (cone _ _).1 (cz y), ?_⟩
  intro x hx y hy
  apply (mp _ _).2
  intro z hz
  rw [dx, (mp _ _).1 hx z hz, (mp _ _).1 hy z hz]
  <;> rfl
lemma double (H : Finset (U k)) : H ⊆ perp (perp H) := by
  intro x hx
  apply (mp _ _).2
  intro y hy
  rw [dc]
  exact (mp _ _).1 hy x hx

def row (H : Finset (U k)) (x : U k) := ∑ y ∈ H, chi x y
lemma row_sub {H : Finset (U k)} (h : IsSubspace H) (x : U k) :
    row H x = if x ∈ perp H then (H.card : ℤ) else 0 := by
  unfold row
  split
  next hx =>
    rw [sum_congr rfl (fun y hy => (cone x y).2 ((mp _ _).1 hx y hy))]
    simp
  next hx =>
    rw [mp] at hx
    simp only [not_forall] at hx
    obtain ⟨a,ha,hn⟩ := hx
    have neg : chi x a = -1 := by
      unfold chi sign
      cases e : dot x a
      · exact False.elim (hn e)
      · rfl
    have e : (∑ y ∈ H, chi x (xorVec a y)) = ∑ y ∈ H, chi x y := by
      refine sum_bij (fun y _ => xorVec a y) (fun y hy => h.2 a ha y hy)
        ?_ (fun y hy => ⟨xorVec a y,h.2 a ha y hy,cancel a y⟩) (fun _ _ => rfl)
      intro y _ z _ he
      exact (cancel a y).symm.trans ((congrArg (xorVec a) he).trans (cancel a z))
    simp only [cx, neg, neg_one_mul, sum_neg_distrib] at e
    omega
lemma total (x : U k) :
    (∑ y, chi x y) = if x = zeroVec then (2 ^ k : ℤ) else 0 := by
  have hu : IsSubspace (univ : Finset (U k)) :=
    ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  have he : x ∈ perp univ ↔ x = zeroVec := by
    constructor
    · intro h
      funext i
      have hi := (mp _ _).1 h (singleVec i) (mem_univ _)
      have e : dotNat x (singleVec i) = if x i then 1 else 0 := by
        unfold dotNat
        rw [sum_eq_single i]
        · simp [singleVec]
        · intro j _ hj
          simp [singleVec,hj]
        · simp
      unfold dot at hi
      rw [e] at hi
      change x i = false
      cases hxi : x i <;> simp [hxi] at hi ⊢
    · rintro rfl
      exact (isSubspace_perp _).1
  change row univ x = _
  rw [row_sub hu]
  simp [he]
lemma dual {H : Finset (U k)} (h : IsSubspace H) :
    H.card * (perp H).card = 2 ^ k := by
  have e : (∑ x, row H x) = (2 ^ k : ℤ) := by
    unfold row
    rw [sum_comm, sum_eq_single zeroVec]
    · simp_rw [cc _ zeroVec, cz]
      simp
    · intro y _ hy
      simp_rw [cc _ y, total]
      exact if_neg hy
    · exact fun hn => False.elim (hn h.1)
  simp_rw [row_sub h] at e
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at e
  rw [Nat.mul_comm]
  exact_mod_cast e

lemma orth (x y : U k) :
    (∑ z, chi z x * chi z y) = if x = y then (2 ^ k : ℤ) else 0 := by
  simp_rw [← cx, cc _ (xorVec x y), total, xe]
lemma energy (B : Finset (U k)) :
    (∑ x, row B x ^ 2) = (B.card : ℤ) * 2 ^ k := by
  unfold row
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ c ∈ B, ∑ b ∈ B, ∑ x, chi x b * chi x c :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ _c ∈ B, (2 ^ k : ℤ) := by
      refine sum_congr rfl fun c hc => ?_
      simp_rw [orth]
      simp [hc]
    _ = _ := by simp

def walshBoxSum (A B : Finset (U k)) := ∑ a ∈ A, row B a
lemma certificate (A B : Finset (U k)) :
    (∑ x, ((A.card : ℤ) * row B x -
      (if x ∈ A then walshBoxSum A B else 0)) ^ 2) =
      (A.card : ℤ) * ((A.card : ℤ) * B.card * 2 ^ k - walshBoxSum A B ^ 2) := by
  let r := walshBoxSum A B
  have e (x : U k) :
      ((A.card : ℤ) * row B x - (if x ∈ A then r else 0)) ^ 2 =
      (A.card : ℤ)^2 * row B x ^ 2 -
      (if x ∈ A then 2 * (A.card : ℤ) * r * row B x else 0) +
      (if x ∈ A then r^2 else 0) := by
    split <;> ring
  change (∑ x, ((A.card : ℤ) * row B x - (if x ∈ A then r else 0)) ^ 2) = _
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, energy, ← sum_filter,
    filter_mem_eq_inter, univ_inter, ← mul_sum, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  unfold r walshBoxSum
  ring

theorem walsh_box_discrepancy_le (A B : Finset (U k)) :
    walshBoxSum A B ^ 2 ≤ (A.card : ℤ) * B.card * 2 ^ k := by
  by_cases h : A.Nonempty
  · have ha : (0 : ℤ) < A.card := by exact_mod_cast card_pos.mpr h
    have e := certificate A B
    have hn : 0 ≤ (A.card : ℤ) * ((A.card : ℤ) * B.card * 2 ^ k - walshBoxSum A B ^ 2) :=
      e ▸ sum_nonneg (fun _ _ => sq_nonneg _)
    by_contra hc
    exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg ha (sub_neg.mpr (lt_of_not_ge hc)))
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [walshBoxSum]

lemma maxrow (B : Finset (U k)) (x : U k) :
    row B x = (B.card : ℤ) ↔ x ∈ perp B := by
  rw [mp]
  constructor
  · intro he
    have hz : (∑ y ∈ B, (1 - chi x y)) = 0 := by
      rw [sum_sub_distrib]
      unfold row at he
      simp [he]
    have hn (y : U k) (_ : y ∈ B) : 0 ≤ 1 - chi x y := by
      unfold chi sign
      cases dot x y <;> decide
    intro y hy
    exact (cone _ _).1 (by linarith [(sum_eq_zero_iff_of_nonneg hn).1 hz y hy])
  · intro h
    unfold row
    rw [sum_congr rfl (fun y hy => (cone x y).2 (h y hy))]
    simp

lemma saturated {A B : Finset (U k)} (ha : A.Nonempty) (hb : B.Nonempty)
    (e : walshBoxSum A B ^ 2 = (A.card : ℤ) * B.card * 2 ^ k) : A = perp B := by
  have pa : (0 : ℤ) < A.card := by exact_mod_cast card_pos.mpr ha
  have pb : (0 : ℤ) < B.card := by exact_mod_cast card_pos.mpr hb
  have h := certificate A B
  rw [e, sub_self, mul_zero] at h
  have f (x : U k) : (A.card : ℤ) * row B x =
      if x ∈ A then walshBoxSum A B else 0 := by
    have q := (sum_eq_zero_iff_of_nonneg (fun x _ =>
      sq_nonneg ((A.card : ℤ) * row B x -
        (if x ∈ A then walshBoxSum A B else 0)))).1 h x (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp q)
  have z := f zeroVec
  rw [(maxrow B _).2 (isSubspace_perp B).1] at z
  have p := mul_pos pa pb
  have r : walshBoxSum A B = (A.card : ℤ) * B.card := by
    split at z <;> linarith
  ext x
  rw [← maxrow]
  have q := f x
  rw [r] at q
  by_cases hx : x ∈ A
  · rw [if_pos hx] at q
    exact iff_of_true hx (mul_left_cancel₀ pa.ne' q)
  · rw [if_neg hx] at q
    exact iff_of_false hx (fun he => by rw [he] at q; linarith)

theorem walsh_box_extremizer_iff {A B : Finset (U k)}
    (ha : A.Nonempty) (hb : B.Nonempty) :
    walshBoxSum A B ^ 2 = (A.card : ℤ) * B.card * 2 ^ k ↔
      IsSubspace A ∧ B = perp A := by
  constructor
  · intro e
    have s : walshBoxSum B A = walshBoxSum A B := by
      unfold walshBoxSum row
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => cc _ _
    exact ⟨by rw [saturated ha hb e]; exact isSubspace_perp _,
      saturated hb ha (by rw [s,e,mul_comm (A.card : ℤ)])⟩
  · rintro ⟨h,rfl⟩
    have q : walshBoxSum A (perp A) = (A.card : ℤ) * (perp A).card := by
      unfold walshBoxSum
      rw [sum_congr rfl (fun x hx => (maxrow _ _).2 (double A hx))]
      simp
    have d : (A.card : ℤ) * (perp A).card = 2 ^ k := by exact_mod_cast dual h
    rw [q,d,sq]

def antipode (v : V k) : V k := (!v.1, v.2)
def IsAntipodallyPure (X : Finset (V k)) : Prop := ∀ v ∈ X, antipode v ∉ X
def signedInd (X : Finset (V k)) (u : U k) : ℤ :=
  (if (false, u) ∈ X then 1 else 0) - (if (true, u) ∈ X then 1 else 0)

lemma signedInd_cases (X : Finset (V k)) (u : U k) :
    signedInd X u = 0 ∨ signedInd X u = 1 ∨ signedInd X u = -1 := by
  unfold signedInd
  by_cases h1 : (false, u) ∈ X <;> by_cases h2 : (true, u) ∈ X <;> simp [h1, h2]

lemma signedInd_sq_le_one (X : Finset (V k)) (u : U k) :
    signedInd X u ^ 2 ≤ 1 := by
  rcases signedInd_cases X u with h | h | h <;> simp [h]

lemma chi_cases (x y : U k) : chi x y = 1 ∨ chi x y = -1 := by
  unfold chi sign
  cases dot x y <;> simp

lemma sum_signedInd (X : Finset (V k)) (f : U k → ℤ) :
    (∑ x ∈ X, sign x.1 * f x.2) = ∑ u : U k, signedInd X u * f u := by
  have h1 : (∑ x ∈ X, sign x.1 * f x.2) =
      ∑ x : V k, if x ∈ X then sign x.1 * f x.2 else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h1, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool]
  simp only [signedInd, sign]
  by_cases h1 : (false, u) ∈ X <;> by_cases h2 : (true, u) ∈ X <;> simp [h1, h2]

lemma card_sub_sum_signedInd_sq (X : Finset (V k)) :
    (X.card : ℤ) - (∑ u : U k, signedInd X u ^ 2) =
      ∑ u : U k, if (false, u) ∈ X ∧ (true, u) ∈ X then (2 : ℤ) else 0 := by
  have hc : (X.card : ℤ) = ∑ x : V k, if x ∈ X then (1 : ℤ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [hc, Fintype.sum_prod_type, sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_bool]
  unfold signedInd
  by_cases h1 : (false, u) ∈ X <;> by_cases h2 : (true, u) ∈ X <;> simp [h1, h2]

lemma sum_signedInd_sq_le (X : Finset (V k)) :
    (∑ u : U k, signedInd X u ^ 2) ≤ (X.card : ℤ) := by
  have h := card_sub_sum_signedInd_sq X
  have hn : 0 ≤ ∑ u : U k, if (false, u) ∈ X ∧ (true, u) ∈ X then (2 : ℤ) else 0 :=
    sum_nonneg fun _ _ => by split <;> linarith
  linarith

lemma sum_signedInd_sq_eq_iff (X : Finset (V k)) :
    (∑ u : U k, signedInd X u ^ 2) = (X.card : ℤ) ↔ IsAntipodallyPure X := by
  have h := card_sub_sum_signedInd_sq X
  have hn : ∀ u ∈ (univ : Finset (U k)),
      (0 : ℤ) ≤ if (false, u) ∈ X ∧ (true, u) ∈ X then 2 else 0 :=
    fun _ _ => by split <;> linarith
  constructor
  · intro he
    have hz : (∑ u : U k, if (false, u) ∈ X ∧ (true, u) ∈ X then (2 : ℤ) else 0) = 0 := by
      linarith
    rintro ⟨b, u⟩ hv ha
    have hu := (sum_eq_zero_iff_of_nonneg hn).1 hz u (mem_univ _)
    cases b
    · have h2 : (true, u) ∈ X := by simpa [antipode] using ha
      simp [hv, h2] at hu
    · have h2 : (false, u) ∈ X := by simpa [antipode] using ha
      simp [h2, hv] at hu
  · intro hp
    have hz : (∑ u : U k, if (false, u) ∈ X ∧ (true, u) ∈ X then (2 : ℤ) else 0) = 0 := by
      refine sum_eq_zero fun u _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hp (false, u) h1 h2
    linarith

def disc (X Y Z : Finset (V k)) : ℤ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
    sign x.1 * sign y.1 * sign z.1 * chi x.2 y.2 * chi y.2 z.2 * chi z.2 x.2

def walshPairRow (Y Z : Finset (V k)) (u : U k) : ℤ :=
  ∑ y ∈ Y, ∑ z ∈ Z, sign y.1 * sign z.1 * chi y.2 z.2 * chi u (xorVec y.2 z.2)

def convFiber (Y Z : Finset (V k)) (d : U k) : ℤ :=
  ∑ v : U k, signedInd Y v * signedInd Z (xorVec v d) * chi v (xorVec v d)

lemma disc_cycle (X Y Z : Finset (V k)) : disc X Y Z = disc Y Z X := by
  unfold disc
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring

lemma disc_eq_sum_walshPairRow (X Y Z : Finset (V k)) :
    disc X Y Z = ∑ u : U k, signedInd X u * walshPairRow Y Z u := by
  rw [← sum_signedInd]
  unfold disc walshPairRow
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [cx x.2 y.2 z.2, cc z.2 x.2]
  ring

lemma walshPairRow_eq_sum_convFiber (Y Z : Finset (V k)) (u : U k) :
    walshPairRow Y Z u = ∑ d : U k, convFiber Y Z d * chi u d := by
  have h1 : walshPairRow Y Z u =
      ∑ v : U k, signedInd Y v * (∑ z ∈ Z, sign z.1 * (chi v z.2 * chi u (xorVec v z.2))) := by
    rw [← sum_signedInd]
    unfold walshPairRow
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => by ring
  rw [h1]
  have h2 (v : U k) :
      (∑ z ∈ Z, sign z.1 * (chi v z.2 * chi u (xorVec v z.2))) =
      ∑ d : U k, signedInd Z (xorVec v d) * chi v (xorVec v d) * chi u d := by
    rw [sum_signedInd Z (fun w => chi v w * chi u (xorVec v w))]
    refine sum_bij (fun w _ => xorVec v w) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro a _ b _ he
      exact (cancel v a).symm.trans ((congrArg (xorVec v) he).trans (cancel v b))
    · intro d _
      exact ⟨xorVec v d, mem_univ _, cancel v d⟩
    · intro w _
      rw [cancel v w]
      ring
  simp_rw [h2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  unfold convFiber
  rw [sum_mul]
  refine sum_congr rfl fun v _ => by ring

lemma walshPairRow_energy (Y Z : Finset (V k)) :
    (∑ u : U k, walshPairRow Y Z u ^ 2) = (2 ^ k : ℤ) * ∑ d : U k, convFiber Y Z d ^ 2 := by
  simp_rw [walshPairRow_eq_sum_convFiber, sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ d : U k, ∑ d' : U k,
          convFiber Y Z d * convFiber Y Z d' * (∑ u : U k, chi u d * chi u d') := by
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun d' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u _ => by ring
    _ = ∑ d : U k, convFiber Y Z d * convFiber Y Z d * (2 ^ k : ℤ) := by
      refine sum_congr rfl fun d _ => ?_
      simp_rw [orth]
      rw [sum_eq_single d]
      · simp
      · intro d' _ hd'
        simp [Ne.symm hd']
      · simp
    _ = _ := by
      refine sum_congr rfl fun d _ => by ring

lemma convFiber_bound (Y Z : Finset (V k)) (d : U k) :
    convFiber Y Z d ^ 2 ≤
      (∑ v : U k, signedInd Y v ^ 2 * signedInd Z (xorVec v d) ^ 2) ^ 2 := by
  let M : ℤ := ∑ v : U k, signedInd Y v ^ 2 * signedInd Z (xorVec v d) ^ 2
  have hle : convFiber Y Z d ≤ M := by
    refine sum_le_sum fun v _ => ?_
    rcases signedInd_cases Y v with ha | ha | ha <;>
      rcases signedInd_cases Z (xorVec v d) with hb | hb | hb <;>
      rcases chi_cases v (xorVec v d) with hc | hc <;>
      simp [ha, hb, hc]
  have hge : -M ≤ convFiber Y Z d := by
    rw [show -M = ∑ v : U k, -(signedInd Y v ^ 2 * signedInd Z (xorVec v d) ^ 2) by
      simp [M, sum_neg_distrib]]
    refine sum_le_sum fun v _ => ?_
    rcases signedInd_cases Y v with ha | ha | ha <;>
      rcases signedInd_cases Z (xorVec v d) with hb | hb | hb <;>
      rcases chi_cases v (xorVec v d) with hc | hc <;>
      simp [ha, hb, hc]
  have hdiff : M ^ 2 - convFiber Y Z d ^ 2 = (M - convFiber Y Z d) * (M + convFiber Y Z d) := by
    ring
  have hnn : 0 ≤ (M - convFiber Y Z d) * (M + convFiber Y Z d) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma sum_convFiber_sq_le_energy (Y Z : Finset (V k)) :
    (∑ d : U k, convFiber Y Z d ^ 2) ≤
      (∑ v : U k, signedInd Y v ^ 2) * (∑ w : U k, signedInd Z w ^ 2) *
        min (∑ v : U k, signedInd Y v ^ 2) (∑ w : U k, signedInd Z w ^ 2) := by
  let EY : ℤ := ∑ v : U k, signedInd Y v ^ 2
  let EZ : ℤ := ∑ w : U k, signedInd Z w ^ 2
  let M (d : U k) : ℤ := ∑ v : U k, signedInd Y v ^ 2 * signedInd Z (xorVec v d) ^ 2
  have hM0 (d : U k) : 0 ≤ M d := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hMY (d : U k) : M d ≤ EY := by
    refine sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (signedInd_sq_le_one Z (xorVec v d)) (sq_nonneg (signedInd Y v))
    linarith
  have hMZ (d : U k) : M d ≤ EZ := by
    have hle : M d ≤ ∑ v : U k, signedInd Z (xorVec v d) ^ 2 := by
      refine sum_le_sum fun v _ => ?_
      have h := mul_le_mul_of_nonneg_right (signedInd_sq_le_one Y v) (sq_nonneg (signedInd Z (xorVec v d)))
      linarith
    have heq : (∑ v : U k, signedInd Z (xorVec v d) ^ 2) = EZ := by
      refine sum_bij (fun v _ => xorVec v d) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ he
        have ha : xorVec (xorVec a d) d = a := by
          funext i; simp only [xorVec]; cases a i <;> cases d i <;> rfl
        have hb : xorVec (xorVec b d) d = b := by
          funext i; simp only [xorVec]; cases b i <;> cases d i <;> rfl
        exact ha.symm.trans ((congrArg (fun x => xorVec x d) he).trans hb)
      · intro w _
        refine ⟨xorVec w d, mem_univ _, ?_⟩
        funext i; simp only [xorVec]; cases w i <;> cases d i <;> rfl
    linarith
  have hMmin (d : U k) : M d ≤ min EY EZ := le_min (hMY d) (hMZ d)
  have hsumM : (∑ d : U k, M d) = EY * EZ := by
    unfold M
    rw [sum_comm]
    calc
      _ = ∑ v : U k, signedInd Y v ^ 2 * (∑ d : U k, signedInd Z (xorVec v d) ^ 2) :=
        sum_congr rfl fun v _ => (mul_sum _ _ _).symm
      _ = ∑ v : U k, signedInd Y v ^ 2 * EZ := by
        refine sum_congr rfl fun v _ => congrArg _ ?_
        refine sum_bij (fun d _ => xorVec v d) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a _ b _ he
          exact (cancel v a).symm.trans ((congrArg (xorVec v) he).trans (cancel v b))
        · intro w _
          exact ⟨xorVec v w, mem_univ _, cancel v w⟩
      _ = EY * EZ := by rw [← sum_mul]
  calc
    (∑ d : U k, convFiber Y Z d ^ 2)
      ≤ ∑ d : U k, M d ^ 2 := sum_le_sum fun d _ => convFiber_bound Y Z d
    _ ≤ ∑ d : U k, M d * min EY EZ := by
        refine sum_le_sum fun d _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hMmin d) (hM0 d)
    _ = (∑ d : U k, M d) * min EY EZ := (sum_mul _ _ _).symm
    _ = EY * EZ * min EY EZ := by rw [hsumM]

lemma disc_certificate (X Y Z : Finset (V k)) :
    (∑ u : U k, ((∑ v : U k, signedInd X v ^ 2) * walshPairRow Y Z u -
      disc X Y Z * signedInd X u) ^ 2) =
    (∑ v : U k, signedInd X v ^ 2) *
      ((∑ v : U k, signedInd X v ^ 2) * (∑ u : U k, walshPairRow Y Z u ^ 2) -
        disc X Y Z ^ 2) := by
  let EX : ℤ := ∑ v : U k, signedInd X v ^ 2
  let S : ℤ := disc X Y Z
  have h (u : U k) :
      (EX * walshPairRow Y Z u - S * signedInd X u) ^ 2 =
      EX ^ 2 * walshPairRow Y Z u ^ 2 -
      2 * EX * S * (signedInd X u * walshPairRow Y Z u) +
      S ^ 2 * signedInd X u ^ 2 := by ring
  change (∑ u : U k, (EX * walshPairRow Y Z u - S * signedInd X u) ^ 2) = _
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← disc_eq_sum_walshPairRow]
  change EX ^ 2 * (∑ u : U k, walshPairRow Y Z u ^ 2) - 2 * EX * S * S + S ^ 2 * EX =
    EX * (EX * (∑ u : U k, walshPairRow Y Z u ^ 2) - S ^ 2)
  ring

lemma disc_sq_le_energy (X Y Z : Finset (V k)) :
    disc X Y Z ^ 2 ≤
      (∑ u : U k, signedInd X u ^ 2) * (∑ u : U k, walshPairRow Y Z u ^ 2) := by
  let EX : ℤ := ∑ v : U k, signedInd X v ^ 2
  by_cases h0 : EX = 0
  · have hz : ∀ u : U k, signedInd X u = 0 := fun u =>
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 u (mem_univ _))
    have hd : disc X Y Z = 0 := by
      rw [disc_eq_sum_walshPairRow]
      exact sum_eq_zero fun u _ => by rw [hz u, zero_mul]
    rw [hd, show (∑ u : U k, signedInd X u ^ 2) = 0 from h0]
    simp
  · have hpos : 0 < EX := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
    have hcert := disc_certificate X Y Z
    have hnn : 0 ≤ EX * (EX * (∑ u : U k, walshPairRow Y Z u ^ 2) - disc X Y Z ^ 2) :=
      hcert ▸ sum_nonneg fun _ _ => sq_nonneg _
    by_contra hc
    exact (not_lt_of_ge hnn) (mul_neg_of_pos_of_neg hpos (sub_neg.mpr (lt_of_not_ge hc)))

theorem disc_discrepancy_le_yz (X Y Z : Finset (V k)) :
    disc X Y Z ^ 2 ≤
      (X.card : ℤ) * Y.card * Z.card * min (Y.card : ℤ) (Z.card : ℤ) * 2 ^ k := by
  let EX : ℤ := ∑ u : U k, signedInd X u ^ 2
  let EY : ℤ := ∑ u : U k, signedInd Y u ^ 2
  let EZ : ℤ := ∑ u : U k, signedInd Z u ^ 2
  have hEX : EX ≤ X.card := sum_signedInd_sq_le X
  have hEY : EY ≤ Y.card := sum_signedInd_sq_le Y
  have hEZ : EZ ≤ Z.card := sum_signedInd_sq_le Z
  have hEY0 : 0 ≤ EY := sum_nonneg fun _ _ => sq_nonneg _
  have hEZ0 : 0 ≤ EZ := sum_nonneg fun _ _ => sq_nonneg _
  have h2k : (0 : ℤ) ≤ 2 ^ k := by positivity
  have hmin : min EY EZ ≤ min (Y.card : ℤ) (Z.card : ℤ) :=
    le_min (le_trans (min_le_left _ _) hEY) (le_trans (min_le_right _ _) hEZ)
  have hmin0 : 0 ≤ min EY EZ := le_min hEY0 hEZ0
  have hprod1 : EY * EZ ≤ (Y.card : ℤ) * Z.card :=
    mul_le_mul hEY hEZ hEZ0 (Nat.cast_nonneg _)
  have hprod2 : EY * EZ * min EY EZ ≤ (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ) :=
    mul_le_mul hprod1 hmin hmin0 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hconv : (∑ d : U k, convFiber Y Z d ^ 2) ≤
      (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ) :=
    le_trans (sum_convFiber_sq_le_energy Y Z) hprod2
  have hrow : (∑ u : U k, walshPairRow Y Z u ^ 2) ≤
      (2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ)) := by
    rw [walshPairRow_energy]
    exact mul_le_mul_of_nonneg_left hconv h2k
  have hrow0 : 0 ≤ ∑ u : U k, walshPairRow Y Z u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    disc X Y Z ^ 2
      ≤ EX * (∑ u : U k, walshPairRow Y Z u ^ 2) := disc_sq_le_energy X Y Z
    _ ≤ (X.card : ℤ) * ((2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ))) :=
        mul_le_mul hEX hrow hrow0 (Nat.cast_nonneg _)
    _ = (X.card : ℤ) * Y.card * Z.card * min (Y.card : ℤ) (Z.card : ℤ) * 2 ^ k := by ring

theorem disc_discrepancy_le (X Y Z : Finset (V k)) :
    disc X Y Z ^ 2 ≤
      (X.card : ℤ) * Y.card * Z.card *
        min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k := by
  have h1 := disc_discrepancy_le_yz X Y Z
  have h2 := disc_discrepancy_le_yz Y Z X
  rw [← disc_cycle X Y Z] at h2
  by_cases hxy : (X.card : ℤ) ≤ min (Y.card : ℤ) (Z.card : ℤ)
  · rw [min_eq_left hxy]
    have hxz : min (Z.card : ℤ) (X.card : ℤ) = X.card :=
      min_eq_right (le_trans hxy (min_le_right _ _))
    rw [hxz] at h2
    exact le_trans h2 (le_of_eq (by ring))
  · rw [min_eq_right (le_of_not_ge hxy)]
    exact h1

theorem disc_extremizer_iff {X Y Z : Finset (V k)}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty) :
    disc X Y Z ^ 2 =
      (X.card : ℤ) * Y.card * Z.card * min (Y.card : ℤ) (Z.card : ℤ) * 2 ^ k ↔
    IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
      (∑ d : U k, convFiber Y Z d ^ 2 =
        (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ)) ∧
      (∀ u : U k, (X.card : ℤ) * walshPairRow Y Z u = disc X Y Z * signedInd X u) := by
  let EX : ℤ := ∑ u : U k, signedInd X u ^ 2
  let EY : ℤ := ∑ u : U k, signedInd Y u ^ 2
  let EZ : ℤ := ∑ u : U k, signedInd Z u ^ 2
  let EC : ℤ := ∑ d : U k, convFiber Y Z d ^ 2
  let EW : ℤ := ∑ u : U k, walshPairRow Y Z u ^ 2
  have px : (0 : ℤ) < X.card := by exact_mod_cast card_pos.mpr hx
  have py : (0 : ℤ) < Y.card := by exact_mod_cast card_pos.mpr hy
  have pz : (0 : ℤ) < Z.card := by exact_mod_cast card_pos.mpr hz
  have pmin : (0 : ℤ) < min (Y.card : ℤ) (Z.card : ℤ) := lt_min py pz
  have p2k : (0 : ℤ) < 2 ^ k := by positivity
  have hEW : EW = (2 ^ k : ℤ) * EC := walshPairRow_energy Y Z
  constructor
  · intro he
    have hEX : EX ≤ X.card := sum_signedInd_sq_le X
    have hEY : EY ≤ Y.card := sum_signedInd_sq_le Y
    have hEZ : EZ ≤ Z.card := sum_signedInd_sq_le Z
    have hEX0 : 0 ≤ EX := sum_nonneg fun _ _ => sq_nonneg _
    have hEY0 : 0 ≤ EY := sum_nonneg fun _ _ => sq_nonneg _
    have hEZ0 : 0 ≤ EZ := sum_nonneg fun _ _ => sq_nonneg _
    have hmin : min EY EZ ≤ min (Y.card : ℤ) (Z.card : ℤ) :=
      le_min (le_trans (min_le_left _ _) hEY) (le_trans (min_le_right _ _) hEZ)
    have hmin0 : 0 ≤ min EY EZ := le_min hEY0 hEZ0
    have hECle : EC ≤ EY * EZ * min EY EZ := sum_convFiber_sq_le_energy Y Z
    have hECbound : EC ≤ (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ) := by
      have h1 : EY * EZ ≤ (Y.card : ℤ) * Z.card :=
        mul_le_mul hEY hEZ hEZ0 (Nat.cast_nonneg _)
      exact le_trans hECle
        (mul_le_mul h1 hmin hmin0 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hrow : EW ≤ (2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ)) := by
      rw [hEW]
      exact mul_le_mul_of_nonneg_left hECbound p2k.le
    have hEXeq : EX = X.card := by
      by_contra hne
      have hlt : EX < X.card := lt_of_le_of_ne hEX hne
      have hBpos : (0 : ℤ) < (2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ)) :=
        mul_pos p2k (mul_pos (mul_pos py pz) pmin)
      have h1 : EX * EW ≤ EX * ((2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ))) :=
        mul_le_mul_of_nonneg_left hrow hEX0
      have h2 : EX * ((2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ))) <
          (X.card : ℤ) * ((2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ))) :=
        mul_lt_mul_of_pos_right hlt hBpos
      have h3 : disc X Y Z ^ 2 ≤ EX * EW := disc_sq_le_energy X Y Z
      have h4 : (X.card : ℤ) * ((2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ))) =
          disc X Y Z ^ 2 := by rw [he]; ring
      linarith
    have hECeq : EC = (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ) := by
      by_contra hne
      have hlt : EC < (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ) :=
        lt_of_le_of_ne hECbound hne
      have h1 : (X.card : ℤ) * ((2 ^ k : ℤ) * EC) <
          (X.card : ℤ) * ((2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt p2k) px
      have h2 : disc X Y Z ^ 2 ≤ (X.card : ℤ) * ((2 ^ k : ℤ) * EC) := by
        rw [← hEXeq, ← hEW]
        exact disc_sq_le_energy X Y Z
      have h3 : (X.card : ℤ) * ((2 ^ k : ℤ) * ((Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ))) =
          disc X Y Z ^ 2 := by rw [he]; ring
      linarith
    have hEYeq : EY = Y.card := by
      by_contra hne
      have hlt : EY < Y.card := lt_of_le_of_ne hEY hne
      have h1 : EY * EZ ≤ EY * Z.card := mul_le_mul_of_nonneg_left hEZ hEY0
      have h2 : EY * EZ * min EY EZ ≤ EY * Z.card * min (Y.card : ℤ) (Z.card : ℤ) :=
        mul_le_mul h1 hmin hmin0 (mul_nonneg hEY0 pz.le)
      have h3 : EY * ((Z.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) <
          (Y.card : ℤ) * ((Z.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) :=
        mul_lt_mul_of_pos_right hlt (mul_pos pz pmin)
      have h4 : EY * Z.card * min (Y.card : ℤ) (Z.card : ℤ) =
          EY * ((Z.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) := by ring
      have h5 : (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ) =
          (Y.card : ℤ) * ((Z.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) := by ring
      linarith
    have hEZeq : EZ = Z.card := by
      by_contra hne
      have hlt : EZ < Z.card := lt_of_le_of_ne hEZ hne
      have h1 : EY * EZ ≤ (Y.card : ℤ) * EZ := mul_le_mul_of_nonneg_right hEY hEZ0
      have h2 : EY * EZ * min EY EZ ≤ (Y.card : ℤ) * EZ * min (Y.card : ℤ) (Z.card : ℤ) :=
        mul_le_mul h1 hmin hmin0 (mul_nonneg py.le hEZ0)
      have h3 : EZ * ((Y.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) <
          (Z.card : ℤ) * ((Y.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) :=
        mul_lt_mul_of_pos_right hlt (mul_pos py pmin)
      have h4 : (Y.card : ℤ) * EZ * min (Y.card : ℤ) (Z.card : ℤ) =
          EZ * ((Y.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) := by ring
      have h5 : (Y.card : ℤ) * Z.card * min (Y.card : ℤ) (Z.card : ℤ) =
          (Z.card : ℤ) * ((Y.card : ℤ) * min (Y.card : ℤ) (Z.card : ℤ)) := by ring
      linarith
    have hcert := disc_certificate X Y Z
    have hzero : (∑ u : U k, (EX * walshPairRow Y Z u - disc X Y Z * signedInd X u) ^ 2) = 0 := by
      change (∑ u : U k, (EX * walshPairRow Y Z u - disc X Y Z * signedInd X u) ^ 2) =
        EX * (EX * EW - disc X Y Z ^ 2) at hcert
      rw [hcert, hEXeq, hEW, hECeq, he]
      ring
    refine ⟨(sum_signedInd_sq_eq_iff X).1 hEXeq,
      (sum_signedInd_sq_eq_iff Y).1 hEYeq,
      (sum_signedInd_sq_eq_iff Z).1 hEZeq,
      hECeq, ?_⟩
    intro u
    have hsq := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hzero u (mem_univ _)
    have hsub := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rwa [hEXeq] at hsub
  · rintro ⟨hX, _, _, hECeq, halign⟩
    have hEXeq : EX = X.card := (sum_signedInd_sq_eq_iff X).2 hX
    have hcert := disc_certificate X Y Z
    change (∑ u : U k, (EX * walshPairRow Y Z u - disc X Y Z * signedInd X u) ^ 2) =
      EX * (EX * EW - disc X Y Z ^ 2) at hcert
    have hzero : (∑ u : U k, (EX * walshPairRow Y Z u - disc X Y Z * signedInd X u) ^ 2) = 0 := by
      refine sum_eq_zero fun u _ => ?_
      rw [hEXeq, halign u, sub_self, sq, mul_zero]
    rw [hzero, hEXeq] at hcert
    have hmul : (X.card : ℤ) * ((X.card : ℤ) * EW - disc X Y Z ^ 2) = 0 := hcert.symm
    have hsub : (X.card : ℤ) * EW - disc X Y Z ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left px.ne'
    have hd : disc X Y Z ^ 2 = (X.card : ℤ) * EW := by linarith
    change EC = _ at hECeq
    rw [hd, hEW, hECeq]
    ring

theorem disc_extremizer_antipodal_pure {X Y Z : Finset (V k)}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (he : disc X Y Z ^ 2 =
      (X.card : ℤ) * Y.card * Z.card *
        min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k) :
    IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z := by
  by_cases hxy : (X.card : ℤ) ≤ min (Y.card : ℤ) (Z.card : ℤ)
  · rw [min_eq_left hxy] at he
    have hxz : min (Z.card : ℤ) (X.card : ℤ) = X.card :=
      min_eq_right (le_trans hxy (min_le_right _ _))
    have he' : disc Y Z X ^ 2 =
        (Y.card : ℤ) * Z.card * X.card * min (Z.card : ℤ) (X.card : ℤ) * 2 ^ k := by
      rw [← disc_cycle X Y Z, hxz, he]
      ring
    obtain ⟨hY, hZ, hX, _, _⟩ := (disc_extremizer_iff hy hz hx).1 he'
    exact ⟨hX, hY, hZ⟩
  · rw [min_eq_right (le_of_not_ge hxy)] at he
    obtain ⟨hX, hY, hZ, _, _⟩ := (disc_extremizer_iff hx hy hz).1 he
    exact ⟨hX, hY, hZ⟩

theorem disc_sharp_witness (k : ℕ) :
    ∃ X Y Z : Finset (V k), X.Nonempty ∧ Y.Nonempty ∧ Z.Nonempty ∧
      IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
      disc X Y Z ^ 2 =
        (X.card : ℤ) * Y.card * Z.card *
          min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k := by
  let X : Finset (V k) := univ.image (fun u : U k => (false, u))
  let Y : Finset (V k) := {(false, zeroVec)}
  let Z : Finset (V k) := {(false, zeroVec)}
  have hXcard : X.card = 2 ^ k := by
    have hinj : Function.Injective (fun u : U k => (false, u)) := fun _ _ h => congrArg Prod.snd h
    rw [card_image_of_injective _ hinj, card_univ, card_U]
  have hdisc : disc X Y Z = (2 ^ k : ℤ) := by
    unfold disc Y Z
    calc
      (∑ x ∈ X, ∑ y ∈ {(false, @zeroVec k)}, ∑ z ∈ {(false, @zeroVec k)},
          sign x.1 * sign y.1 * sign z.1 * chi x.2 y.2 * chi y.2 z.2 * chi z.2 x.2)
        = ∑ _x ∈ X, (1 : ℤ) := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨u, _, rfl⟩ := mem_image.mp hx
          simp [sign, cz, cc _ zeroVec]
      _ = (2 ^ k : ℤ) := by
          rw [sum_const, nsmul_eq_mul, mul_one, hXcard]
          push_cast
          rfl
  have hXpure : IsAntipodallyPure X := by
    intro v hv ha
    obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    obtain ⟨w, _, hw⟩ := mem_image.mp ha
    simp [antipode] at hw
  have hYpure : IsAntipodallyPure Y := by
    intro v hv ha
    rw [mem_singleton.mp hv] at ha
    simp [Y, antipode] at ha
  have h1le : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  refine ⟨X, Y, Z,
    ⟨(false, zeroVec), mem_image.mpr ⟨zeroVec, mem_univ _, rfl⟩⟩,
    singleton_nonempty _, singleton_nonempty _,
    hXpure, hYpure, hYpure, ?_⟩
  rw [hdisc, hXcard]
  simp only [Y, Z, card_singleton, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, min_self,
    min_eq_right h1le]
  ring

def walshAdj (v w : V k) : Prop := dot v.2 w.2 = xor v.1 w.1
instance : DecidableRel (@walshAdj k) :=
  fun v w => inferInstanceAs (Decidable (dot v.2 w.2 = xor v.1 w.1))
abbrev walshGraph4 (k : ℕ) : V k → V k → Prop := walshAdj
def IsBlowup4 {α : Type*} (G : α → α → Prop) (A B C D : Finset α) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, G a b) ∧ (∀ a ∈ A, ∀ c ∈ C, G a c) ∧
  (∀ a ∈ A, ∀ d ∈ D, G a d) ∧ (∀ b ∈ B, ∀ c ∈ C, G b c) ∧
  (∀ b ∈ B, ∀ d ∈ D, G b d) ∧ (∀ c ∈ C, ∀ d ∈ D, G c d)
def nbr (v : V k) (x : U k) : V k :=
  (xor v.1 (dot v.2 (xorVec v.2 x)), xorVec v.2 x)
lemma near (v w : V k) : walshAdj v w ↔ nbr v (xorVec v.2 w.2) = w := by
  simp only [walshAdj,nbr,cancel,Prod.ext_iff,and_true]
  cases v.1 <;> cases w.1 <;> cases dot v.2 w.2 <;> decide
lemma adjacent (v : V k) (x : U k) : walshAdj v (nbr v x) := by
  rw [near]
  simp [nbr,cancel]
lemma pair (v : V k) (x y : U k) :
    walshAdj (nbr v x) (nbr v y) ↔ dot x y = dot v.2 v.2 := by
  simp only [walshAdj,nbr,dx,dr]
  rw [dc x v.2]
  cases v.1 <;> cases dot v.2 v.2 <;> cases dot v.2 x <;>
    cases dot v.2 y <;> cases dot x y <;> decide

theorem walshGraph4_regular (k : ℕ) (v : V k) :
    (univ.filter (fun w : V k => walshGraph4 k v w)).card = 2 ^ k ∧
    2 * (univ.filter (fun w : V k => walshGraph4 k v w)).card = Fintype.card (V k) := by
  have h : (univ.filter (fun w : V k => walshGraph4 k v w)).card = 2 ^ k := by
    rw [← card_U k, ← card_univ]
    symm
    refine card_bij (fun x _ => nbr v x)
      (fun x _ => mem_filter.mpr ⟨mem_univ _,adjacent v x⟩) ?_ ?_
    · intro x _ y _ he
      have e := congrArg (fun w : V k => xorVec v.2 w.2) he
      simpa [nbr,cancel] using e
    · intro w hw
      exact ⟨_,mem_univ _,(near v w).1 (mem_filter.mp hw).2⟩
  exact ⟨h,by rw [h,card_V]⟩

def K4Set (k : ℕ) : Finset (V k × V k × V k × V k) :=
  univ.filter fun q => walshAdj q.1 q.2.1 ∧ walshAdj q.1 q.2.2.1 ∧
    walshAdj q.1 q.2.2.2 ∧ walshAdj q.2.1 q.2.2.1 ∧
    walshAdj q.2.1 q.2.2.2 ∧ walshAdj q.2.2.1 q.2.2.2

lemma diagonal (hk : 1 ≤ k) : (∑ x : U k, chi x x) = 0 := by
  let w : U k := fun _ => true
  have hn : w ≠ zeroVec := fun h => by
    have e := congrFun h ⟨0,hk⟩
    simp [w,zeroVec] at e
  have he (x : U k) : chi x x = chi w x := by
    rw [cc w x]
    simp [chi,dot,dotNat,w]
  simp_rw [he]
  rw [total,if_neg hn]

lemma triple (k : ℕ) :
    (∑ a : U k, ∑ b : U k, ∑ c : U k, chi a b * chi a c) = (2 ^ k : ℤ)^2 := by
  simp only [← mul_sum, ← sum_mul]
  simp_rw [total]
  rw [sum_eq_single zeroVec]
  · simp [sq]
  · intro a _ ha
    simp [ha]
  · simp

theorem walshGraph4_k4_count (k : ℕ) (hk : 1 ≤ k) :
    4 * (K4Set k).card = 2 ^ (4*k) + 3 * 2 ^ (3*k) ∧
    64 * (K4Set k).card = Fintype.card (V k)^4 + 3 * 2 ^ (3*k+4) := by
  let T : Finset (U k × U k × U k × Bool × U k) := univ.filter fun q =>
    dot q.1 q.2.1 = dot q.2.2.2.2 q.2.2.2.2 ∧
    dot q.1 q.2.2.1 = dot q.2.2.2.2 q.2.2.2.2 ∧
    dot q.2.1 q.2.2.1 = dot q.2.2.2.2 q.2.2.2.2
  have bij : (K4Set k).card = T.card := by
    refine card_bij'
      (fun q _ => (xorVec q.1.2 q.2.1.2,xorVec q.1.2 q.2.2.1.2,
        xorVec q.1.2 q.2.2.2.2,q.1))
      (fun q _ => (q.2.2.2,nbr q.2.2.2 q.1,nbr q.2.2.2 q.2.1,nbr q.2.2.2 q.2.2.1))
      ?_ ?_ ?_ ?_
    · rintro ⟨v,a,b,c⟩ h
      simp only [K4Set,mem_filter,mem_univ,true_and] at h
      obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := h
      simp only [T,mem_filter,mem_univ,true_and,← pair (v := v),
        (near v a).1 ha,(near v b).1 hb,(near v c).1 hc]
      exact ⟨hab,hac,hbc⟩
    · rintro ⟨a,b,c,v⟩ h
      simp only [T,mem_filter,mem_univ,true_and] at h
      simp only [K4Set,mem_filter,mem_univ,true_and,adjacent,pair]
      exact h
    · rintro ⟨v,a,b,c⟩ h
      simp only [K4Set,mem_filter,mem_univ,true_and] at h
      simp only [(near v a).1 h.1,(near v b).1 h.2.1,(near v c).1 h.2.2.1]
    · rintro ⟨a,b,c,v⟩ _
      simp [nbr,cancel]
  have fiber (a b c : U k) :
      (∑ _s : Bool, ∑ x : U k, 4 * (if dot a b = dot x x ∧
        dot a c = dot x x ∧ dot b c = dot x x then (1:ℤ) else 0)) =
      2^k * (1 + chi a b * chi a c + chi a b * chi b c + chi a c * chi b c) := by
    rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,mul_sum]
    have e (x : U k) :
        2 * (4 * (if dot a b = dot x x ∧ dot a c = dot x x ∧
          dot b c = dot x x then (1:ℤ) else 0)) =
        (1 + chi a b * chi a c + chi a b * chi b c + chi a c * chi b c) +
        chi x x * (chi a b + chi a c + chi b c + chi a b * chi a c * chi b c) := by
      unfold chi
      cases dot a b <;> cases dot a c <;> cases dot b c <;> cases dot x x <;> decide
    simp_rw [e]
    rw [sum_add_distrib,← sum_mul,diagonal hk]
    simp [card_U]
  have h₂ : (∑ a : U k, ∑ b : U k, ∑ c : U k, chi a b * chi b c) = (2^k:ℤ)^2 := by
    rw [sum_comm,← triple k]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
      sum_congr rfl fun c _ => by rw [cc a b]
  have h₃ : (∑ a : U k, ∑ b : U k, ∑ c : U k, chi a c * chi b c) = (2^k:ℤ)^2 := by
    calc
      _ = ∑ a : U k, ∑ c : U k, ∑ b : U k, chi a c * chi b c :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm,← triple k]
        exact sum_congr rfl fun c _ => sum_congr rfl fun a _ =>
          sum_congr rfl fun b _ => by rw [cc a c,cc b c]
  have hi : 4 * (T.card : ℤ) = (2^k:ℤ)^4 + 3*(2^k:ℤ)^3 := by
    have e : (T.card : ℤ) = ∑ q : U k × U k × U k × Bool × U k,
        if dot q.1 q.2.1 = dot q.2.2.2.2 q.2.2.2.2 ∧
          dot q.1 q.2.2.1 = dot q.2.2.2.2 q.2.2.2.2 ∧
          dot q.2.1 q.2.2.1 = dot q.2.2.2.2 q.2.2.2.2 then (1:ℤ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [e]
    simp only [Fintype.sum_prod_type,mul_sum]
    simp_rw [fiber]
    simp_rw [← mul_sum]
    simp only [sum_add_distrib]
    rw [triple,h₂,h₃]
    simp only [sum_const,card_univ,card_U,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hn : 4*T.card = (2^k)^4 + 3*(2^k)^3 := by exact_mod_cast hi
  rw [bij,card_V,show 4*k = k*4 by omega,show 3*k = k*3 by omega,
    pow_add,pow_mul,pow_mul]
  constructor
  · exact hn
  · rw [mul_pow]
    linarith

lemma walshAdj_biclique_bound {A B : Finset (V k)}
    (h : ∀ a ∈ A, ∀ b ∈ B, walshAdj a b) :
    A.card * B.card ≤ 2^k ∧ 2*A.card*B.card ≤ Fintype.card (V k) ∧
      min A.card B.card ≤ 2^(k/2) := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      let F (v w : V k) := xorVec v.2 w.2
      let P := A.image (F a)
      let Q := B.image (F b)
      have inj (v w : V k) (C : Finset (V k))
          (hc : ∀ x ∈ C, walshAdj w x) : (C.image (F v)).card = C.card := by
        apply card_image_of_injOn
        intro x hx y hy he
        have e : x.2 = y.2 :=
          (cancel v.2 x.2).symm.trans ((congrArg (xorVec v.2) he).trans (cancel v.2 y.2))
        have ex := (near w x).1 (hc x hx)
        have ey := (near w y).1 (hc y hy)
        rw [e] at ex
        exact ex.symm.trans ey
      have hp : P.card = A.card := inj a b A (by
        intro x hx
        have e := h x hx b hb
        unfold walshAdj at *
        rw [dc,e]
        cases x.1 <;> cases b.1 <;> rfl)
      have hq : Q.card = B.card := inj b a B (h a ha)
      have sub : Q ⊆ perp P := by
        intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        apply (mp _ _).2
        intro x hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        unfold F
        rw [dc,dx,dr,dr]
        have e₁ := h a ha b hb
        have e₂ := h a ha v hv
        have e₃ := h u hu b hb
        have e₄ := h u hu v hv
        unfold walshAdj at e₁ e₂ e₃ e₄
        rw [e₁,e₂,e₃,e₄]
        cases a.1 <;> cases b.1 <;> cases u.1 <;> cases v.1 <;> rfl
      have d := dual (isSubspace_perp P)
      have l : A.card ≤ (perp (perp P)).card := hp ▸ card_le_card (double P)
      have r : B.card ≤ (perp P).card := hq ▸ card_le_card sub
      have p : A.card * B.card ≤ 2^k := by
        rw [← d,Nat.mul_comm]
        exact Nat.mul_le_mul r l
      obtain ⟨i,hi,ei⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show (perp P).card ∣ 2^k from ⟨_,d.symm⟩)
      have ej : (perp (perp P)).card = 2^(k-i) := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^i by positivity)
        rw [← ei,d,ei,← pow_add,Nat.add_sub_of_le hi]
      refine ⟨p,by rw [card_V,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ p,?_⟩
      by_cases e : i ≤ k/2
      · exact le_trans (min_le_right _ _) (le_trans r
          (by rw [ei]; exact Nat.pow_le_pow_right (by decide) e))
      · exact le_trans (min_le_left _ _) (le_trans l
          (by rw [ej]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    · simp [not_nonempty_iff_eq_empty.mp hb]
  · simp [not_nonempty_iff_eq_empty.mp ha]

def cons (b : Bool) (x : U k) : U (k+1) := Fin.cons b x

lemma dotNat_cons (a b : Bool) (x y : U k) :
    dotNat (cons a x) (cons b y) = (if a && b then 1 else 0) + dotNat x y := by
  unfold dotNat cons
  rw [Fin.sum_univ_succ]
  simp

lemma isotropic (k : ℕ) :
    ∃ L : Finset (V k), L.card = 2^(k/2) ∧ ∀ x ∈ L, ∀ y ∈ L, walshAdj x y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 2
    · refine ⟨{(false,zeroVec)},by simp [show k/2 = 0 by omega],?_⟩
      simp [walshAdj,dot,dotNat,zeroVec]
    obtain ⟨m,rfl⟩ : ∃ m, k = m+1+1 := ⟨k-2,by omega⟩
    obtain ⟨L,hl,hh⟩ := ih m (by omega)
    let F : Bool × V m → V (m+1+1) := fun p =>
      (p.2.1,cons p.1 (cons p.1 p.2.2))
    have fi : Function.Injective F := by
      intro p q e
      have h1 : p.2.1 = q.2.1 := congrArg (fun x : V (m+1+1) => x.1) e
      have u := congrArg Prod.snd e
      refine Prod.ext ?_ (Prod.ext h1 ?_)
      · simpa [F,cons] using congrFun u 0
      · funext i
        simpa [F,cons] using congrFun u i.succ.succ
    refine ⟨((univ : Finset Bool) ×ˢ L).image F,?_,?_⟩
    · rw [card_image_of_injective _ fi,card_product,card_univ,Fintype.card_bool,hl,
        show (m+1+1)/2 = m/2+1 by omega,pow_succ,Nat.mul_comm]
    · intro x hx y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      have e := hh p.2 (mem_product.mp hp).2 q.2 (mem_product.mp hq).2
      have d : dotNat (F p).2 (F q).2 % 2 = dotNat p.2.2 q.2.2 % 2 := by
        simp only [F,dotNat_cons]
        omega
      unfold walshAdj dot
      rw [d]
      exact e

theorem walshGraph4_blowup_sharp (k : ℕ) :
    (∀ (A B C D : Finset (V k)) (t : ℕ), IsBlowup4 (walshGraph4 k) A B C D →
      t ≤ A.card → t ≤ B.card → t ≤ C.card → t ≤ D.card →
      t ≤ 2^(k/2) ∧ 2*t^2 ≤ Fintype.card (V k)) ∧
    (∃ L : Finset (V k), L.card = 2^(k/2) ∧ IsBlowup4 (walshGraph4 k) L L L L) := by
  constructor
  · intro A B C D t h a b _ _
    obtain ⟨_,p,q⟩ := walshAdj_biclique_bound h.1
    rw [Nat.mul_assoc] at p
    exact ⟨le_trans (le_min a b) q,le_trans (Nat.mul_le_mul_left 2
      (show t^2 ≤ A.card*B.card by rw [sq]; exact Nat.mul_le_mul a b)) p⟩
  · obtain ⟨L,l,h⟩ := isotropic k
    exact ⟨L,l,h,h,h,h,h,h⟩

def commonNbr (S : Finset (V k)) : Finset (V k) :=
  univ.filter fun v => ∀ s ∈ S, walshAdj v s
def commonK3Set (S : Finset (V k)) : Finset (V k × V k × V k) :=
  univ.filter fun t => t.1 ∈ commonNbr S ∧ t.2.1 ∈ commonNbr S ∧
    t.2.2 ∈ commonNbr S ∧ walshAdj t.1 t.2.1 ∧ walshAdj t.1 t.2.2 ∧
    walshAdj t.2.1 t.2.2

theorem walshGraph4_seed_collapse_and_extraction_obstruction (k : ℕ) :
    (∀ S : Finset (V k), 2*S.card*(commonNbr S).card ≤ Fintype.card (V k) ∧
      8*S.card^3*(commonK3Set S).card ≤ Fintype.card (V k)^3) ∧
    (∀ (m num den : ℕ) (picks : Fin m → V k), Function.Injective picks → 0 < num →
      num*Fintype.card (V k) ≤ den*(commonNbr (univ.image picks)).card →
      2*num*m ≤ den) ∧
    (∀ (m num den : ℕ) (picks : Fin m → V k), Function.Injective picks → 0 < num →
      num*Fintype.card (V k)^3 ≤ den*(commonK3Set (univ.image picks)).card →
      8*num*m^3 ≤ den) := by
  have c (S : Finset (V k)) : 2*S.card*(commonNbr S).card ≤ Fintype.card (V k) ∧
      8*S.card^3*(commonK3Set S).card ≤ Fintype.card (V k)^3 := by
    have h : ∀ v ∈ commonNbr S, ∀ s ∈ S, walshAdj v s :=
      fun _ hv => (mem_filter.mp hv).2
    have p := (walshAdj_biclique_bound h).2.1
    have q : 2*S.card*(commonNbr S).card ≤ Fintype.card (V k) := by
      rw [mul_right_comm]
      exact p
    have sub : commonK3Set S ⊆ commonNbr S ×ˢ (commonNbr S ×ˢ commonNbr S) := by
      intro t ht
      have e := (mem_filter.mp ht).2
      exact mem_product.mpr ⟨e.1,mem_product.mpr ⟨e.2.1,e.2.2.1⟩⟩
    have r := card_le_card sub
    rw [card_product,card_product] at r
    refine ⟨q,le_trans (Nat.mul_le_mul_left (8*S.card^3) r) ?_⟩
    convert Nat.pow_le_pow_left q 3 using 1 <;> ring
  have pos : 0 < Fintype.card (V k) := by rw [card_V]; positivity
  have cut (a n d x y : ℕ) (hy : 0 < y) (h : a*x ≤ y) (g : n*y ≤ d*x) :
      a*n ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ hy
    calc
      a*n*y = a*(n*y) := by ring
      _ ≤ a*(d*x) := Nat.mul_le_mul_left _ g
      _ = d*(a*x) := by ring
      _ ≤ d*y := Nat.mul_le_mul_left _ h
  refine ⟨c,?_,?_⟩
  · intro m n d f hf _ g
    have h := (c (univ.image f)).1
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at h
    rw [mul_right_comm]
    exact cut _ _ _ _ _ pos h g
  · intro m n d f hf _ g
    have h := (c (univ.image f)).2
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at h
    rw [mul_right_comm]
    exact cut _ _ _ _ _ (Nat.pow_pos pos) h g

end WalshK4Barrier
