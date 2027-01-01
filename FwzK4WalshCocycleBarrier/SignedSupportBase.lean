module

public import FwzK4WalshCocycleBarrier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FwzK4WalshCocycleBarrier
namespace SignedSupportDAG

open Finset
open scoped Classical

/-! ### Section 1: Definitional Bridges & Basic `𝔽_2^k` / Walsh Algebra -/

lemma zeroVec_eq {k : ℕ} : (zeroVec : U k) = WalshK4Barrier.zeroVec := rfl
lemma xorVec_eq {k : ℕ} (x y : U k) : xorVec x y = WalshK4Barrier.xorVec x y := rfl
lemma dot_eq {k : ℕ} (x y : U k) : dot x y = WalshK4Barrier.dot x y := rfl
lemma sign_eq (b : Bool) : sign b = WalshK4Barrier.sign b := rfl
lemma chi_eq {k : ℕ} (x y : U k) : chi x y = WalshK4Barrier.chi x y := rfl
lemma isSubspace_eq {k : ℕ} (H : Finset (U k)) :
    IsSubspace H = WalshK4Barrier.IsSubspace H := rfl
lemma perp_eq {k : ℕ} (H : Finset (U k)) :
    perp H = WalshK4Barrier.perp H := rfl
lemma walshBoxSum_eq {k : ℕ} (A B : Finset (U k)) :
    walshBoxSum A B = WalshK4Barrier.walshBoxSum A B := rfl
lemma isAntipodallyPure_eq {k : ℕ} (X : Finset (V k)) :
    IsAntipodallyPure X = WalshK4Barrier.IsAntipodallyPure X := rfl
lemma signedInd_eq {k : ℕ} (X : Finset (V k)) (u : U k) :
    signedInd X u = WalshK4Barrier.signedInd X u := rfl
lemma convFiber_eq {k : ℕ} (Y Z : Finset (V k)) (d : U k) :
    convFiber Y Z d = WalshK4Barrier.convFiber Y Z d := rfl
lemma walshPairRow_eq {k : ℕ} (Y Z : Finset (V k)) (u : U k) :
    walshPairRow Y Z u = WalshK4Barrier.walshPairRow Y Z u := rfl
lemma triadDisc_eq {k : ℕ} (X Y Z : Finset (V k)) :
    triadDisc X Y Z = WalshK4Barrier.disc X Y Z := rfl

lemma xorVec_comm {k : ℕ} (x y : U k) : xorVec x y = xorVec y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

lemma xorVec_assoc {k : ℕ} (x y z : U k) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; exact Bool.xor_assoc (x i) (y i) (z i)

lemma xorVec_zero {k : ℕ} (x : U k) : xorVec x zeroVec = x := by
  funext i; exact Bool.xor_false (x i)

lemma zero_xorVec {k : ℕ} (x : U k) : xorVec zeroVec x = x := by
  funext i; exact Bool.false_xor (x i)

lemma xorVec_self {k : ℕ} (x : U k) : xorVec x x = zeroVec :=
  WalshK4Barrier.xx x

lemma xorVec_cancel_left {k : ℕ} (a x : U k) : xorVec a (xorVec a x) = x :=
  WalshK4Barrier.cancel a x

lemma xorVec_cancel_right {k : ℕ} (x a : U k) : xorVec (xorVec x a) a = x := by
  rw [xorVec_assoc, xorVec_self, xorVec_zero]

lemma xorVec_left_injective {k : ℕ} (a : U k) : Function.Injective (xorVec a) := by
  intro x y h
  have := congrArg (xorVec a) h
  simpa [xorVec_cancel_left] using this

lemma xorVec_right_injective {k : ℕ} (a : U k) :
    Function.Injective (fun x => xorVec x a) := by
  intro x y h
  have := congrArg (fun z => xorVec z a) h
  simpa [xorVec_cancel_right] using this

lemma xorVec_eq_iff_eq_xorVec {k : ℕ} (a b c : U k) :
    xorVec a b = c ↔ b = xorVec a c := by
  constructor
  · rintro rfl; exact (xorVec_cancel_left a b).symm
  · rintro rfl; exact xorVec_cancel_left a c

lemma sum_xorVec_left {k : ℕ} (a : U k) (f : U k → ℤ) :
    (∑ x : U k, f (xorVec a x)) = ∑ x : U k, f x :=
  Fintype.sum_equiv (Equiv.mk (xorVec a) (xorVec a) (xorVec_cancel_left a) (xorVec_cancel_left a))
    (fun x => f (xorVec a x)) f (fun _ => rfl)

lemma sum_xorVec_right {k : ℕ} (a : U k) (f : U k → ℤ) :
    (∑ x : U k, f (xorVec x a)) = ∑ x : U k, f x :=
  Fintype.sum_equiv
    (Equiv.mk (fun x => xorVec x a) (fun x => xorVec x a)
      (fun x => xorVec_cancel_right x a) (fun x => xorVec_cancel_right x a))
    (fun x => f (xorVec x a)) f (fun _ => rfl)

lemma sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> rfl

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> rfl

lemma dot_comm {k : ℕ} (x y : U k) : dot x y = dot y x :=
  WalshK4Barrier.dc x y

lemma dot_xor_left {k : ℕ} (x y z : U k) :
    dot (xorVec x y) z = xor (dot x z) (dot y z) :=
  WalshK4Barrier.dx x y z

lemma dot_xor_right {k : ℕ} (x y z : U k) :
    dot x (xorVec y z) = xor (dot x y) (dot x z) :=
  WalshK4Barrier.dr x y z

lemma chi_comm {k : ℕ} (x y : U k) : chi x y = chi y x :=
  WalshK4Barrier.cc x y

lemma chi_xor_right {k : ℕ} (x y z : U k) :
    chi x (xorVec y z) = chi x y * chi x z :=
  WalshK4Barrier.cx x y z

lemma chi_xor_left {k : ℕ} (x y z : U k) :
    chi (xorVec x y) z = chi x z * chi y z := by
  rw [chi_comm, chi_xor_right, chi_comm z x, chi_comm z y]

lemma chi_zero_left {k : ℕ} (x : U k) : chi zeroVec x = 1 :=
  WalshK4Barrier.cz x

lemma chi_zero_right {k : ℕ} (x : U k) : chi x zeroVec = 1 := by
  rw [chi_comm, chi_zero_left]

lemma chi_cases' {k : ℕ} (x y : U k) : chi x y = 1 ∨ chi x y = -1 :=
  WalshK4Barrier.chi_cases x y

lemma chi_sq {k : ℕ} (x y : U k) : chi x y ^ 2 = 1 := by
  rcases chi_cases' x y with h | h <;> simp [h]

lemma chi_mul_self {k : ℕ} (x y : U k) : chi x y * chi x y = 1 := by
  rcases chi_cases' x y with h | h <;> simp [h]

lemma chi_eq_one_iff {k : ℕ} (x y : U k) : chi x y = 1 ↔ dot x y = false :=
  WalshK4Barrier.cone x y

lemma dot_zero_left {k : ℕ} (x : U k) : dot zeroVec x = false :=
  (chi_eq_one_iff zeroVec x).mp (chi_zero_left x)

lemma mem_perp_iff {k : ℕ} (x : U k) (H : Finset (U k)) :
    x ∈ perp H ↔ ∀ y ∈ H, dot x y = false :=
  WalshK4Barrier.mp x H

lemma isSubspace_perp' {k : ℕ} (H : Finset (U k)) : IsSubspace (perp H) :=
  WalshK4Barrier.isSubspace_perp H

lemma subset_perp_perp {k : ℕ} (H : Finset (U k)) : H ⊆ perp (perp H) :=
  WalshK4Barrier.double H

lemma subspace_dual {k : ℕ} {H : Finset (U k)} (hH : IsSubspace H) :
    H.card * (perp H).card = 2 ^ k :=
  WalshK4Barrier.dual hH

lemma walsh_orth {k : ℕ} (x y : U k) :
    (∑ z : U k, chi z x * chi z y) = if x = y then (2 ^ k : ℤ) else 0 :=
  WalshK4Barrier.orth x y

/-! ### Section 2: Subspaces, Cosets, Coset Unions, and Dyadic Divisors -/

lemma mem_coset {k : ℕ} {a x : U k} {H : Finset (U k)} :
    x ∈ coset a H ↔ xorVec a x ∈ H := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    simpa [xorVec_cancel_left] using ht
  · intro hx
    exact Finset.mem_image.mpr ⟨xorVec a x, hx, xorVec_cancel_left a x⟩

lemma coset_card {k : ℕ} (a : U k) (H : Finset (U k)) :
    (coset a H).card = H.card :=
  Finset.card_image_of_injective H (xorVec_left_injective a)

lemma sum_coset {k : ℕ} {a : U k} {H : Finset (U k)} (f : U k → ℤ) :
    (∑ x ∈ coset a H, f x) = ∑ t ∈ H, f (xorVec a t) :=
  Finset.sum_image (fun x _ y _ h => xorVec_left_injective a h)

lemma perp_perp_eq {k : ℕ} {H : Finset (U k)} (hH : IsSubspace H) :
    perp (perp H) = H := by
  have h1 : H.card * (perp H).card = 2 ^ k := subspace_dual hH
  have h2 : (perp H).card * (perp (perp H)).card = 2 ^ k := subspace_dual (isSubspace_perp' H)
  have hp_pos : 0 < (perp H).card := by
    by_contra h0
    have h0' : (perp H).card = 0 := by omega
    rw [h0', mul_zero] at h1
    exact absurd h1.symm (pow_ne_zero k (by norm_num))
  have hcard : (perp (perp H)).card = H.card := by
    have : (perp H).card * (perp (perp H)).card = (perp H).card * H.card := by
      rw [h2, mul_comm, h1]
    exact Nat.eq_of_mul_eq_mul_left hp_pos this
  exact (Finset.eq_of_subset_of_card_le (subset_perp_perp H) (le_of_eq hcard)).symm

lemma isSubspace_iff {k : ℕ} (H : Finset (U k)) :
    IsSubspace H ↔ zeroVec ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, xorVec x y ∈ H := by
  constructor
  · intro hH
    have heq : H = perp (perp H) := (perp_perp_eq hH).symm
    refine ⟨?_, ?_⟩
    · rw [heq, mem_perp_iff]
      intro y _; exact dot_zero_left y
    · intro x hx y hy
      rw [heq, mem_perp_iff] at hx hy ⊢
      intro z hz
      rw [dot_xor_left, hx z hz, hy z hz]
      rfl
  · rintro ⟨h0, hadd⟩
    have hrow : ∀ x : U k, WalshK4Barrier.row H x = if x ∈ perp H then (H.card : ℤ) else 0 := by
      intro x
      by_cases hx : x ∈ perp H
      · simp only [hx, ↓reduceIte, WalshK4Barrier.row]
        have h1 : ∀ y ∈ H, chi x y = 1 := fun y hy =>
          (chi_eq_one_iff x y).mpr ((mem_perp_iff x H).mp hx y hy)
        calc ∑ y ∈ H, WalshK4Barrier.chi x y = ∑ _y ∈ H, (1 : ℤ) :=
              Finset.sum_congr rfl (fun y hy => h1 y hy)
          _ = (H.card : ℤ) := by simp
      · simp only [hx, ↓reduceIte]
        have hex : ∃ y₀ ∈ H, dot x y₀ = true := by
          by_contra hall
          push_neg at hall
          apply hx
          rw [mem_perp_iff]
          intro y hy
          cases hxy : dot x y
          · rfl
          · exact absurd hxy (hall y hy)
        rcases hex with ⟨y₀, hy₀, hxy₀⟩
        have hchi : chi x y₀ = -1 := by
          rcases chi_cases' x y₀ with h1 | hm1
          · have := (chi_eq_one_iff x y₀).mp h1; rw [hxy₀] at this; cases this
          · exact hm1
        have hcoset : coset y₀ H = H := by
          ext z
          rw [mem_coset]
          exact ⟨fun hz => by simpa [xorVec_cancel_left] using hadd y₀ hy₀ (xorVec y₀ z) hz,
            fun hz => hadd y₀ hy₀ z hz⟩
        have hneg : WalshK4Barrier.row H x = -WalshK4Barrier.row H x := by
          calc WalshK4Barrier.row H x
              = ∑ z ∈ coset y₀ H, chi x z := by rw [hcoset]; rfl
            _ = ∑ t ∈ H, chi x (xorVec y₀ t) := sum_coset (fun z => chi x z)
            _ = ∑ t ∈ H, chi x y₀ * chi x t :=
                Finset.sum_congr rfl (fun t _ => chi_xor_right x y₀ t)
            _ = chi x y₀ * ∑ t ∈ H, chi x t := (Finset.mul_sum _ _ _).symm
            _ = -WalshK4Barrier.row H x := by
                rw [hchi]
                change (-1 : ℤ) * (∑ t ∈ H, chi x t) = -(∑ t ∈ H, chi x t)
                exact neg_one_mul _
        omega
    have henergy := WalshK4Barrier.energy H
    have hsum : (∑ x : U k, WalshK4Barrier.row H x ^ 2) =
        ((perp H).card : ℤ) * (H.card : ℤ) ^ 2 := by
      calc (∑ x : U k, WalshK4Barrier.row H x ^ 2)
          = ∑ x : U k, (if x ∈ perp H then (H.card : ℤ) ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hrow x]; split_ifs <;> ring
        _ = ∑ _x ∈ perp H, (H.card : ℤ) ^ 2 := by
            rw [← Finset.sum_filter]
            congr 1; ext x; simp
        _ = ((perp H).card : ℤ) * (H.card : ℤ) ^ 2 := by simp
    have hHpos : (0 : ℤ) < (H.card : ℤ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨zeroVec, h0⟩
    have hprod_int : ((perp H).card : ℤ) * (H.card : ℤ) = (2 ^ k : ℤ) := by
      nlinarith
    have hprod : (perp H).card * H.card = 2 ^ k := by exact_mod_cast hprod_int
    have hdual_p : (perp H).card * (perp (perp H)).card = 2 ^ k :=
      subspace_dual (isSubspace_perp' H)
    have hp_pos : 0 < (perp H).card := by
      by_contra h
      have h0' : (perp H).card = 0 := by omega
      rw [h0', zero_mul] at hprod
      exact absurd hprod.symm (pow_ne_zero k (by norm_num))
    have hcard : (perp (perp H)).card = H.card :=
      Nat.eq_of_mul_eq_mul_left hp_pos (by rw [hdual_p, hprod])
    have heq : H = perp (perp H) :=
      Finset.eq_of_subset_of_card_le (subset_perp_perp H) (le_of_eq hcard)
    rw [heq]
    exact isSubspace_perp' (perp H)

lemma coset_eq_self {k : ℕ} {H : Finset (U k)} (hH : IsSubspace H)
    {s : U k} (hs : s ∈ H) : coset s H = H := by
  have hadd := (isSubspace_iff H).mp hH |>.2
  ext x
  rw [mem_coset]
  exact ⟨fun hx => by simpa [xorVec_cancel_left] using hadd s hs (xorVec s x) hx,
    fun hx => hadd s hs x hx⟩

lemma sum_subspace_shift {k : ℕ} {H : Finset (U k)} (hH : IsSubspace H)
    {s : U k} (hs : s ∈ H) (f : U k → ℤ) :
    (∑ t ∈ H, f (xorVec s t)) = ∑ t ∈ H, f t := by
  rw [← sum_coset f, coset_eq_self hH hs]

lemma coset_eq_of_mem {k : ℕ} {H : Finset (U k)} (hH : IsSubspace H)
    {a b : U k} (hab : b ∈ coset a H) : coset b H = coset a H := by
  have hadd := (isSubspace_iff H).mp hH |>.2
  have hba : xorVec a b ∈ H := mem_coset.mp hab
  ext x
  simp only [mem_coset]
  constructor
  · intro hbx
    have := hadd (xorVec a b) hba (xorVec b x) hbx
    have heq : xorVec (xorVec a b) (xorVec b x) = xorVec a x := by
      rw [xorVec_assoc, ← xorVec_assoc b b x, xorVec_self, zero_xorVec]
    rwa [heq] at this
  · intro hax
    have := hadd (xorVec a b) hba (xorVec a x) hax
    have heq : xorVec (xorVec a b) (xorVec a x) = xorVec b x := by
      rw [xorVec_comm a b, xorVec_assoc, ← xorVec_assoc a a x, xorVec_self, zero_xorVec]
    rwa [heq] at this

lemma coset_disjoint_or_eq {k : ℕ} {H : Finset (U k)} (hH : IsSubspace H) (a b : U k) :
    Disjoint (coset a H) (coset b H) ∨ coset a H = coset b H := by
  by_cases h : Disjoint (coset a H) (coset b H)
  · exact Or.inl h
  · right
    rw [Finset.not_disjoint_iff] at h
    rcases h with ⟨x, hxa, hxb⟩
    rw [← coset_eq_of_mem hH hxa, coset_eq_of_mem hH hxb]

lemma cosetUnion_card_dvd {k : ℕ} {H S : Finset (U k)}
    (hH : IsSubspace H) (hS : IsCosetUnion H S) : H.card ∣ S.card := by
  let C : Finset (Finset (U k)) := S.image (fun x => coset x H)
  have h0 : zeroVec ∈ H := ((isSubspace_iff H).mp hH).1
  have hEq : S = C.biUnion id := by
    ext y
    simp only [Finset.mem_biUnion, id_eq, C, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨coset y H, ⟨y, hy, rfl⟩, ?_⟩
      rw [mem_coset, xorVec_self]
      exact h0
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      have hxy : xorVec x y ∈ H := mem_coset.mp hy
      have := hS x hx (xorVec x y) hxy
      simpa [xorVec_cancel_left] using this
  have hdisj : Set.PairwiseDisjoint (C : Set (Finset (U k))) id := by
    intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨x₂, _, rfl⟩
    rcases coset_disjoint_or_eq hH x₁ x₂ with hd | heq
    · exact hd
    · exact absurd heq hne
  have hcard : S.card = C.card * H.card := by
    rw [hEq, Finset.card_biUnion hdisj]
    calc ∑ c ∈ C, c.card = ∑ _c ∈ C, H.card := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
          exact coset_card x H
      _ = C.card * H.card := by simp
  exact ⟨C.card, by rw [hcard, mul_comm]⟩

lemma dvd_two_pow : ∀ {k m : ℕ}, m ∣ 2 ^ k → ∃ d ≤ k, m = 2 ^ d
  | 0, m, hm => ⟨0, le_rfl, Nat.dvd_one.mp (by simpa using hm)⟩
  | k + 1, m, hm => by
    by_cases h2 : 2 ∣ m
    · rcases h2 with ⟨m', rfl⟩
      have hm' : m' ∣ 2 ^ k := by
        rw [pow_succ'] at hm
        exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp hm
      rcases dvd_two_pow hm' with ⟨d, hd, rfl⟩
      exact ⟨d + 1, Nat.add_le_add_right hd 1, by rw [pow_succ']⟩
    · have hcop : Nat.Coprime m 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
      have hcop_pow : Nat.Coprime m (2 ^ (k + 1)) := hcop.pow_right (k + 1)
      have hm1 : m = 1 := Nat.dvd_one.mp (hcop_pow ▸ Nat.dvd_gcd dvd_rfl hm)
      exact ⟨0, Nat.zero_le _, by simpa using hm1⟩

/-! ### Section 3: Antipodal Purity, Projections, `signedInd`, and Convolution Fibers -/

lemma mem_proj {k : ℕ} {X : Finset (V k)} {u : U k} :
    u ∈ proj X ↔ ∃ b : Bool, (b, u) ∈ X := by
  constructor
  · intro hu
    rcases Finset.mem_image.mp hu with ⟨⟨b, v⟩, hv, rfl⟩
    exact ⟨b, hv⟩
  · rintro ⟨b, hb⟩
    exact Finset.mem_image.mpr ⟨(b, u), hb, rfl⟩

lemma proj_nonempty_iff {k : ℕ} {X : Finset (V k)} :
    (proj X).Nonempty ↔ X.Nonempty :=
  Finset.image_nonempty

lemma pure_eq_of_snd_eq {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    {x y : V k} (hx : x ∈ X) (hy : y ∈ X) (h2 : x.2 = y.2) : x = y := by
  rcases x with ⟨b₁, u₁⟩
  rcases y with ⟨b₂, u₂⟩
  dsimp at h2
  subst h2
  by_cases hb : b₁ = b₂
  · subst hb; rfl
  · exfalso
    have hanti : antipode (b₁, u₁) = (b₂, u₁) := by
      cases b₁ <;> cases b₂ <;> simp_all [antipode]
    exact hX (b₁, u₁) hx (hanti ▸ hy)

lemma card_proj_eq_of_pure {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X) :
    (proj X).card = X.card :=
  Finset.card_image_of_injOn (fun x hx y hy h2 => pure_eq_of_snd_eq hX hx hy h2)

lemma signedInd_eq_zero_of_not_mem_proj {k : ℕ} {X : Finset (V k)} {u : U k}
    (hu : u ∉ proj X) : signedInd X u = 0 := by
  have h := WalshK4Barrier.sum_signedInd X (fun v => if v = u then (1 : ℤ) else 0)
  have hrhs : (∑ v : U k, signedInd X v * (if v = u then (1 : ℤ) else 0)) = signedInd X u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hne; simp [hne]
    · intro hnu; exact absurd (Finset.mem_univ u) hnu
  have hlhs : (∑ y ∈ X, sign y.1 * (if y.2 = u then (1 : ℤ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    have hne : y.2 ≠ u := fun heq => hu (Finset.mem_image.mpr ⟨y, hy, heq⟩)
    simp [hne]
  rw [← hrhs]
  change (∑ v : U k, WalshK4Barrier.signedInd X v * (if v = u then (1 : ℤ) else 0)) = 0
  rw [← h]
  exact hlhs

lemma signedInd_of_mem_pure {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    {x : V k} (hx : x ∈ X) : signedInd X x.2 = sign x.1 := by
  have h := WalshK4Barrier.sum_signedInd X (fun v => if v = x.2 then (1 : ℤ) else 0)
  have hrhs : (∑ v : U k, signedInd X v * (if v = x.2 then (1 : ℤ) else 0)) = signedInd X x.2 := by
    rw [Finset.sum_eq_single x.2]
    · simp
    · intro v _ hne; simp [hne]
    · intro hnu; exact absurd (Finset.mem_univ x.2) hnu
  have hlhs : (∑ y ∈ X, sign y.1 * (if y.2 = x.2 then (1 : ℤ) else 0)) = sign x.1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y hy hne
      have h2 : y.2 ≠ x.2 := fun h2 => hne (pure_eq_of_snd_eq hX hy hx h2)
      simp [h2]
    · intro hnx; exact absurd hx hnx
  rw [← hrhs]
  change (∑ v : U k, WalshK4Barrier.signedInd X v * (if v = x.2 then (1 : ℤ) else 0)) = sign x.1
  rw [← h]
  exact hlhs

lemma signedInd_cases_of_mem_pure {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    {u : U k} (hu : u ∈ proj X) : signedInd X u = 1 ∨ signedInd X u = -1 := by
  rcases mem_proj.mp hu with ⟨b, hb⟩
  have := signedInd_of_mem_pure hX hb
  dsimp at this
  rw [this]
  exact sign_cases b

lemma signedInd_sq_eq_one_of_mem_pure {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    {u : U k} (hu : u ∈ proj X) : signedInd X u ^ 2 = 1 := by
  rcases signedInd_cases_of_mem_pure hX hu with h | h <;> simp [h]

lemma signedInd_mul_self_of_mem_pure {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    {u : U k} (hu : u ∈ proj X) : signedInd X u * signedInd X u = 1 := by
  rcases signedInd_cases_of_mem_pure hX hu with h | h <;> simp [h]

lemma signedInd_ne_zero_of_mem_pure {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    {u : U k} (hu : u ∈ proj X) : signedInd X u ≠ 0 := by
  rcases signedInd_cases_of_mem_pure hX hu with h | h <;> omega

lemma signedInd_sq_eq_one_iff_mem_proj {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    (u : U k) : signedInd X u ^ 2 = 1 ↔ u ∈ proj X := by
  constructor
  · intro h
    by_contra hnu
    rw [signedInd_eq_zero_of_not_mem_proj hnu] at h
    norm_num at h
  · exact signedInd_sq_eq_one_of_mem_pure hX

lemma signedInd_ne_zero_iff_mem_proj {k : ℕ} {X : Finset (V k)} (hX : IsAntipodallyPure X)
    (u : U k) : signedInd X u ≠ 0 ↔ u ∈ proj X := by
  constructor
  · intro h
    by_contra hnu
    exact h (signedInd_eq_zero_of_not_mem_proj hnu)
  · exact signedInd_ne_zero_of_mem_pure hX

lemma sum_eq_sum_proj {k : ℕ} (X : Finset (V k)) (f : U k → ℤ)
    (hf : ∀ u, u ∉ proj X → f u = 0) :
    (∑ u : U k, f u) = ∑ u ∈ proj X, f u :=
  (Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hf u hu)).symm

lemma signedWalsh_eq_sum_proj {k : ℕ} (Z : Finset (V k)) (w : U k) :
    signedWalsh Z w = ∑ u ∈ proj Z, signedInd Z u * chi w u :=
  sum_eq_sum_proj Z (fun u => signedInd Z u * chi w u)
    (fun u hu => by rw [signedInd_eq_zero_of_not_mem_proj hu, zero_mul])

lemma triadDisc_eq_triple_sum {k : ℕ} (X Y Z : Finset (V k)) :
    triadDisc X Y Z =
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
        sign x.1 * sign y.1 * sign z.1 * chi x.2 y.2 * chi y.2 z.2 * chi z.2 x.2 := by
  unfold triadDisc
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  first
  | ring
  | (rw [chi_comm z.2 x.2]; ring)
  | (rw [chi_comm x.2 y.2]; ring)
  | (rw [chi_comm y.2 z.2]; ring)
  | (rw [chi_comm z.2 x.2, chi_comm y.2 z.2]; ring)
  | (rw [chi_comm z.2 x.2, chi_comm x.2 y.2]; ring)

lemma walshPairRow_eq_sum {k : ℕ} (Y Z : Finset (V k)) (u₀ : U k) :
    walshPairRow Y Z u₀ =
      ∑ v : U k, ∑ w : U k,
        signedInd Y v * signedInd Z w * chi v w * chi u₀ (xorVec v w) := by
  let S : Finset (V k) := {(false, u₀)}
  have hSp : IsAntipodallyPure S := by
    intro x hx hanti
    simp only [S, Finset.mem_singleton] at hx hanti
    subst hx
    simp [antipode] at hanti
  have hS_ind : ∀ u : U k, signedInd S u = if u = u₀ then 1 else 0 := by
    intro u
    by_cases hu : u = u₀
    · subst hu
      have hmem : (false, u) ∈ S := Finset.mem_singleton_self _
      have := signedInd_of_mem_pure hSp hmem
      simpa [sign] using this
    · have hnot : u ∉ proj S := by simp [proj, S, hu]
      simp [hu, signedInd_eq_zero_of_not_mem_proj hnot]
  have h1 : triadDisc S Y Z = walshPairRow Y Z u₀ := by
    rw [triadDisc_eq, WalshK4Barrier.disc_eq_sum_walshPairRow]
    change ∑ u : U k, signedInd S u * walshPairRow Y Z u = walshPairRow Y Z u₀
    rw [Finset.sum_eq_single u₀]
    · simp [hS_ind]
    · intro u _ hne; simp [hS_ind u, hne]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  rw [← h1, triadDisc_eq_triple_sum]
  simp only [S, Finset.sum_singleton, sign, Bool.false_eq_true, ↓reduceIte, one_mul]
  calc ∑ y ∈ Y, ∑ z ∈ Z, sign y.1 * sign z.1 * chi u₀ y.2 * chi y.2 z.2 * chi z.2 u₀
      = ∑ y ∈ Y, sign y.1 *
          ∑ z ∈ Z, sign z.1 * (chi u₀ y.2 * chi y.2 z.2 * chi z.2 u₀) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ y ∈ Y, sign y.1 *
          ∑ w : U k, signedInd Z w * (chi u₀ y.2 * chi y.2 w * chi w u₀) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        exact WalshK4Barrier.sum_signedInd Z (fun w => chi u₀ y.2 * chi y.2 w * chi w u₀)
    _ = ∑ v : U k, signedInd Y v *
          ∑ w : U k, signedInd Z w * (chi u₀ v * chi v w * chi w u₀) :=
        WalshK4Barrier.sum_signedInd Y
          (fun v => ∑ w : U k, signedInd Z w * (chi u₀ v * chi v w * chi w u₀))
    _ = ∑ v : U k, ∑ w : U k,
          signedInd Y v * signedInd Z w * chi v w * chi u₀ (xorVec v w) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [chi_xor_right u₀ v w, chi_comm w u₀]
        ring

lemma triadDisc_eq_signedInd_sum {k : ℕ} (X Y Z : Finset (V k)) :
    triadDisc X Y Z =
      ∑ u : U k, ∑ v : U k, ∑ w : U k,
        signedInd X u * signedInd Y v * signedInd Z w * chi u v * chi v w * chi w u := by
  rw [triadDisc_eq, WalshK4Barrier.disc_eq_sum_walshPairRow]
  change ∑ u : U k, signedInd X u * walshPairRow Y Z u = _
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [walshPairRow_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [chi_xor_right u v w, chi_comm w u]
  ring

lemma convFiber_eq_sum {k : ℕ} (Y Z : Finset (V k)) (d₀ : U k) :
    convFiber Y Z d₀ =
      ∑ v : U k, signedInd Y v * signedInd Z (xorVec v d₀) * chi v (xorVec v d₀) := by
  have h1 : (∑ u : U k, walshPairRow Y Z u * chi u d₀) = convFiber Y Z d₀ * (2 ^ k : ℤ) := by
    calc (∑ u : U k, walshPairRow Y Z u * chi u d₀)
        = ∑ u : U k, (∑ d : U k, convFiber Y Z d * chi u d) * chi u d₀ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [walshPairRow_eq, WalshK4Barrier.walshPairRow_eq_sum_convFiber]; rfl
      _ = ∑ u : U k, ∑ d : U k, convFiber Y Z d * (chi u d * chi u d₀) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ d : U k, ∑ u : U k, convFiber Y Z d * (chi u d * chi u d₀) := Finset.sum_comm
      _ = ∑ d : U k, convFiber Y Z d * ∑ u : U k, chi u d * chi u d₀ := by
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ d : U k, convFiber Y Z d * (if d = d₀ then (2 ^ k : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun d _ => by rw [walsh_orth d d₀]
      _ = convFiber Y Z d₀ * (2 ^ k : ℤ) := by
          rw [Finset.sum_eq_single d₀]
          · simp
          · intro d _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ d₀) h
  have h2 : (∑ u : U k, walshPairRow Y Z u * chi u d₀) =
      (∑ v : U k, signedInd Y v * signedInd Z (xorVec v d₀) * chi v (xorVec v d₀)) *
        (2 ^ k : ℤ) := by
    calc (∑ u : U k, walshPairRow Y Z u * chi u d₀)
        = ∑ u : U k,
            (∑ v : U k, ∑ w : U k,
              signedInd Y v * signedInd Z w * chi v w * chi u (xorVec v w)) * chi u d₀ := by
          refine Finset.sum_congr rfl fun u _ => by rw [walshPairRow_eq_sum]
      _ = ∑ u : U k, ∑ v : U k, ∑ w : U k,
            (signedInd Y v * signedInd Z w * chi v w) * (chi u (xorVec v w) * chi u d₀) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ v : U k, ∑ u : U k, ∑ w : U k,
            (signedInd Y v * signedInd Z w * chi v w) * (chi u (xorVec v w) * chi u d₀) :=
          Finset.sum_comm
      _ = ∑ v : U k, ∑ w : U k, ∑ u : U k,
            (signedInd Y v * signedInd Z w * chi v w) * (chi u (xorVec v w) * chi u d₀) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : U k, ∑ w : U k,
            (signedInd Y v * signedInd Z w * chi v w) *
              (if xorVec v w = d₀ then (2 ^ k : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.mul_sum, walsh_orth (xorVec v w) d₀]
      _ = ∑ v : U k,
            (signedInd Y v * signedInd Z (xorVec v d₀) * chi v (xorVec v d₀)) * (2 ^ k : ℤ) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single (xorVec v d₀)]
          · simp [xorVec_cancel_left]
          · intro w _ hne
            have hne' : xorVec v w ≠ d₀ := fun heq => hne ((xorVec_eq_iff_eq_xorVec v w d₀).mp heq)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ (xorVec v d₀)) h
      _ = (∑ v : U k, signedInd Y v * signedInd Z (xorVec v d₀) * chi v (xorVec v d₀)) *
            (2 ^ k : ℤ) := (Finset.sum_mul _ _ _).symm
  have hpow : (2 ^ k : ℤ) ≠ 0 := pow_ne_zero k (by norm_num)
  exact mul_right_cancel₀ hpow (h1.symm.trans h2)

end SignedSupportDAG
end FwzK4WalshCocycleBarrier
