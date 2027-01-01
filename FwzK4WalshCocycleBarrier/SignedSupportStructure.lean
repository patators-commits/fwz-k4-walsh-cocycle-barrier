module

public import FwzK4WalshCocycleBarrier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import FwzK4WalshCocycleBarrier.SignedSupportBase
public import FwzK4WalshCocycleBarrier.SignedSupportClause3
public import FwzK4WalshCocycleBarrier.SignedSupportClause45

@[expose] public section

namespace FwzK4WalshCocycleBarrier

open Finset
open SignedSupportDAG
open scoped Classical

/-! ### Section 7: Clause (6) — Sharp `2^(k/2)` Ceiling & Lagrangian `walshTri` Classification -/

private lemma walshTri_pure {k : ℕ} {X Y Z : Finset (V k)}
    (hTri : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, walshTri x y z)
    (hY : Y.Nonempty) (hZ : Z.Nonempty) : IsAntipodallyPure X := by
  rcases hY with ⟨y₀, hy₀⟩
  rcases hZ with ⟨z₀, hz₀⟩
  intro x hx hanti
  have h1 := hTri x hx y₀ hy₀ z₀ hz₀
  have h2 := hTri (antipode x) hanti y₀ hy₀ z₀ hz₀
  unfold walshTri at h1 h2
  simp only [antipode, sign_not] at h2
  linarith

private lemma walshTri_diff_orth {k : ℕ} {X Y Z : Finset (V k)}
    (hTri : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, walshTri x y z)
    {x₁ x₂ : V k} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    {y₁ y₂ : V k} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    {z₀ : V k} (hz₀ : z₀ ∈ Z) :
    dot (xorVec x₁.2 x₂.2) (xorVec y₁.2 y₂.2) = false := by
  have h11 := hTri x₁ hx₁ y₁ hy₁ z₀ hz₀
  have h12 := hTri x₁ hx₁ y₂ hy₂ z₀ hz₀
  have h21 := hTri x₂ hx₂ y₁ hy₁ z₀ hz₀
  have h22 := hTri x₂ hx₂ y₂ hy₂ z₀ hz₀
  unfold walshTri at h11 h12 h21 h22
  have hprod :
      (sign x₁.1 * sign y₁.1 * sign z₀.1 * chi x₁.2 y₁.2 * chi y₁.2 z₀.2 * chi z₀.2 x₁.2) *
      (sign x₁.1 * sign y₂.1 * sign z₀.1 * chi x₁.2 y₂.2 * chi y₂.2 z₀.2 * chi z₀.2 x₁.2) *
      (sign x₂.1 * sign y₁.1 * sign z₀.1 * chi x₂.2 y₁.2 * chi y₁.2 z₀.2 * chi z₀.2 x₂.2) *
      (sign x₂.1 * sign y₂.1 * sign z₀.1 * chi x₂.2 y₂.2 * chi y₂.2 z₀.2 * chi z₀.2 x₂.2) = 1 := by
    rw [h11, h12, h21, h22]; ring
  have hchi_eq : chi (xorVec x₁.2 x₂.2) (xorVec y₁.2 y₂.2) = 1 := by
    rw [chi_xor_left, chi_xor_right, chi_xor_right]
    have hsx1 := sign_sq x₁.1; have hsx2 := sign_sq x₂.1
    have hsy1 := sign_sq y₁.1; have hsy2 := sign_sq y₂.1
    have hsz0 := sign_sq z₀.1
    have hcy1 := chi_sq y₁.2 z₀.2; have hcy2 := chi_sq y₂.2 z₀.2
    have hcx1 := chi_sq z₀.2 x₁.2; have hcx2 := chi_sq z₀.2 x₂.2
    calc chi x₁.2 y₁.2 * chi x₁.2 y₂.2 * (chi x₂.2 y₁.2 * chi x₂.2 y₂.2)
        = (sign x₁.1 * sign y₁.1 * sign z₀.1 * chi x₁.2 y₁.2 * chi y₁.2 z₀.2 * chi z₀.2 x₁.2) *
          (sign x₁.1 * sign y₂.1 * sign z₀.1 * chi x₁.2 y₂.2 * chi y₂.2 z₀.2 * chi z₀.2 x₁.2) *
          (sign x₂.1 * sign y₁.1 * sign z₀.1 * chi x₂.2 y₁.2 * chi y₁.2 z₀.2 * chi z₀.2 x₂.2) *
          (sign x₂.1 * sign y₂.1 * sign z₀.1 * chi x₂.2 y₂.2 * chi y₂.2 z₀.2 * chi z₀.2 x₂.2) := by
            have hfac :
                (sign x₁.1 ^ 2) * (sign x₂.1 ^ 2) * (sign y₁.1 ^ 2) * (sign y₂.1 ^ 2) *
                (sign z₀.1 ^ 2) ^ 2 * (chi y₁.2 z₀.2 ^ 2) * (chi y₂.2 z₀.2 ^ 2) *
                (chi z₀.2 x₁.2 ^ 2) * (chi z₀.2 x₂.2 ^ 2) = 1 := by
              rw [hsx1, hsx2, hsy1, hsy2, hsz0, hcy1, hcy2, hcx1, hcx2]; ring
            calc chi x₁.2 y₁.2 * chi x₁.2 y₂.2 * (chi x₂.2 y₁.2 * chi x₂.2 y₂.2)
                = chi x₁.2 y₁.2 * chi x₁.2 y₂.2 * (chi x₂.2 y₁.2 * chi x₂.2 y₂.2) *
                    ((sign x₁.1 ^ 2) * (sign x₂.1 ^ 2) * (sign y₁.1 ^ 2) * (sign y₂.1 ^ 2) *
                    (sign z₀.1 ^ 2) ^ 2 * (chi y₁.2 z₀.2 ^ 2) * (chi y₂.2 z₀.2 ^ 2) *
                    (chi z₀.2 x₁.2 ^ 2) * (chi z₀.2 x₂.2 ^ 2)) := by rw [hfac, mul_one]
              _ = _ := by ring
      _ = 1 := hprod
  exact (chi_eq_one_iff _ _).mp hchi_eq

private lemma clause6_bound {k : ℕ} (X Y Z : Finset (V k)) (t : ℕ)
    (hTri : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, walshTri x y z)
    (htX : t ≤ X.card) (htY : t ≤ Y.card) (htZ : t ≤ Z.card) :
    t ^ 2 ≤ 2 ^ k ∧ t ≤ 2 ^ (k / 2) := by
  by_cases ht0 : t = 0
  · subst ht0; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have hXne : X.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le ht_pos htX)
    have hYne : Y.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le ht_pos htY)
    have hZne : Z.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le ht_pos htZ)
    have hXp : IsAntipodallyPure X := walshTri_pure hTri hYne hZne
    have hYp : IsAntipodallyPure Y :=
      walshTri_pure (fun y hy z hz x hx => by
        have := hTri x hx y hy z hz
        unfold walshTri at this ⊢; linarith) hZne hXne
    rcases hXne with ⟨x₀, hx₀⟩
    rcases hYne with ⟨y₀, hy₀⟩
    rcases hZne with ⟨z₀, hz₀⟩
    let DY : Finset (U k) := coset y₀.2 (proj Y)
    let HX : Finset (U k) := perp DY
    have hDX_sub : coset x₀.2 (proj X) ⊆ HX := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases mem_proj.mp ha with ⟨bx, hbx⟩
      rw [mem_perp_iff]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      rcases mem_proj.mp hb with ⟨by', hby'⟩
      exact walshTri_diff_orth hTri hx₀ hbx hy₀ hby' hz₀
    have hDY_sub : DY ⊆ perp HX := subset_perp_perp DY
    have ht_le_HX : t ≤ HX.card := by
      calc t ≤ X.card := htX
        _ = (proj X).card := (card_proj_eq_of_pure hXp).symm
        _ = (coset x₀.2 (proj X)).card := (coset_card x₀.2 (proj X)).symm
        _ ≤ HX.card := Finset.card_le_card hDX_sub
    have ht_le_pHX : t ≤ (perp HX).card := by
      calc t ≤ Y.card := htY
        _ = (proj Y).card := (card_proj_eq_of_pure hYp).symm
        _ = DY.card := (coset_card y₀.2 (proj Y)).symm
        _ ≤ (perp HX).card := Finset.card_le_card hDY_sub
    have hdual : HX.card * (perp HX).card = 2 ^ k := subspace_dual (isSubspace_perp' DY)
    rcases dvd_two_pow ⟨(perp HX).card, hdual.symm⟩ with ⟨a, _, ha_eq⟩
    rcases dvd_two_pow ⟨HX.card, by rw [mul_comm]; exact hdual.symm⟩ with ⟨b, _, hb_eq⟩
    have hab_pow : 2 ^ (a + b) = 2 ^ k := by rw [pow_add, ← ha_eq, ← hb_eq, hdual]
    have hab : a + b = k := (Nat.pow_right_injective (by norm_num : 1 < 2)) hab_pow
    have hmin_le : min a b ≤ k / 2 := by omega
    have ht_le_pow : t ≤ 2 ^ (min a b) := by
      by_cases hle : a ≤ b
      · rw [min_eq_left hle, ← ha_eq]; exact ht_le_HX
      · rw [min_eq_right (le_of_not_ge hle), ← hb_eq]; exact ht_le_pHX
    have ht_le_half : t ≤ 2 ^ (k / 2) :=
      le_trans ht_le_pow (Nat.pow_le_pow_right (by norm_num) hmin_le)
    have ht_sq : t ^ 2 ≤ 2 ^ k := by
      calc t ^ 2 = t * t := sq t
        _ ≤ HX.card * (perp HX).card := Nat.mul_le_mul ht_le_HX ht_le_pHX
        _ = 2 ^ k := hdual
    exact ⟨ht_sq, ht_le_half⟩

private lemma clause6_max_iff {k : ℕ} (X Y Z : Finset (V k)) (t : ℕ)
    (hXc : X.card = t) (hYc : Y.card = t) (hZc : Z.card = t) (ht2 : t ^ 2 = 2 ^ k) :
    (∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, walshTri x y z) ↔
      IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
      ∃ (H : Finset (U k)) (a₀ b₀ c₀ : U k),
        IsSubspace H ∧ perp H = H ∧
        proj X = coset a₀ H ∧ proj Y = coset b₀ H ∧ proj Z = coset c₀ H ∧
        signedInd X a₀ * signedInd Y b₀ * signedInd Z c₀ *
          chi a₀ b₀ * chi b₀ c₀ * chi c₀ a₀ = 1 ∧
        (∀ u ∈ H, signedInd X (xorVec a₀ u) = signedInd X a₀ * chi (xorVec b₀ c₀) u) ∧
        (∀ u ∈ H, signedInd Y (xorVec b₀ u) = signedInd Y b₀ * chi (xorVec a₀ c₀) u) ∧
        (∀ u ∈ H, signedInd Z (xorVec c₀ u) = signedInd Z c₀ * chi (xorVec a₀ b₀) u) := by
  have ht_pos : 0 < t := by
    by_contra h0
    have h0' : t = 0 := by omega
    rw [h0'] at ht2
    simp at ht2
    exact (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)) ht2.symm
  have hXne : X.Nonempty := Finset.card_pos.mp (hXc ▸ ht_pos)
  have hYne : Y.Nonempty := Finset.card_pos.mp (hYc ▸ ht_pos)
  have hZne : Z.Nonempty := Finset.card_pos.mp (hZc ▸ ht_pos)
  constructor
  · intro hTri
    have hdisc : triadDisc X Y Z = (t : ℤ) ^ 3 := by
      rw [triadDisc_eq_triple_sum]
      calc ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
            sign x.1 * sign y.1 * sign z.1 * chi x.2 y.2 * chi y.2 z.2 * chi z.2 x.2
          = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, (1 : ℤ) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
              Finset.sum_congr rfl fun z hz => hTri x hx y hy z hz
        _ = (t : ℤ) ^ 3 := by simp [Finset.sum_const, hXc, hYc, hZc]; ring
    have hdisc_sq : triadDisc X Y Z ^ 2 =
        (X.card : ℤ) * Y.card * Z.card *
          min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k := by
      have ht2_int : (t : ℤ) ^ 2 = (2 ^ k : ℤ) := by exact_mod_cast ht2
      rw [hdisc, hXc, hYc, hZc]
      simp only [min_self]
      calc ((t : ℤ) ^ 3) ^ 2 = (t : ℤ) ^ 4 * (t : ℤ) ^ 2 := by ring
        _ = (t : ℤ) ^ 4 * (2 ^ k : ℤ) := by rw [ht2_int]
        _ = (t : ℤ) * (t : ℤ) * (t : ℤ) * (t : ℤ) * 2 ^ k := by ring
    rcases (clause4_iff X Y Z hXne hYne hZne (hXc.trans hYc.symm) (hYc.trans hZc.symm)).mp hdisc_sq
      with ⟨hXp, hYp, hZp, H, a₀, b₀, c₀, ψ, hHeven, hcoiso, _hψ, hmatch,
        hprojX, hprojY, hprojZ, hXsign, hYsign, hZsign⟩
    have hH_card : H.card = t := by
      rw [← coset_card a₀ H, ← hprojX, card_proj_eq_of_pure hXp, hXc]
    have hperp_card : (perp H).card = t := by
      have hdual : H.card * (perp H).card = 2 ^ k := subspace_dual hHeven.1
      rw [hH_card, ← ht2, sq] at hdual
      exact Nat.eq_of_mul_eq_mul_left ht_pos hdual
    have hself : perp H = H :=
      Finset.eq_of_subset_of_card_le hcoiso (by rw [hH_card, hperp_card])
    have h0H : zeroVec ∈ H := ((isSubspace_iff H).mp hHeven.1).1
    have ha₀_mem : a₀ ∈ proj X := by rw [hprojX, mem_coset, xorVec_self]; exact h0H
    have hb₀_mem : b₀ ∈ proj Y := by rw [hprojY, mem_coset, xorVec_self]; exact h0H
    have hc₀_mem : c₀ ∈ proj Z := by rw [hprojZ, mem_coset, xorVec_self]; exact h0H
    have hbase : signedInd X a₀ * signedInd Y b₀ * signedInd Z c₀ *
        chi a₀ b₀ * chi b₀ c₀ * chi c₀ a₀ = 1 := by
      rcases mem_proj.mp ha₀_mem with ⟨bx, hbx⟩
      rcases mem_proj.mp hb₀_mem with ⟨by', hby'⟩
      rcases mem_proj.mp hc₀_mem with ⟨bz, hbz⟩
      have h1 := signedInd_of_mem_pure hXp hbx
      have h2 := signedInd_of_mem_pure hYp hby'
      have h3 := signedInd_of_mem_pure hZp hbz
      dsimp at h1 h2 h3
      rw [h1, h2, h3]
      exact hTri (bx, a₀) hbx (by', b₀) hby' (bz, c₀) hbz
    have hψ_lin : ∀ u ∈ H, ψ u = chi a₀ u * chi b₀ u * chi c₀ u := by
      intro u hu
      have hu' : u ∈ perp H := hself.symm ▸ hu
      rw [hmatch u hu', chi_xor_left, chi_xor_left]
      ring
    refine ⟨hXp, hYp, hZp, H, a₀, b₀, c₀, hHeven.1, hself, hprojX, hprojY, hprojZ, hbase,
      fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · rw [hXsign u hu, hψ_lin u hu, chi_xor_left]
      have hca : chi a₀ u * chi a₀ u = 1 := chi_mul_self a₀ u
      calc signedInd X a₀ * (chi a₀ u * chi b₀ u * chi c₀ u) * chi a₀ u
          = signedInd X a₀ * (chi b₀ u * chi c₀ u) * (chi a₀ u * chi a₀ u) := by ring
        _ = signedInd X a₀ * (chi b₀ u * chi c₀ u) := by rw [hca, mul_one]
    · rw [hYsign u hu, hψ_lin u hu, chi_xor_left]
      have hcb : chi b₀ u * chi b₀ u = 1 := chi_mul_self b₀ u
      calc signedInd Y b₀ * (chi a₀ u * chi b₀ u * chi c₀ u) * chi b₀ u
          = signedInd Y b₀ * (chi a₀ u * chi c₀ u) * (chi b₀ u * chi b₀ u) := by ring
        _ = signedInd Y b₀ * (chi a₀ u * chi c₀ u) := by rw [hcb, mul_one]
    · rw [hZsign u hu, hψ_lin u hu, chi_xor_left]
      have hcc : chi c₀ u * chi c₀ u = 1 := chi_mul_self c₀ u
      calc signedInd Z c₀ * (chi a₀ u * chi b₀ u * chi c₀ u) * chi c₀ u
          = signedInd Z c₀ * (chi a₀ u * chi b₀ u) * (chi c₀ u * chi c₀ u) := by ring
        _ = signedInd Z c₀ * (chi a₀ u * chi b₀ u) := by rw [hcc, mul_one]
  · rintro ⟨hXp, hYp, hZp, H, a₀, b₀, c₀, _hHsub, hself, hprojX, hprojY, hprojZ, hbase,
      hXlin, hYlin, hZlin⟩
    intro x hx y hy z hz
    have hxu : x.2 ∈ coset a₀ H := hprojX ▸ Finset.mem_image_of_mem Prod.snd hx
    have hyv : y.2 ∈ coset b₀ H := hprojY ▸ Finset.mem_image_of_mem Prod.snd hy
    have hzw : z.2 ∈ coset c₀ H := hprojZ ▸ Finset.mem_image_of_mem Prod.snd hz
    rcases Finset.mem_image.mp hxu with ⟨u, hu, hxu_eq⟩
    rcases Finset.mem_image.mp hyv with ⟨v, hv, hyv_eq⟩
    rcases Finset.mem_image.mp hzw with ⟨w, hw, hzw_eq⟩
    have hsx : sign x.1 = signedInd X a₀ * chi (xorVec b₀ c₀) u := by
      rw [← signedInd_of_mem_pure hXp hx, ← hxu_eq, hXlin u hu]
    have hsy : sign y.1 = signedInd Y b₀ * chi (xorVec a₀ c₀) v := by
      rw [← signedInd_of_mem_pure hYp hy, ← hyv_eq, hYlin v hv]
    have hsz : sign z.1 = signedInd Z c₀ * chi (xorVec a₀ b₀) w := by
      rw [← signedInd_of_mem_pure hZp hz, ← hzw_eq, hZlin w hw]
    have hchi_uv : chi u v = 1 :=
      (chi_eq_one_iff u v).mpr ((mem_perp_iff u H).mp (hself.symm ▸ hu) v hv)
    have hchi_vw : chi v w = 1 :=
      (chi_eq_one_iff v w).mpr ((mem_perp_iff v H).mp (hself.symm ▸ hv) w hw)
    have hchi_wu : chi w u = 1 :=
      (chi_eq_one_iff w u).mpr ((mem_perp_iff w H).mp (hself.symm ▸ hw) u hu)
    unfold walshTri
    rw [hsx, hsy, hsz, ← hxu_eq, ← hyv_eq, ← hzw_eq]
    rw [chi_xor_left b₀ c₀ u, chi_xor_left a₀ c₀ v, chi_xor_left a₀ b₀ w]
    rw [chi_xor_left a₀ u, chi_xor_right a₀ b₀ v, chi_xor_right u b₀ v]
    rw [chi_xor_left b₀ v, chi_xor_right b₀ c₀ w, chi_xor_right v c₀ w]
    rw [chi_xor_left c₀ w, chi_xor_right c₀ a₀ u, chi_xor_right w a₀ u]
    rw [hchi_uv, hchi_vw, hchi_wu, chi_comm u b₀, chi_comm v c₀, chi_comm w a₀]
    have h1 := chi_mul_self b₀ u; have h2 := chi_mul_self c₀ u
    have h3 := chi_mul_self a₀ v; have h4 := chi_mul_self c₀ v
    have h5 := chi_mul_self a₀ w; have h6 := chi_mul_self b₀ w
    calc signedInd X a₀ * (chi b₀ u * chi c₀ u) *
          (signedInd Y b₀ * (chi a₀ v * chi c₀ v)) *
          (signedInd Z c₀ * (chi a₀ w * chi b₀ w)) *
          (chi a₀ b₀ * chi a₀ v * (chi b₀ u * 1)) *
          (chi b₀ c₀ * chi b₀ w * (chi c₀ v * 1)) *
          (chi c₀ a₀ * chi c₀ u * (chi a₀ w * 1))
        = (signedInd X a₀ * signedInd Y b₀ * signedInd Z c₀ *
            chi a₀ b₀ * chi b₀ c₀ * chi c₀ a₀) *
          (chi b₀ u * chi b₀ u) * (chi c₀ u * chi c₀ u) *
          (chi a₀ v * chi a₀ v) * (chi c₀ v * chi c₀ v) *
          (chi a₀ w * chi a₀ w) * (chi b₀ w * chi b₀ w) := by ring
      _ = 1 := by rw [hbase, h1, h2, h3, h4, h5, h6]; ring

/-! ### Section 8: Main Theorem -/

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    exact ⟨WalshK4Barrier.walsh_box_discrepancy_le A B,
      fun ha hb => WalshK4Barrier.walsh_box_extremizer_iff ha hb⟩
  · intro X Y Z
    exact WalshK4Barrier.disc_discrepancy_le X Y Z
  · intro X Y Z hX hY hZ hYZ
    exact clause3_iff X Y Z hX hY hZ hYZ
  · intro X Y Z hX hY hZ hXY hYZ
    exact clause4_iff X Y Z hX hY hZ hXY hYZ
  · intro s hs
    exact clause5_iff k s hs
  · exact ⟨fun X Y Z t hTri htX htY htZ => clause6_bound X Y Z t hTri htX htY htZ,
      fun X Y Z t hXc hYc hZc ht2 => clause6_max_iff X Y Z t hXc hYc hZc ht2⟩

end FwzK4WalshCocycleBarrier
