module

public import FwzK4WalshCocycleBarrier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import FwzK4WalshCocycleBarrier.SignedSupportBase
public import FwzK4WalshCocycleBarrier.SignedSupportClause3

@[expose] public section

namespace FwzK4WalshCocycleBarrier
namespace SignedSupportDAG

open Finset
open scoped Classical

/-! ### Section 5: Clause (4) — Equal-Cardinality Co-Isotropic Classification -/

noncomputable def quadGauss {k : ℕ} (H : Finset (U k)) (ψ : U k → ℤ) (x : U k) : ℤ :=
  ∑ t ∈ H, ψ t * chi x t

lemma quadGauss_sq {k : ℕ} {H : Finset (U k)} {ψ : U k → ℤ}
    (hHeven : IsEvenSubspace H) (hψ : IsQuadraticCocycle H ψ) (x : U k) :
    quadGauss H ψ x ^ 2 = (H.card : ℤ) * ∑ s ∈ H ∩ perp H, ψ s * chi x s := by
  unfold quadGauss
  calc (∑ t ∈ H, ψ t * chi x t) ^ 2
      = (∑ t ∈ H, ψ t * chi x t) * (∑ u ∈ H, ψ u * chi x u) := sq _
    _ = ∑ t ∈ H, ∑ u ∈ H, ψ t * ψ u * chi x t * chi x u := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ t ∈ H, ∑ s ∈ H,
          ψ t * ψ (xorVec t s) * chi x t * chi x (xorVec t s) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        exact (sum_subspace_shift hHeven.1 ht
          (fun u => ψ t * ψ u * chi x t * chi x u)).symm
    _ = ∑ t ∈ H, ∑ s ∈ H, ψ s * chi x s * chi s t := by
        refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
        rw [hψ.2 t ht s hs, chi_xor_right x t s, chi_comm t s]
        have hψsq : ψ t * ψ t = 1 := by
          rcases hψ.1 t ht with h | h <;> simp [h]
        have hcsq : chi x t * chi x t = 1 := chi_mul_self x t
        calc ψ t * (ψ t * ψ s * chi s t) * chi x t * (chi x t * chi x s)
            = ψ s * chi x s * chi s t * (ψ t * ψ t) * (chi x t * chi x t) := by
                ring
          _ = ψ s * chi x s * chi s t := by rw [hψsq, hcsq]; ring
    _ = ∑ s ∈ H, ∑ t ∈ H, ψ s * chi x s * chi s t := Finset.sum_comm
    _ = ∑ s ∈ H, ψ s * chi x s * WalshK4Barrier.row H s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
        rfl
    _ = ∑ s ∈ H, if s ∈ perp H then (H.card : ℤ) * (ψ s * chi x s) else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have hperp_mem : (s ∈ WalshK4Barrier.perp H) ↔ s ∈ perp H :=
          (WalshK4Barrier.mp s H).trans (mem_perp_iff s H).symm
        rw [WalshK4Barrier.row_sub hHeven.1 s]
        simp only [hperp_mem]
        split_ifs <;> ring
    _ = ∑ s ∈ H.filter (fun s => s ∈ perp H), (H.card : ℤ) * (ψ s * chi x s) :=
        (Finset.sum_filter _ _).symm
    _ = (H.card : ℤ) * ∑ s ∈ H ∩ perp H, ψ s * chi x s := by
        have hfi : H.filter (fun s => s ∈ perp H) = H ∩ perp H := by
          ext s
          simp [Finset.mem_filter, Finset.mem_inter]
        rw [hfi, Finset.mul_sum]

lemma quadGauss_sq_eq_pow_iff {k : ℕ} {H : Finset (U k)} {ψ : U k → ℤ}
    (hHeven : IsEvenSubspace H) (hψ : IsQuadraticCocycle H ψ) (x : U k) :
    quadGauss H ψ x ^ 2 = (2 ^ k : ℤ) ↔
      perp H ⊆ H ∧ ∀ s ∈ perp H, ψ s = chi x s := by
  have hdual_int : (H.card : ℤ) * ((perp H).card : ℤ) = (2 ^ k : ℤ) := by
    exact_mod_cast subspace_dual hHeven.1
  have hHpos : (0 : ℤ) < (H.card : ℤ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨zeroVec, ((isSubspace_iff H).mp hHeven.1).1⟩
  constructor
  · intro heq
    rw [quadGauss_sq hHeven hψ x, ← hdual_int] at heq
    have hsum_eq : (∑ s ∈ H ∩ perp H, ψ s * chi x s) = ((perp H).card : ℤ) :=
      mul_left_cancel₀ (ne_of_gt hHpos) heq
    have hterm_le : ∀ s ∈ H ∩ perp H, ψ s * chi x s ≤ 1 := by
      intro s hs
      rcases hψ.1 s (Finset.mem_inter.mp hs).1 with h1 | h1 <;>
        rcases chi_cases' x s with h2 | h2 <;> simp [h1, h2]
    have hsum_le_inter :
        (∑ s ∈ H ∩ perp H, ψ s * chi x s) ≤ ((H ∩ perp H).card : ℤ) := by
      calc (∑ s ∈ H ∩ perp H, ψ s * chi x s)
          ≤ ∑ _s ∈ H ∩ perp H, (1 : ℤ) := Finset.sum_le_sum hterm_le
        _ = ((H ∩ perp H).card : ℤ) := by simp
    have hinter_le_perp : (H ∩ perp H).card ≤ (perp H).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hinter_eq_card : (perp H).card ≤ (H ∩ perp H).card := by
      have : ((perp H).card : ℤ) ≤ ((H ∩ perp H).card : ℤ) := by linarith
      exact_mod_cast this
    have hinter_eq : H ∩ perp H = perp H :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hinter_eq_card
    have hsub : perp H ⊆ H := by
      intro s hs
      rw [← hinter_eq] at hs
      exact (Finset.mem_inter.mp hs).1
    have hsum_ones :
        (∑ s ∈ perp H, ψ s * chi x s) = ∑ _s ∈ perp H, (1 : ℤ) := by
      rw [← hinter_eq, hsum_eq]
      simp [hinter_eq]
    have hall_one : ∀ s ∈ perp H, ψ s * chi x s = 1 :=
      (Finset.sum_eq_sum_iff_of_le
        (fun s hs => hterm_le s (hinter_eq.symm ▸ hs))).mp hsum_ones
    refine ⟨hsub, fun s hs => ?_⟩
    have hcsq : chi x s * chi x s = 1 := chi_mul_self x s
    calc ψ s = (ψ s * chi x s) * chi x s := by rw [mul_assoc, hcsq, mul_one]
      _ = 1 * chi x s := by rw [hall_one s hs]
      _ = chi x s := one_mul _
  · rintro ⟨hsub, hmatch⟩
    rw [quadGauss_sq hHeven hψ x]
    have hinter : H ∩ perp H = perp H := Finset.inter_eq_right.mpr hsub
    rw [hinter]
    calc (H.card : ℤ) * ∑ s ∈ perp H, ψ s * chi x s
        = (H.card : ℤ) * ∑ _s ∈ perp H, (1 : ℤ) := by
          congr 1
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [hmatch s hs, chi_mul_self]
      _ = (H.card : ℤ) * ((perp H).card : ℤ) := by simp
      _ = (2 ^ k : ℤ) := hdual_int

lemma signedWalsh_of_single_coset {k : ℕ} {Z : Finset (V k)}
    {H : Finset (U k)} {c₀ : U k} {ψ : U k → ℤ}
    (hprojZ : proj Z = coset c₀ H)
    (hZsign : ∀ t ∈ H,
      signedInd Z (xorVec c₀ t) = signedInd Z c₀ * ψ t * chi c₀ t)
    (w : U k) :
    signedWalsh Z w =
      signedInd Z c₀ * chi w c₀ * quadGauss H ψ (xorVec w c₀) := by
  rw [signedWalsh_eq_sum_proj, hprojZ, sum_coset]
  unfold quadGauss
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [hZsign t ht, chi_xor_right w c₀ t, chi_xor_left w c₀ t]
  ring

lemma clause4_iff {k : ℕ} (X Y Z : Finset (V k))
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hZne : Z.Nonempty)
    (hXY : X.card = Y.card) (hYZ : Y.card = Z.card) :
    triadDisc X Y Z ^ 2 =
      (X.card : ℤ) * Y.card * Z.card *
        min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k ↔
      IsAntipodallyPure X ∧ IsAntipodallyPure Y ∧ IsAntipodallyPure Z ∧
      ∃ (H : Finset (U k)) (a₀ b₀ c₀ : U k) (ψ : U k → ℤ),
        IsEvenSubspace H ∧ perp H ⊆ H ∧ IsQuadraticCocycle H ψ ∧
        (∀ s ∈ perp H, ψ s = chi (xorVec a₀ (xorVec b₀ c₀)) s) ∧
        proj X = coset a₀ H ∧ proj Y = coset b₀ H ∧ proj Z = coset c₀ H ∧
        (∀ t ∈ H, signedInd X (xorVec a₀ t) = signedInd X a₀ * ψ t * chi a₀ t) ∧
        (∀ t ∈ H, signedInd Y (xorVec b₀ t) = signedInd Y b₀ * ψ t * chi b₀ t) ∧
        (∀ t ∈ H, signedInd Z (xorVec c₀ t) = signedInd Z c₀ * ψ t * chi c₀ t) := by
  have hmin :
      min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) = (Y.card : ℤ) := by
    simp [hXY, hYZ]
  rw [hmin]
  constructor
  · intro heq
    have h3 := (clause3_iff X Y Z hXne hYne hZne (le_of_eq hYZ)).mp heq
    rcases h3 with
      ⟨hXp, hYp, hZp, H, b₀, ψ, σ, M, hHeven, hψ, hb₀, hYsub, hZcoset,
        hXcoset, _hHX, hHZ, hYsign, hZsign, hXsign, hσ, _hMpos, _hMdvd,
        hXM, hwalsh⟩
    have hH_ge_Y : Y.card ≤ H.card := by
      calc Y.card = (proj Y).card := (card_proj_eq_of_pure hYp).symm
        _ ≤ (coset b₀ H).card := Finset.card_le_card hYsub
        _ = H.card := coset_card b₀ H
    have hH_le_Z : H.card ≤ Z.card :=
      Nat.le_of_dvd (Finset.card_pos.mpr hZne) hHZ
    have hH_eq_Y : H.card = Y.card := by omega
    have hH_eq_X : H.card = X.card := by omega
    have hH_eq_Z : H.card = Z.card := by omega
    have hprojY : proj Y = coset b₀ H := by
      refine Finset.eq_of_subset_of_card_le hYsub ?_
      rw [coset_card, card_proj_eq_of_pure hYp, hH_eq_Y]
    rcases proj_nonempty_iff.mpr hXne with ⟨a₀, ha₀⟩
    rcases proj_nonempty_iff.mpr hZne with ⟨c₀, hc₀⟩
    have hprojX : proj X = coset a₀ H := by
      have hsub : coset a₀ H ⊆ proj X := by
        intro x hx
        have hmem := mem_coset.mp hx
        have := hXcoset a₀ ha₀ (xorVec a₀ x) hmem
        simpa [xorVec_cancel_left] using this
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [coset_card, card_proj_eq_of_pure hXp, hH_eq_X]
    have hprojZ : proj Z = coset c₀ H := by
      have hsub : coset c₀ H ⊆ proj Z := by
        intro x hx
        have hmem := mem_coset.mp hx
        have := hZcoset c₀ hc₀ (xorVec c₀ x) hmem
        simpa [xorVec_cancel_left] using this
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [coset_card, card_proj_eq_of_pure hZp, hH_eq_Z]
    have hXsign' : ∀ t ∈ H,
        signedInd X (xorVec a₀ t) = signedInd X a₀ * ψ t * chi a₀ t :=
      fun t ht => hXsign a₀ ha₀ t ht
    have hZsign' : ∀ t ∈ H,
        signedInd Z (xorVec c₀ t) = signedInd Z c₀ * ψ t * chi c₀ t :=
      fun t ht => hZsign c₀ hc₀ t ht
    have hYsign' : ∀ t ∈ H,
        signedInd Y (xorVec b₀ t) = signedInd Y b₀ * ψ t * chi b₀ t := by
      intro t ht
      have hmem : xorVec b₀ t ∈ proj Y := by
        rw [hprojY, mem_coset, xorVec_cancel_left]
        exact ht
      have h := hYsign (xorVec b₀ t) hmem
      have hbt : xorVec (xorVec b₀ t) b₀ = t := by
        rw [xorVec_comm b₀ t, xorVec_cancel_right]
      simpa [hbt] using h
    have hMsq : M ^ 2 = 2 ^ k := by
      have hxpos : 0 < X.card := Finset.card_pos.mpr hXne
      have hXZ : X.card = Z.card := by omega
      rw [hXZ] at hXM
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Z.card) hXM
    have hw_a₀ := hwalsh a₀
    rw [signedWalsh_of_single_coset hprojZ hZsign' (xorVec a₀ b₀),
      xorVec_assoc] at hw_a₀
    have hqg_sq :
        quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) ^ 2 = (2 ^ k : ℤ) := by
      have hZ0sq : signedInd Z c₀ ^ 2 = 1 :=
        signedInd_sq_eq_one_of_mem_pure hZp hc₀
      have hX0sq : signedInd X a₀ ^ 2 = 1 :=
        signedInd_sq_eq_one_of_mem_pure hXp ha₀
      have hσsq : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
      have hch1 : chi (xorVec a₀ b₀) c₀ ^ 2 = 1 := chi_sq _ _
      have hch2 : chi a₀ b₀ ^ 2 = 1 := chi_sq _ _
      have hsq : (signedInd Z c₀ * chi (xorVec a₀ b₀) c₀ *
            quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀))) ^ 2 =
          (σ * (M : ℤ) * chi a₀ b₀ * signedInd X a₀) ^ 2 :=
        congrArg (· ^ 2) hw_a₀
      have hMsq_int : (M : ℤ) ^ 2 = (2 ^ k : ℤ) := by exact_mod_cast hMsq
      calc quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) ^ 2
          = signedInd Z c₀ ^ 2 * chi (xorVec a₀ b₀) c₀ ^ 2 *
              quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) ^ 2 := by
                rw [hZ0sq, hch1]
                ring
        _ = (signedInd Z c₀ * chi (xorVec a₀ b₀) c₀ *
              quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀))) ^ 2 := by ring
        _ = (σ * (M : ℤ) * chi a₀ b₀ * signedInd X a₀) ^ 2 := hsq
        _ = σ ^ 2 * (M : ℤ) ^ 2 * chi a₀ b₀ ^ 2 * signedInd X a₀ ^ 2 := by
              ring
        _ = (2 ^ k : ℤ) := by rw [hσsq, hMsq_int, hch2, hX0sq]; ring
    rcases (quadGauss_sq_eq_pow_iff hHeven hψ
      (xorVec a₀ (xorVec b₀ c₀))).mp hqg_sq with ⟨hcoiso, hmatch⟩
    exact ⟨hXp, hYp, hZp, H, a₀, b₀, c₀, ψ, hHeven, hcoiso, hψ, hmatch,
      hprojX, hprojY, hprojZ, hXsign', hYsign', hZsign'⟩
  · rintro ⟨hXp, hYp, hZp, H, a₀, b₀, c₀, ψ, hHeven, hcoiso, hψ, hmatch,
      hprojX, hprojY, hprojZ, hXsign, hYsign, hZsign⟩
    have h0H : zeroVec ∈ H := ((isSubspace_iff H).mp hHeven.1).1
    have ha₀ : a₀ ∈ proj X := by
      rw [hprojX, mem_coset, xorVec_self]
      exact h0H
    have hb₀ : b₀ ∈ proj Y := by
      rw [hprojY, mem_coset, xorVec_self]
      exact h0H
    have hc₀ : c₀ ∈ proj Z := by
      rw [hprojZ, mem_coset, xorVec_self]
      exact h0H
    have hH_eq_X : H.card = X.card := by
      rw [← card_proj_eq_of_pure hXp, hprojX, coset_card]
    have hH_eq_Y : H.card = Y.card := by
      rw [← card_proj_eq_of_pure hYp, hprojY, coset_card]
    have hH_eq_Z : H.card = Z.card := by
      rw [← card_proj_eq_of_pure hZp, hprojZ, coset_card]
    let K₀ : ℤ := signedInd X a₀ * signedInd Y b₀ * signedInd Z c₀ *
      chi a₀ b₀ * chi b₀ c₀ * chi c₀ a₀
    have hK₀_sq : K₀ ^ 2 = 1 := by
      have h1 := signedInd_sq_eq_one_of_mem_pure hXp ha₀
      have h2 := signedInd_sq_eq_one_of_mem_pure hYp hb₀
      have h3 := signedInd_sq_eq_one_of_mem_pure hZp hc₀
      have h4 := chi_sq a₀ b₀
      have h5 := chi_sq b₀ c₀
      have h6 := chi_sq c₀ a₀
      calc K₀ ^ 2 = signedInd X a₀ ^ 2 * signedInd Y b₀ ^ 2 * signedInd Z c₀ ^ 2 *
            chi a₀ b₀ ^ 2 * chi b₀ c₀ ^ 2 * chi c₀ a₀ ^ 2 := by
              simp only [K₀]
              ring
        _ = 1 := by rw [h1, h2, h3, h4, h5, h6]; ring
    have hadd := ((isSubspace_iff H).mp hHeven.1).2
    have hdisc : triadDisc X Y Z =
        K₀ * (H.card : ℤ) ^ 2 * quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) := by
      rw [triadDisc_eq_signedInd_sum]
      rw [sum_eq_sum_proj X _ (fun u hu => by
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
        rw [signedInd_eq_zero_of_not_mem_proj hu]
        ring)]
      calc ∑ u ∈ proj X, ∑ v : U k, ∑ w : U k,
            signedInd X u * signedInd Y v * signedInd Z w *
              chi u v * chi v w * chi w u
          = ∑ u ∈ proj X, ∑ v ∈ proj Y, ∑ w ∈ proj Z,
              signedInd X u * signedInd Y v * signedInd Z w *
                chi u v * chi v w * chi w u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [sum_eq_sum_proj Y _ (fun v hv => by
              refine Finset.sum_eq_zero fun w _ => ?_
              rw [signedInd_eq_zero_of_not_mem_proj hv]
              ring)]
            refine Finset.sum_congr rfl fun v _ => ?_
            exact sum_eq_sum_proj Z _ (fun w hw => by
              rw [signedInd_eq_zero_of_not_mem_proj hw]
              ring)
        _ = ∑ t₁ ∈ H, ∑ t₂ ∈ H, ∑ t₃ ∈ H,
              signedInd X (xorVec a₀ t₁) * signedInd Y (xorVec b₀ t₂) *
                signedInd Z (xorVec c₀ t₃) *
                chi (xorVec a₀ t₁) (xorVec b₀ t₂) *
                chi (xorVec b₀ t₂) (xorVec c₀ t₃) *
                chi (xorVec c₀ t₃) (xorVec a₀ t₁) := by
            rw [hprojX, hprojY, hprojZ, sum_coset]
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [sum_coset]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            exact sum_coset _
        _ = ∑ t₁ ∈ H, ∑ t₂ ∈ H, ∑ t₃ ∈ H,
              K₀ * (ψ (xorVec (xorVec t₁ t₂) t₃) *
                chi (xorVec a₀ (xorVec b₀ c₀)) (xorVec (xorVec t₁ t₂) t₃)) := by
            refine Finset.sum_congr rfl fun t₁ ht₁ =>
              Finset.sum_congr rfl fun t₂ ht₂ =>
                Finset.sum_congr rfl fun t₃ ht₃ => ?_
            have ht₁₂ : xorVec t₁ t₂ ∈ H := hadd t₁ ht₁ t₂ ht₂
            rw [hXsign t₁ ht₁, hYsign t₂ ht₂, hZsign t₃ ht₃,
              hψ.2 (xorVec t₁ t₂) ht₁₂ t₃ ht₃, hψ.2 t₁ ht₁ t₂ ht₂]
            rw [chi_xor_left a₀ t₁, chi_xor_right a₀ b₀ t₂,
              chi_xor_right t₁ b₀ t₂]
            rw [chi_xor_left b₀ t₂, chi_xor_right b₀ c₀ t₃,
              chi_xor_right t₂ c₀ t₃]
            rw [chi_xor_left c₀ t₃, chi_xor_right c₀ a₀ t₁,
              chi_xor_right t₃ a₀ t₁]
            rw [chi_xor_left t₁ t₂ t₃]
            rw [chi_xor_right (xorVec a₀ (xorVec b₀ c₀)) (xorVec t₁ t₂) t₃,
              chi_xor_right (xorVec a₀ (xorVec b₀ c₀)) t₁ t₂]
            rw [chi_xor_left a₀ (xorVec b₀ c₀) t₁, chi_xor_left b₀ c₀ t₁]
            rw [chi_xor_left a₀ (xorVec b₀ c₀) t₂, chi_xor_left b₀ c₀ t₂]
            rw [chi_xor_left a₀ (xorVec b₀ c₀) t₃, chi_xor_left b₀ c₀ t₃]
            rw [chi_comm t₁ b₀, chi_comm t₂ c₀, chi_comm t₃ a₀, chi_comm t₃ t₁]
            simp only [K₀]
            ring
        _ = ∑ t₁ ∈ H, ∑ t₂ ∈ H,
              K₀ * quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) := by
            refine Finset.sum_congr rfl fun t₁ ht₁ =>
              Finset.sum_congr rfl fun t₂ ht₂ => ?_
            have ht₁₂ : xorVec t₁ t₂ ∈ H := hadd t₁ ht₁ t₂ ht₂
            rw [sum_subspace_shift hHeven.1 ht₁₂
              (fun s => K₀ * (ψ s * chi (xorVec a₀ (xorVec b₀ c₀)) s)),
              ← Finset.mul_sum]
            rfl
        _ = K₀ * (H.card : ℤ) ^ 2 *
              quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
    have hqg_sq :
        quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) ^ 2 = (2 ^ k : ℤ) :=
      (quadGauss_sq_eq_pow_iff hHeven hψ
        (xorVec a₀ (xorVec b₀ c₀))).mpr ⟨hcoiso, hmatch⟩
    calc triadDisc X Y Z ^ 2
        = K₀ ^ 2 * (H.card : ℤ) ^ 4 *
            quadGauss H ψ (xorVec a₀ (xorVec b₀ c₀)) ^ 2 := by
          rw [hdisc]
          ring
      _ = 1 * (H.card : ℤ) ^ 4 * (2 ^ k : ℤ) := by rw [hK₀_sq, hqg_sq]
      _ = (X.card : ℤ) * Y.card * Z.card * Y.card * 2 ^ k := by
          rw [← hH_eq_X, ← hH_eq_Y, ← hH_eq_Z]
          ring

/-! ### Section 6: Clause (5) — Exact Realizable Size Spectrum -/

def allOnes (k : ℕ) : U k := fun _ => true

lemma dot_allOnes_eq_self {k : ℕ} (x : U k) : dot x (allOnes k) = dot x x := by
  have hnat : dotNat x (allOnes k) = dotNat x x := by
    unfold dotNat allOnes
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> rfl
  unfold dot
  rw [hnat]

lemma dotNat_allOnes (k : ℕ) : dotNat (allOnes k) (allOnes k) = k := by
  unfold dotNat allOnes
  simp

lemma neg_one_pow_eq_sign_mod (n : ℕ) :
    ((-1 : ℤ) ^ n) = sign (decide (n % 2 = 1)) := by
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, sign]
  · simp [h1, sign]

lemma chi_eq_neg_one_pow {k : ℕ} (x y : U k) :
    chi x y = (-1 : ℤ) ^ (dotNat x y) :=
  (neg_one_pow_eq_sign_mod (dotNat x y)).symm

lemma wt_xor_add_two_dotNat {k : ℕ} (s t : U k) :
    dotNat (xorVec s t) (xorVec s t) + 2 * dotNat s t =
      dotNat s s + dotNat t t := by
  unfold dotNat xorVec
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s i <;> cases t i <;> rfl

def finEvenEquiv {k m : ℕ} (hk : k = 2 * m) : Fin m × Bool ≃ Fin k where
  toFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
  left_inv := by
    rintro ⟨⟨j, hj⟩, b⟩
    cases b
    · apply Prod.ext
      · apply Fin.ext
        dsimp
        omega
      · dsimp
        simp [show (2 * j + 0) % 2 ≠ 1 by omega]
    · apply Prod.ext
      · apply Fin.ext
        dsimp
        omega
      · dsimp
        simp [show (2 * j + 1) % 2 = 1 by omega]
  right_inv := by
    rintro ⟨i, hi⟩
    apply Fin.ext
    dsimp
    by_cases h : i % 2 = 1
    · simp [h]
      omega
    · simp [h]
      omega

lemma sum_fin_even {k m : ℕ} (hk : k = 2 * m) (g : Fin k → ℕ) :
    (∑ i : Fin k, g i) =
      ∑ j : Fin m, (g ⟨2 * j.1, by omega⟩ + g ⟨2 * j.1 + 1, by omega⟩) := by
  rw [← Fintype.sum_equiv (finEvenEquiv hk)
    (fun p => g (finEvenEquiv hk p)) g (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]
  simp [finEvenEquiv]

noncomputable def liftSigned {k : ℕ} (S : Finset (U k)) (f : U k → ℤ) :
    Finset (V k) :=
  S.image (fun u => (decide (f u = -1), u))

lemma liftSigned_pure {k : ℕ} (S : Finset (U k)) (f : U k → ℤ) :
    IsAntipodallyPure (liftSigned S f) := by
  intro x hx hanti
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hanti with ⟨v, _, hv⟩
  simp only [antipode, Prod.mk.injEq] at hv
  rcases hv with ⟨hb, rfl⟩
  exact Bool.not_ne_self _ hb.symm

lemma proj_liftSigned {k : ℕ} (S : Finset (U k)) (f : U k → ℤ) :
    proj (liftSigned S f) = S := by
  unfold proj liftSigned
  rw [Finset.image_image]
  change S.image (id : U k → U k) = S
  exact Finset.image_id

lemma card_liftSigned {k : ℕ} (S : Finset (U k)) (f : U k → ℤ) :
    (liftSigned S f).card = S.card := by
  rw [← card_proj_eq_of_pure (liftSigned_pure S f), proj_liftSigned]

lemma signedInd_liftSigned {k : ℕ} {S : Finset (U k)} {f : U k → ℤ}
    (hf : ∀ u ∈ S, f u = 1 ∨ f u = -1) {u : U k} (hu : u ∈ S) :
    signedInd (liftSigned S f) u = f u := by
  have hmem : (decide (f u = -1), u) ∈ liftSigned S f :=
    Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have h := signedInd_of_mem_pure (liftSigned_pure S f) hmem
  dsimp at h
  rw [h]
  rcases hf u hu with h1 | hm1
  · simp [h1, sign]
  · simp [hm1, sign]

lemma clause5_iff (k : ℕ) (s : ℕ) (hs_pos : 0 < s) :
    (∃ X Y Z : Finset (V k),
        X.card = s ∧ Y.card = s ∧ Z.card = s ∧
        triadDisc X Y Z ^ 2 = (s : ℤ) ^ 4 * 2 ^ k) ↔
      2 ∣ k ∧ ∃ d : ℕ, s = 2 ^ d ∧ k / 2 ≤ d ∧ d ≤ k ∧ (k = 0 ∨ d < k) := by
  constructor
  · rintro ⟨X, Y, Z, hXc, hYc, hZc, hdisc⟩
    have hXne : X.Nonempty := Finset.card_pos.mp (hXc ▸ hs_pos)
    have hYne : Y.Nonempty := Finset.card_pos.mp (hYc ▸ hs_pos)
    have hZne : Z.Nonempty := Finset.card_pos.mp (hZc ▸ hs_pos)
    have hXY : X.card = Y.card := hXc.trans hYc.symm
    have hYZ : Y.card = Z.card := hYc.trans hZc.symm
    have hdisc' : triadDisc X Y Z ^ 2 =
        (X.card : ℤ) * Y.card * Z.card *
          min (X.card : ℤ) (min (Y.card : ℤ) (Z.card : ℤ)) * 2 ^ k := by
      rw [hdisc, hXc, hYc, hZc]
      simp
      ring
    rcases (clause4_iff X Y Z hXne hYne hZne hXY hYZ).mp hdisc' with
      ⟨hXp, _hYp, _hZp, H, a₀, _b₀, _c₀, _ψ, hHeven, hcoiso, _hψ, _hmatch,
        hprojX, _hprojY, _hprojZ, _⟩
    have hH_card : H.card = s := by
      rw [← coset_card a₀ H, ← hprojX, card_proj_eq_of_pure hXp, hXc]
    have hallOnes_perp : allOnes k ∈ perp H := by
      rw [mem_perp_iff]
      intro t ht
      rw [dot_comm, dot_allOnes_eq_self]
      exact hHeven.2 t ht
    have hallOnes_H : allOnes k ∈ H := hcoiso hallOnes_perp
    have hdot_all : dot (allOnes k) (allOnes k) = false :=
      hHeven.2 (allOnes k) hallOnes_H
    have h2k : 2 ∣ k := by
      unfold dot at hdot_all
      rw [dotNat_allOnes] at hdot_all
      have hmod : k % 2 ≠ 1 := by simpa using hdot_all
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hdual : H.card * (perp H).card = 2 ^ k := subspace_dual hHeven.1
    rcases dvd_two_pow ⟨(perp H).card, hdual.symm⟩ with ⟨d, hd_le, hH_pow⟩
    have hs_pow : s = 2 ^ d := hH_card.symm.trans hH_pow
    have hperp_le : (perp H).card ≤ H.card := Finset.card_le_card hcoiso
    have hpow_le : 2 ^ k ≤ 2 ^ (2 * d) := by
      calc 2 ^ k = H.card * (perp H).card := hdual.symm
        _ ≤ H.card * H.card := Nat.mul_le_mul_left _ hperp_le
        _ = 2 ^ d * 2 ^ d := by rw [hH_pow]
        _ = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
    have hk_le_2d : k ≤ 2 * d :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
    have hd_lo : k / 2 ≤ d := by omega
    have hstrict : k = 0 ∨ d < k := by
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
        let e₀ : U k := fun j => decide (j = i₀)
        have hdot_e0 : dot e₀ e₀ = true := by
          unfold dot dotNat e₀
          have hsum :
              (∑ j : Fin k, if decide (j = i₀) && decide (j = i₀) then 1 else 0) =
                1 := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hne
              simp [hne]
            · intro h
              exact absurd (Finset.mem_univ i₀) h
          rw [hsum]
          rfl
        have he0_not : e₀ ∉ H := fun hmem => by
          have := hHeven.2 e₀ hmem
          rw [hdot_e0] at this
          cases this
        have hss : H ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ H, fun heq =>
              he0_not (heq.symm ▸ Finset.mem_univ e₀)⟩
        have hlt : 2 ^ d < 2 ^ k := by
          calc 2 ^ d = H.card := hH_pow.symm
            _ < (Finset.univ : Finset (U k)).card := Finset.card_lt_card hss
            _ = Fintype.card (U k) := Finset.card_univ
            _ = 2 ^ k := WalshK4Barrier.card_U k
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    exact ⟨h2k, d, hs_pow, hd_lo, hd_le, hstrict⟩
  · rintro ⟨hk2, d, hs_pow, hd_lo, hd_le, hstrict⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hd0 : d = 0 := by omega
      subst hd0
      have hs1 : s = 1 := by simpa using hs_pow
      subst hs1
      refine ⟨{(false, zeroVec)}, {(false, zeroVec)}, {(false, zeroVec)},
        by simp, by simp, by simp, ?_⟩
      rw [triadDisc_eq_triple_sum]
      simp [sign, chi_zero_left]
    · rcases hk2 with ⟨m, hk_eq⟩
      have hm_pos : 1 ≤ m := by omega
      have hd_lt : d < k := hstrict.resolve_left hk0
      let r : ℕ := k - 1 - d
      have hr_le : r ≤ m - 1 := by omega
      have hdr_sum : d + (r + 1) = k := by omega
      let φ : Bool × (Fin r → Bool) → U k := fun p i =>
        xor p.1 (if h : i.1 / 2 < r then p.2 ⟨i.1 / 2, h⟩ else false)
      have hφ_inj : Function.Injective φ := by
        rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
        have hi_last : (k - 1) / 2 ≥ r := by omega
        have hb : b₁ = b₂ := by
          have hlast := congrFun h ⟨k - 1, by omega⟩
          have hnot : ¬ ((k - 1) / 2 < r) := by omega
          simpa [φ, hnot] using hlast
        subst hb
        apply Prod.ext
        · rfl
        · funext j
          have hj2 : 2 * j.1 < k := by omega
          have hj_div : (2 * j.1) / 2 = j.1 := by omega
          have hj_lt : (2 * j.1) / 2 < r := by omega
          have hev := congrFun h ⟨2 * j.1, hj2⟩
          simp only [φ, hj_lt, ↓reduceDIte] at hev
          have hidx : (⟨(2 * j.1) / 2, hj_lt⟩ : Fin r) = j := Fin.ext hj_div
          rw [hidx] at hev
          cases b₁ <;> simpa using hev
      let L : Finset (U k) := Finset.univ.image φ
      have hL_pair : ∀ x ∈ L, ∀ j : Fin m,
          x ⟨2 * j.1, by omega⟩ = x ⟨2 * j.1 + 1, by omega⟩ := by
        intro x hx j
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        have hdiv1 : (2 * j.1) / 2 = j.1 := by omega
        have hdiv2 : (2 * j.1 + 1) / 2 = j.1 := by omega
        dsimp only [φ]
        by_cases hj : j.1 < r
        · have h1 : (2 * j.1) / 2 < r := by omega
          have h2 : (2 * j.1 + 1) / 2 < r := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hidx : (⟨(2 * j.1) / 2, h1⟩ : Fin r) =
              ⟨(2 * j.1 + 1) / 2, h2⟩ := by
            apply Fin.ext
            exact hdiv1.trans hdiv2.symm
          exact congrArg (fun q : Fin r => xor p.1 (p.2 q)) hidx
        · have h1 : ¬ ((2 * j.1) / 2 < r) := by omega
          have h2 : ¬ ((2 * j.1 + 1) / 2 < r) := by omega
          simp only [h1, h2, ↓reduceDIte]
      have hL_sub : IsSubspace L := by
        rw [isSubspace_iff]
        refine ⟨?_, ?_⟩
        · refine Finset.mem_image.mpr
            ⟨(false, fun _ => false), Finset.mem_univ _, ?_⟩
          funext i
          dsimp [φ, zeroVec]
          split_ifs <;> rfl
        · intro x hx y hy
          rcases Finset.mem_image.mp hx with ⟨⟨b₁, c₁⟩, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨⟨b₂, c₂⟩, _, rfl⟩
          refine Finset.mem_image.mpr
            ⟨(xor b₁ b₂, fun j => xor (c₁ j) (c₂ j)), Finset.mem_univ _, ?_⟩
          funext i
          dsimp [φ, xorVec]
          split_ifs with h
          · cases b₁ <;> cases b₂ <;>
              cases c₁ ⟨i.1 / 2, h⟩ <;> cases c₂ ⟨i.1 / 2, h⟩ <;> rfl
          · cases b₁ <;> cases b₂ <;> rfl
      have hallOnes_L : allOnes k ∈ L := by
        refine Finset.mem_image.mpr ⟨(true, fun _ => false), Finset.mem_univ _, ?_⟩
        funext i
        dsimp [φ, allOnes]
        split_ifs <;> rfl
      have hL_iso : L ⊆ perp L := by
        intro x hx
        rw [mem_perp_iff]
        intro y hy
        unfold dot
        have hdot_even : dotNat x y =
            2 * ∑ j : Fin m,
              if x ⟨2 * j.1, by omega⟩ && y ⟨2 * j.1, by omega⟩ then 1 else 0 := by
          unfold dotNat
          rw [sum_fin_even hk_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hL_pair x hx j, ← hL_pair y hy j]
          omega
        rw [hdot_even]
        have : (2 * ∑ j : Fin m,
            if x ⟨2 * j.1, by omega⟩ && y ⟨2 * j.1, by omega⟩ then 1 else 0) %
              2 = 0 := by
          omega
        simp [this]
      have hL_card : L.card = 2 ^ (r + 1) := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ,
          Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, pow_succ']
      let H : Finset (U k) := perp L
      have hH_sub : IsSubspace H := isSubspace_perp' L
      have hperpH : perp H = L := perp_perp_eq hL_sub
      have hcoiso : perp H ⊆ H := hperpH.symm ▸ hL_iso
      have hHeven : IsEvenSubspace H := by
        refine ⟨hH_sub, fun t ht => ?_⟩
        rw [← dot_allOnes_eq_self]
        exact (mem_perp_iff t L).mp ht (allOnes k) hallOnes_L
      have hH_card : H.card = s := by
        have hdual : L.card * H.card = 2 ^ k := subspace_dual hL_sub
        rw [hL_card] at hdual
        have hpow : 2 ^ (r + 1) * 2 ^ d = 2 ^ k := by
          rw [← pow_add, add_comm, hdr_sum]
        have hcard_d : H.card = 2 ^ d :=
          Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) (r + 1))
            (hdual.trans hpow.symm)
        exact hcard_d.trans hs_pow.symm
      let ψ : U k → ℤ := fun x => (-1 : ℤ) ^ (dotNat x x / 2)
      have hψ_pm : ∀ x : U k, ψ x = 1 ∨ ψ x = -1 := by
        intro x
        rcases Nat.even_or_odd (dotNat x x / 2) with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          simp [ψ, hq, ← two_mul, pow_mul]
        · right
          simp [ψ, hq, pow_add, pow_mul]
      have hψ_cocycle : IsQuadraticCocycle H ψ := by
        refine ⟨fun t _ => hψ_pm t, fun u hu v hv => ?_⟩
        have hu_even : dotNat u u % 2 = 0 := by
          have h := hHeven.2 u hu
          unfold dot at h
          have : dotNat u u % 2 ≠ 1 := by simpa using h
          omega
        have hv_even : dotNat v v % 2 = 0 := by
          have h := hHeven.2 v hv
          unfold dot at h
          have : dotNat v v % 2 ≠ 1 := by simpa using h
          omega
        have hwt := wt_xor_add_two_dotNat u v
        have hdiv : dotNat (xorVec u v) (xorVec u v) / 2 + dotNat u v =
            dotNat u u / 2 + dotNat v v / 2 := by omega
        have hmul : ψ (xorVec u v) * chi u v = ψ u * ψ v := by
          simp only [ψ, chi_eq_neg_one_pow, ← pow_add, hdiv]
        have hcsq : chi u v * chi u v = 1 := chi_mul_self u v
        calc ψ (xorVec u v) = ψ (xorVec u v) * (chi u v * chi u v) := by
              rw [hcsq, mul_one]
          _ = (ψ (xorVec u v) * chi u v) * chi u v := by ring
          _ = ψ u * ψ v * chi u v := by rw [hmul]
      let a₀ : U k := fun i => decide (i.1 % 2 = 0)
      have hmatch : ∀ u ∈ perp H,
          ψ u = chi (xorVec a₀ (xorVec zeroVec zeroVec)) u := by
        intro u hu
        rw [xorVec_zero, xorVec_zero]
        rw [hperpH] at hu
        have hwt_u : dotNat u u =
            2 * ∑ j : Fin m, if u ⟨2 * j.1, by omega⟩ then 1 else 0 := by
          unfold dotNat
          rw [sum_fin_even hk_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hL_pair u hu j, Bool.and_self]
          omega
        have hdot_a0 : dotNat a₀ u =
            ∑ j : Fin m, if u ⟨2 * j.1, by omega⟩ then 1 else 0 := by
          unfold dotNat
          rw [sum_fin_even hk_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : a₀ ⟨2 * j.1, by omega⟩ = true := by
            simp only [a₀]
            simp [show (2 * j.1) % 2 = 0 by omega]
          have h2 : a₀ ⟨2 * j.1 + 1, by omega⟩ = false := by
            simp only [a₀]
            simp [show (2 * j.1 + 1) % 2 ≠ 0 by omega]
          simp [h1, h2]
        have hdiv_eq : dotNat u u / 2 = dotNat a₀ u := by
          rw [hwt_u, hdot_a0, Nat.mul_div_right _ (by norm_num : 0 < 2)]
        rw [chi_eq_neg_one_pow, ← hdiv_eq]
      let fX : U k → ℤ := fun u => ψ (xorVec a₀ u) * chi a₀ (xorVec a₀ u)
      have hfX_pm : ∀ u ∈ coset a₀ H, fX u = 1 ∨ fX u = -1 := by
        intro u _
        rcases hψ_pm (xorVec a₀ u) with h1 | h1 <;>
          rcases chi_cases' a₀ (xorVec a₀ u) with h2 | h2 <;> simp [fX, h1, h2]
      let X : Finset (V k) := liftSigned (coset a₀ H) fX
      let Y : Finset (V k) := liftSigned H ψ
      let Z : Finset (V k) := liftSigned H ψ
      have hXc : X.card = s := by rw [card_liftSigned, coset_card, hH_card]
      have hYc : Y.card = s := by rw [card_liftSigned, hH_card]
      have hZc : Z.card = s := by rw [card_liftSigned, hH_card]
      have hXne : X.Nonempty := Finset.card_pos.mp (hXc ▸ hs_pos)
      have hYne : Y.Nonempty := Finset.card_pos.mp (hYc ▸ hs_pos)
      have hZne : Z.Nonempty := Finset.card_pos.mp (hZc ▸ hs_pos)
      have h0H : zeroVec ∈ H := ((isSubspace_iff H).mp hH_sub).1
      have hψ0 : ψ zeroVec = 1 := by
        have h0 : dotNat (zeroVec : U k) zeroVec = 0 := by
          unfold dotNat zeroVec
          simp
        simp [ψ, h0]
      have hcos0 : coset zeroVec H = H := coset_eq_self hH_sub h0H
      have hX0 : signedInd X a₀ = 1 := by
        have ha₀_mem : a₀ ∈ coset a₀ H := by
          rw [mem_coset, xorVec_self]
          exact h0H
        rw [signedInd_liftSigned hfX_pm ha₀_mem]
        simp [fX, xorVec_self, hψ0, chi_zero_right]
      have hY0 : signedInd Y zeroVec = 1 := by
        rw [signedInd_liftSigned (fun t _ => hψ_pm t) h0H, hψ0]
      have hZ0 : signedInd Z zeroVec = 1 := hY0
      have h4 := (clause4_iff X Y Z hXne hYne hZne
        (hXc.trans hYc.symm) (hYc.trans hZc.symm)).mpr
        ⟨liftSigned_pure _ _, liftSigned_pure _ _, liftSigned_pure _ _,
          H, a₀, zeroVec, zeroVec, ψ, hHeven, hcoiso, hψ_cocycle, hmatch,
          proj_liftSigned _ _, (proj_liftSigned _ _).trans hcos0.symm,
          (proj_liftSigned _ _).trans hcos0.symm,
          fun t ht => by
            have hmem : xorVec a₀ t ∈ coset a₀ H := by
              rw [mem_coset, xorVec_cancel_left]
              exact ht
            rw [signedInd_liftSigned hfX_pm hmem, hX0]
            simp [fX, xorVec_cancel_left],
          fun t ht => by
            rw [zero_xorVec, signedInd_liftSigned (fun u _ => hψ_pm u) ht, hY0,
              chi_zero_left, one_mul, mul_one],
          fun t ht => by
            rw [zero_xorVec, signedInd_liftSigned (fun u _ => hψ_pm u) ht, hZ0,
              chi_zero_left, one_mul, mul_one]⟩
      refine ⟨X, Y, Z, hXc, hYc, hZc, ?_⟩
      rw [h4]
      simp only [hXc, hYc, hZc, min_self]
      ring

end SignedSupportDAG
end FwzK4WalshCocycleBarrier
