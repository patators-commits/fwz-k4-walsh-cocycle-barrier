module

public import FwzK4WalshCocycleBarrier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import FwzK4WalshCocycleBarrier.SignedSupportBase

@[expose] public section

namespace FwzK4WalshCocycleBarrier
namespace SignedSupportDAG

open Finset
open scoped Classical

/-! ### Section 4: Clause (3) — General Ordered 3-Box Extremizer Classification -/

lemma eq_of_sum_sq_eq_card_sq {α : Type*} {S : Finset α} {f : α → ℤ}
    (hf : ∀ b ∈ S, f b = 1 ∨ f b = -1)
    (hsum : (∑ b ∈ S, f b) ^ 2 = (S.card : ℤ) ^ 2) :
    ∀ b₁ ∈ S, ∀ b₂ ∈ S, f b₁ = f b₂ := by
  have hpm : (∑ b ∈ S, f b) = (S.card : ℤ) ∨
      (∑ b ∈ S, f b) = -(S.card : ℤ) := by
    have hmul :
        ((∑ b ∈ S, f b) - (S.card : ℤ)) *
          ((∑ b ∈ S, f b) + (S.card : ℤ)) = 0 := by
      calc
        ((∑ b ∈ S, f b) - (S.card : ℤ)) *
            ((∑ b ∈ S, f b) + (S.card : ℤ)) =
            (∑ b ∈ S, f b) ^ 2 - (S.card : ℤ) ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsum
    rcases mul_eq_zero.mp hmul with h | h
    · left; linarith
    · right; linarith
  rcases hpm with hpos | hneg
  · have hall : ∀ b ∈ S, f b = 1 := by
      have hle : ∀ b ∈ S, f b ≤ (1 : ℤ) := fun b hb => by
        rcases hf b hb with h | h <;> omega
      have heq : ∑ b ∈ S, f b = ∑ _b ∈ S, (1 : ℤ) := by
        simpa using hpos
      exact (Finset.sum_eq_sum_iff_of_le hle).mp heq
    intro b₁ hb₁ b₂ hb₂
    rw [hall b₁ hb₁, hall b₂ hb₂]
  · have hall : ∀ b ∈ S, f b = -1 := by
      have hle : ∀ b ∈ S, -f b ≤ (1 : ℤ) := fun b hb => by
        rcases hf b hb with h | h <;> omega
      have heq : ∑ b ∈ S, (-f b) = ∑ _b ∈ S, (1 : ℤ) := by
        rw [Finset.sum_neg_distrib, hneg]
        simp
      intro b hb
      have := (Finset.sum_eq_sum_iff_of_le hle).mp heq b hb
      omega
    intro b₁ hb₁ b₂ hb₂
    rw [hall b₁ hb₁, hall b₂ hb₂]

lemma convFiber_of_coset_struct {k : ℕ} {Y Z : Finset (V k)}
    {H : Finset (U k)} {b₀ : U k} {ψ : U k → ℤ}
    (hYp : IsAntipodallyPure Y)
    (hHeven : IsEvenSubspace H) (hψ : IsQuadraticCocycle H ψ)
    (hYsub : proj Y ⊆ coset b₀ H) (hZcoset : IsCosetUnion H (proj Z))
    (hYsign : ∀ b ∈ proj Y,
      signedInd Y b = signedInd Y b₀ * ψ (xorVec b b₀) * chi b₀ (xorVec b b₀))
    (hZsign : ∀ c ∈ proj Z, ∀ t ∈ H,
      signedInd Z (xorVec c t) = signedInd Z c * ψ t * chi c t)
    (d : U k) :
    convFiber Y Z d =
      (Y.card : ℤ) * signedInd Y b₀ * signedInd Z (xorVec b₀ d) *
        chi b₀ (xorVec b₀ d) := by
  rw [convFiber_eq_sum]
  rw [sum_eq_sum_proj Y
    (fun v => signedInd Y v * signedInd Z (xorVec v d) * chi v (xorVec v d))
    (fun v hv => by rw [signedInd_eq_zero_of_not_mem_proj hv]; ring)]
  set c := xorVec b₀ d
  by_cases hc : c ∈ proj Z
  · have hterm : ∀ b ∈ proj Y,
        signedInd Y b * signedInd Z (xorVec b d) * chi b (xorVec b d) =
          signedInd Y b₀ * signedInd Z c * chi b₀ c := by
      intro b hb
      let t := xorVec b b₀
      have htH : t ∈ H := by
        have hmem := mem_coset.mp (hYsub hb)
        simpa [t, xorVec_comm] using hmem
      have hb_eq : b = xorVec b₀ t := by
        simp [t, xorVec_comm b b₀, xorVec_cancel_left]
      have hbd_eq : xorVec b d = xorVec c t := by
        calc
          xorVec b d = xorVec (xorVec b₀ t) (xorVec b₀ c) := by
            rw [← hb_eq]
            simp [c, xorVec_cancel_left]
          _ = xorVec c t := by
            rw [xorVec_comm b₀ t, xorVec_assoc, ← xorVec_assoc b₀ b₀ c,
              xorVec_self, zero_xorVec, xorVec_comm]
      have hψsq : ψ t * ψ t = 1 := by
        rcases hψ.1 t htH with h | h <;> simp [h]
      have hchitt : chi t t = 1 :=
        (chi_eq_one_iff t t).mpr (hHeven.2 t htH)
      have hchib : chi b₀ t * chi b₀ t = 1 := chi_mul_self b₀ t
      have hchic : chi c t * chi c t = 1 := chi_mul_self c t
      have hYb : signedInd Y b = signedInd Y b₀ * ψ t * chi b₀ t :=
        hYsign b hb
      have hchi_exp :
          chi b (xorVec c t) = chi b₀ c * chi b₀ t * (chi c t * 1) := by
        calc
          chi b (xorVec c t) = chi (xorVec b₀ t) (xorVec c t) :=
            congrArg (fun x : U k => chi x (xorVec c t)) hb_eq
          _ = chi b₀ c * chi b₀ t * (chi c t * 1) := by
            rw [chi_xor_left b₀ t (xorVec c t),
              chi_xor_right b₀ c t, chi_xor_right t c t,
              chi_comm t c, hchitt]
      rw [hYb, hbd_eq, hZsign c hc t htH, hchi_exp]
      calc
        signedInd Y b₀ * ψ t * chi b₀ t * (signedInd Z c * ψ t * chi c t) *
            (chi b₀ c * chi b₀ t * (chi c t * 1)) =
            signedInd Y b₀ * signedInd Z c * chi b₀ c *
              (ψ t * ψ t) * (chi b₀ t * chi b₀ t) * (chi c t * chi c t) := by
          ring
        _ = signedInd Y b₀ * signedInd Z c * chi b₀ c := by
          rw [hψsq, hchib, hchic]
          ring
    calc
      ∑ b ∈ proj Y, signedInd Y b * signedInd Z (xorVec b d) * chi b (xorVec b d) =
          ∑ _b ∈ proj Y, signedInd Y b₀ * signedInd Z c * chi b₀ c :=
        Finset.sum_congr rfl hterm
      _ = ((proj Y).card : ℤ) * (signedInd Y b₀ * signedInd Z c * chi b₀ c) := by
        simp
      _ = (Y.card : ℤ) * signedInd Y b₀ * signedInd Z c * chi b₀ c := by
        rw [card_proj_eq_of_pure hYp]
        ring
  · have hzero : ∀ b ∈ proj Y,
        signedInd Y b * signedInd Z (xorVec b d) * chi b (xorVec b d) = 0 := by
      intro b hb
      let t := xorVec b b₀
      have htH : t ∈ H := by
        have hmem := mem_coset.mp (hYsub hb)
        simpa [t, xorVec_comm] using hmem
      have hbd_eq : xorVec b d = xorVec c t := by
        have hb_eq : b = xorVec b₀ t := by
          simp [t, xorVec_comm b b₀, xorVec_cancel_left]
        calc
          xorVec b d = xorVec (xorVec b₀ t) (xorVec b₀ c) := by
            rw [← hb_eq]
            simp [c, xorVec_cancel_left]
          _ = xorVec c t := by
            rw [xorVec_comm b₀ t, xorVec_assoc, ← xorVec_assoc b₀ b₀ c,
              xorVec_self, zero_xorVec, xorVec_comm]
      have hnot : xorVec b d ∉ proj Z := by
        intro hmem
        rw [hbd_eq] at hmem
        have := hZcoset (xorVec c t) hmem t htH
        rw [xorVec_cancel_right] at this
        exact hc this
      rw [signedInd_eq_zero_of_not_mem_proj hnot]
      ring
    rw [Finset.sum_eq_zero hzero, signedInd_eq_zero_of_not_mem_proj hc]
    ring

lemma walshPairRow_of_coset_struct {k : ℕ} {Y Z : Finset (V k)}
    {H : Finset (U k)} {b₀ : U k} {ψ : U k → ℤ}
    (hYp : IsAntipodallyPure Y)
    (hHeven : IsEvenSubspace H) (hψ : IsQuadraticCocycle H ψ)
    (hYsub : proj Y ⊆ coset b₀ H) (hZcoset : IsCosetUnion H (proj Z))
    (hYsign : ∀ b ∈ proj Y,
      signedInd Y b = signedInd Y b₀ * ψ (xorVec b b₀) * chi b₀ (xorVec b b₀))
    (hZsign : ∀ c ∈ proj Z, ∀ t ∈ H,
      signedInd Z (xorVec c t) = signedInd Z c * ψ t * chi c t)
    (u : U k) :
    walshPairRow Y Z u =
      (Y.card : ℤ) * signedInd Y b₀ * chi u b₀ * signedWalsh Z (xorVec u b₀) := by
  rw [walshPairRow_eq, WalshK4Barrier.walshPairRow_eq_sum_convFiber]
  change ∑ d : U k, convFiber Y Z d * chi u d = _
  rw [← sum_xorVec_left b₀ (fun d => convFiber Y Z d * chi u d)]
  calc
    ∑ c : U k, convFiber Y Z (xorVec b₀ c) * chi u (xorVec b₀ c) =
        ∑ c : U k,
          ((Y.card : ℤ) * signedInd Y b₀ * signedInd Z c * chi b₀ c) *
            chi u (xorVec b₀ c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [convFiber_of_coset_struct hYp hHeven hψ hYsub hZcoset hYsign hZsign
        (xorVec b₀ c), xorVec_cancel_left]
    _ = ∑ c : U k,
          ((Y.card : ℤ) * signedInd Y b₀ * chi u b₀) *
            (signedInd Z c * chi (xorVec u b₀) c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [chi_xor_right u b₀ c, chi_xor_left u b₀ c]
      ring
    _ = (Y.card : ℤ) * signedInd Y b₀ * chi u b₀ * signedWalsh Z (xorVec u b₀) := by
      rw [← Finset.mul_sum]
      rfl

lemma signedWalsh_shift {k : ℕ} {Z : Finset (V k)}
    {H : Finset (U k)} {ψ : U k → ℤ}
    (hHeven : IsEvenSubspace H) (hZcoset : IsCosetUnion H (proj Z))
    (hZsign : ∀ c ∈ proj Z, ∀ t ∈ H,
      signedInd Z (xorVec c t) = signedInd Z c * ψ t * chi c t)
    (w : U k) {t : U k} (ht : t ∈ H) :
    signedWalsh Z (xorVec w t) = ψ t * chi w t * signedWalsh Z w := by
  unfold signedWalsh
  rw [← sum_xorVec_right t (fun c => signedInd Z c * chi (xorVec w t) c)]
  have hchitt : chi t t = 1 := (chi_eq_one_iff t t).mpr (hHeven.2 t ht)
  calc
    ∑ u : U k, signedInd Z (xorVec u t) * chi (xorVec w t) (xorVec u t) =
        ∑ u : U k, (ψ t * chi w t) * (signedInd Z u * chi w u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ proj Z
      · rw [hZsign u hu t ht, chi_xor_left w t (xorVec u t),
          chi_xor_right w u t, chi_xor_right t u t, hchitt, chi_comm t u]
        have hcut : chi u t * chi u t = 1 := chi_mul_self u t
        calc
          signedInd Z u * ψ t * chi u t * (chi w u * chi w t * (chi u t * 1)) =
              (ψ t * chi w t) * (signedInd Z u * chi w u) * (chi u t * chi u t) := by
            ring
          _ = (ψ t * chi w t) * (signedInd Z u * chi w u) := by
            rw [hcut, mul_one]
      · have hnot : xorVec u t ∉ proj Z := by
          intro hmem
          have := hZcoset (xorVec u t) hmem t ht
          rw [xorVec_cancel_right] at this
          exact hu this
        rw [signedInd_eq_zero_of_not_mem_proj hnot,
          signedInd_eq_zero_of_not_mem_proj hu]
        ring
    _ = ψ t * chi w t * ∑ u : U k, signedInd Z u * chi w u :=
      (Finset.mul_sum _ _ _).symm

lemma signedWalsh_inversion {k : ℕ} (Z : Finset (V k)) (c₀ : U k) :
    (∑ w : U k, signedWalsh Z w * chi w c₀) =
      signedInd Z c₀ * (2 ^ k : ℤ) := by
  calc
    (∑ w : U k, signedWalsh Z w * chi w c₀) =
        ∑ w : U k, (∑ u : U k, signedInd Z u * chi w u) * chi w c₀ := rfl
    _ = ∑ w : U k, ∑ u : U k, signedInd Z u * (chi w u * chi w c₀) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ u : U k, ∑ w : U k, signedInd Z u * (chi w u * chi w c₀) :=
      Finset.sum_comm
    _ = ∑ u : U k, signedInd Z u * (if u = c₀ then (2 ^ k : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, walsh_orth u c₀]
    _ = signedInd Z c₀ * (2 ^ k : ℤ) := by
      rw [Finset.sum_eq_single c₀]
      · simp
      · intro u _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ c₀) h

lemma clause3_iff {k : ℕ} (X Y Z : Finset (V k))
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hZne : Z.Nonempty)
    (hYZ : Y.card ≤ Z.card) :
    triadDisc X Y Z ^ 2 = (X.card : ℤ) * Y.card * Z.card * Y.card * 2 ^ k ↔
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
        (∀ u : U k,
          signedWalsh Z (xorVec u b₀) =
            σ * (M : ℤ) * chi u b₀ * signedInd X u) := by
  have hmin : min (Y.card : ℤ) (Z.card : ℤ) = (Y.card : ℤ) :=
    min_eq_left (by exact_mod_cast hYZ)
  constructor
  · intro heq
    have hbase := (WalshK4Barrier.disc_extremizer_iff hXne hYne hZne).mp (by
      rw [hmin]
      exact heq)
    rcases hbase with ⟨hXp, hYp, hZp, hconv_sum, hrow⟩
    change IsAntipodallyPure X at hXp
    change IsAntipodallyPure Y at hYp
    change IsAntipodallyPure Z at hZp
    rw [hmin] at hconv_sum
    have hsumY : (∑ v : U k, signedInd Y v ^ 2) = (Y.card : ℤ) :=
      (WalshK4Barrier.sum_signedInd_sq_eq_iff Y).mpr hYp
    have hsumZ : (∑ w : U k, signedInd Z w ^ 2) = (Z.card : ℤ) :=
      (WalshK4Barrier.sum_signedInd_sq_eq_iff Z).mpr hZp
    let m : U k → ℤ :=
      fun d => ∑ v : U k, signedInd Y v ^ 2 * signedInd Z (xorVec v d) ^ 2
    have hm_nonneg : ∀ d : U k, 0 ≤ m d := fun d =>
      Finset.sum_nonneg (fun v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hm_le_Y : ∀ d : U k, m d ≤ (Y.card : ℤ) := fun d => by
      calc
        m d ≤ ∑ v : U k, signedInd Y v ^ 2 * 1 :=
          Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
            (WalshK4Barrier.signedInd_sq_le_one Z (xorVec v d)) (sq_nonneg _))
        _ = (Y.card : ℤ) := by simpa using hsumY
    have hm_sum : (∑ d : U k, m d) = (Y.card : ℤ) * Z.card := by
      calc
        (∑ d : U k, m d) =
            ∑ v : U k, ∑ d : U k,
              signedInd Y v ^ 2 * signedInd Z (xorVec v d) ^ 2 :=
          Finset.sum_comm
        _ = ∑ v : U k,
              signedInd Y v ^ 2 * ∑ d : U k, signedInd Z (xorVec v d) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ v : U k, signedInd Y v ^ 2 * (Z.card : ℤ) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [sum_xorVec_left v (fun w => signedInd Z w ^ 2), hsumZ]
        _ = (Y.card : ℤ) * Z.card := by
          rw [← Finset.sum_mul, hsumY]
    have hstep1 : ∀ d : U k, convFiber Y Z d ^ 2 ≤ m d ^ 2 := fun d =>
      WalshK4Barrier.convFiber_bound Y Z d
    have hstep2 : ∀ d : U k, m d ^ 2 ≤ (Y.card : ℤ) * m d := fun d => by
      have h0 := hm_nonneg d
      have hle := hm_le_Y d
      nlinarith
    have htot_eq :
        (∑ d : U k, convFiber Y Z d ^ 2) =
          ∑ d : U k, ((Y.card : ℤ) * m d) := by
      rw [← Finset.mul_sum, hm_sum]
      change (∑ d : U k, WalshK4Barrier.convFiber Y Z d ^ 2) = _
      rw [hconv_sum]
      ring
    have hle_tot : ∀ d ∈ (Finset.univ : Finset (U k)),
        convFiber Y Z d ^ 2 ≤ (Y.card : ℤ) * m d :=
      fun d _ => le_trans (hstep1 d) (hstep2 d)
    have hall_eq : ∀ d : U k, convFiber Y Z d ^ 2 = (Y.card : ℤ) * m d :=
      fun d => (Finset.sum_eq_sum_iff_of_le hle_tot).mp htot_eq d (Finset.mem_univ d)
    have hconv_eq_m : ∀ d : U k, convFiber Y Z d ^ 2 = m d ^ 2 := fun d => by
      have h1 := hstep1 d
      have h2 := hstep2 d
      have h3 := hall_eq d
      linarith
    have hm_sq_eq : ∀ d : U k, m d ^ 2 = (Y.card : ℤ) * m d := fun d => by
      have h1 := hstep1 d
      have h2 := hstep2 d
      have h3 := hall_eq d
      linarith
    rcases proj_nonempty_iff.mpr hYne with ⟨b₀, hb₀⟩
    rcases proj_nonempty_iff.mpr hZne with ⟨c₀, hc₀⟩
    rcases proj_nonempty_iff.mpr hXne with ⟨a₀, ha₀⟩
    have hm_full : ∀ c ∈ proj Z, m (xorVec b₀ c) = (Y.card : ℤ) := by
      intro c hc
      have hpos : (1 : ℤ) ≤ m (xorVec b₀ c) := by
        have hmem : b₀ ∈ (Finset.univ : Finset (U k)) := Finset.mem_univ b₀
        have hle := Finset.single_le_sum
          (f := fun v =>
            signedInd Y v ^ 2 * signedInd Z (xorVec v (xorVec b₀ c)) ^ 2)
          (fun v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hmem
        rw [xorVec_cancel_left, signedInd_sq_eq_one_of_mem_pure hYp hb₀,
          signedInd_sq_eq_one_of_mem_pure hZp hc, one_mul] at hle
        exact hle
      have hsq := hm_sq_eq (xorVec b₀ c)
      nlinarith
    have hZ_shift_mem :
        ∀ b ∈ proj Y, ∀ c ∈ proj Z, xorVec c (xorVec b b₀) ∈ proj Z := by
      intro b hb c hc
      have hmeq :
          ∑ v : U k, signedInd Y v ^ 2 *
              signedInd Z (xorVec v (xorVec b₀ c)) ^ 2 =
            ∑ v : U k, signedInd Y v ^ 2 := by
        rw [hsumY]
        exact hm_full c hc
      have hle : ∀ v ∈ (Finset.univ : Finset (U k)),
          signedInd Y v ^ 2 * signedInd Z (xorVec v (xorVec b₀ c)) ^ 2 ≤
            signedInd Y v ^ 2 := by
        intro v _
        by_cases hz : xorVec v (xorVec b₀ c) ∈ proj Z
        · rw [signedInd_sq_eq_one_of_mem_pure hZp hz, mul_one]
        · rw [signedInd_eq_zero_of_not_mem_proj hz]
          nlinarith [sq_nonneg (signedInd Y v)]
      have hb_eq := (Finset.sum_eq_sum_iff_of_le hle).mp hmeq b (Finset.mem_univ b)
      rw [signedInd_sq_eq_one_of_mem_pure hYp hb, one_mul] at hb_eq
      have hvec : xorVec b (xorVec b₀ c) = xorVec c (xorVec b b₀) := by
        calc
          xorVec b (xorVec b₀ c) = xorVec (xorVec b b₀) c :=
            (xorVec_assoc b b₀ c).symm
          _ = xorVec c (xorVec b b₀) := xorVec_comm (xorVec b b₀) c
      rw [hvec] at hb_eq
      exact (signedInd_sq_eq_one_iff_mem_proj hZp _).mp hb_eq
    have hfiber_const : ∀ c ∈ proj Z, ∀ b ∈ proj Y,
        signedInd Y b * signedInd Z (xorVec c (xorVec b b₀)) *
            chi b (xorVec c (xorVec b b₀)) =
          signedInd Y b₀ * signedInd Z c * chi b₀ c := by
      intro c hc b hb
      set d := xorVec b₀ c
      have hconv_d : convFiber Y Z d =
          ∑ x ∈ proj Y,
            signedInd Y x * signedInd Z (xorVec x d) * chi x (xorVec x d) := by
        rw [convFiber_eq_sum]
        exact sum_eq_sum_proj Y _ (fun x hx => by
          rw [signedInd_eq_zero_of_not_mem_proj hx]
          ring)
      have hsq :
          (∑ x ∈ proj Y,
            signedInd Y x * signedInd Z (xorVec x d) * chi x (xorVec x d)) ^ 2 =
            ((proj Y).card : ℤ) ^ 2 := by
        rw [← hconv_d, hconv_eq_m d, hm_full c hc, card_proj_eq_of_pure hYp]
      have hpm : ∀ x ∈ proj Y,
          signedInd Y x * signedInd Z (xorVec x d) * chi x (xorVec x d) = 1 ∨
          signedInd Y x * signedInd Z (xorVec x d) * chi x (xorVec x d) = -1 := by
        intro x hx
        have hxd : xorVec x d ∈ proj Z := by
          have : xorVec x d = xorVec c (xorVec x b₀) := by
            simp only [d]
            rw [← xorVec_assoc, xorVec_comm]
          rw [this]
          exact hZ_shift_mem x hx c hc
        rcases signedInd_cases_of_mem_pure hYp hx with h1 | h1 <;>
          rcases signedInd_cases_of_mem_pure hZp hxd with h2 | h2 <;>
          rcases chi_cases' x (xorVec x d) with h3 | h3 <;>
          simp [h1, h2, h3]
      have heq_b := eq_of_sum_sq_eq_card_sq hpm hsq b hb b₀ hb₀
      have hbd : xorVec b d = xorVec c (xorVec b b₀) := by
        simp only [d]
        rw [← xorVec_assoc, xorVec_comm]
      have hb₀d : xorVec b₀ d = c := xorVec_cancel_left b₀ c
      simpa [hbd, hb₀d] using heq_b
    let ψ : U k → ℤ :=
      fun t => signedInd Z (xorVec c₀ t) * signedInd Z c₀ * chi c₀ t
    let H : Finset (U k) := Finset.univ.filter (fun t =>
      (∀ c ∈ proj Z, xorVec c t ∈ proj Z) ∧
      (∀ c ∈ proj Z, signedInd Z (xorVec c t) = signedInd Z c * ψ t * chi c t))
    have hψ_pm_H : ∀ t ∈ H, ψ t = 1 ∨ ψ t = -1 := by
      intro t ht
      have h1 := (Finset.mem_filter.mp ht).2.1 c₀ hc₀
      rcases signedInd_cases_of_mem_pure hZp h1 with hA | hA <;>
        rcases signedInd_cases_of_mem_pure hZp hc₀ with hB | hB <;>
        rcases chi_cases' c₀ t with hC | hC <;>
        simp [ψ, hA, hB, hC]
    have hH_zero : zeroVec ∈ H := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro c hc
        simpa [xorVec_zero] using hc
      · intro c hc
        have hψ0 : ψ zeroVec = 1 := by
          simp only [ψ, xorVec_zero, chi_zero_right, mul_one]
          exact signedInd_mul_self_of_mem_pure hZp hc₀
        simp [xorVec_zero, hψ0, chi_zero_right]
    have hH_even_dot : ∀ t ∈ H, dot t t = false := by
      intro t ht
      have hmem := (Finset.mem_filter.mp ht).2.1 c₀ hc₀
      have hs1 := (Finset.mem_filter.mp ht).2.2 c₀ hc₀
      have hs2 := (Finset.mem_filter.mp ht).2.2 (xorVec c₀ t) hmem
      rw [xorVec_cancel_right, hs1, chi_xor_left] at hs2
      have hψsq : ψ t * ψ t = 1 := by
        rcases hψ_pm_H t ht with h | h <;> simp [h]
      have hcsq : chi c₀ t * chi c₀ t = 1 := chi_mul_self c₀ t
      have hmul : signedInd Z c₀ = signedInd Z c₀ * chi t t := by
        calc
          signedInd Z c₀ =
              signedInd Z c₀ * ψ t * chi c₀ t * ψ t * (chi c₀ t * chi t t) := hs2
          _ = signedInd Z c₀ * (ψ t * ψ t) * (chi c₀ t * chi c₀ t) * chi t t := by
            ring
          _ = signedInd Z c₀ * chi t t := by
            rw [hψsq, hcsq]
            ring
      have hchi1 : chi t t = 1 := by
        have hne := signedInd_ne_zero_of_mem_pure hZp hc₀
        exact mul_left_cancel₀ hne (by simpa using hmul.symm)
      exact (chi_eq_one_iff t t).mp hchi1
    have hH_cocycle_and_add :
        ∀ s ∈ H, ∀ t ∈ H,
          ψ (xorVec s t) = ψ s * ψ t * chi s t ∧ xorVec s t ∈ H := by
      intro s hs t ht
      have hs1 := (Finset.mem_filter.mp hs).2.1
      have hs2 := (Finset.mem_filter.mp hs).2.2
      have ht1 := (Finset.mem_filter.mp ht).2.1
      have ht2 := (Finset.mem_filter.mp ht).2.2
      have hmem_all : ∀ c ∈ proj Z, xorVec c (xorVec s t) ∈ proj Z := by
        intro c hc
        rw [← xorVec_assoc]
        exact ht1 (xorVec c s) (hs1 c hc)
      have hval_all : ∀ c ∈ proj Z,
          signedInd Z (xorVec c (xorVec s t)) =
            signedInd Z c * (ψ s * ψ t * chi s t) * chi c (xorVec s t) := by
        intro c hc
        rw [← xorVec_assoc, ht2 (xorVec c s) (hs1 c hc), hs2 c hc,
          chi_xor_left c s t, chi_xor_right c s t]
        ring
      have hψ_st : ψ (xorVec s t) = ψ s * ψ t * chi s t := by
        have h0 := hval_all c₀ hc₀
        have hcsq : signedInd Z c₀ * signedInd Z c₀ = 1 :=
          signedInd_mul_self_of_mem_pure hZp hc₀
        have hchisq : chi c₀ (xorVec s t) * chi c₀ (xorVec s t) = 1 :=
          chi_mul_self c₀ (xorVec s t)
        calc
          ψ (xorVec s t) =
              signedInd Z (xorVec c₀ (xorVec s t)) *
                signedInd Z c₀ * chi c₀ (xorVec s t) := rfl
          _ = (signedInd Z c₀ * (ψ s * ψ t * chi s t) * chi c₀ (xorVec s t)) *
                signedInd Z c₀ * chi c₀ (xorVec s t) := by
            rw [h0]
          _ = (ψ s * ψ t * chi s t) * (signedInd Z c₀ * signedInd Z c₀) *
                (chi c₀ (xorVec s t) * chi c₀ (xorVec s t)) := by
            ring
          _ = ψ s * ψ t * chi s t := by
            rw [hcsq, hchisq]
            ring
      refine ⟨hψ_st, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hmem_all, fun c hc => ?_⟩
      rw [hψ_st]
      exact hval_all c hc
    have hH_sub : IsSubspace H :=
      (isSubspace_iff H).mpr
        ⟨hH_zero, fun s hs t ht => (hH_cocycle_and_add s hs t ht).2⟩
    have hHeven : IsEvenSubspace H := ⟨hH_sub, hH_even_dot⟩
    have hψ_cocycle : IsQuadraticCocycle H ψ :=
      ⟨hψ_pm_H, fun s hs t ht => (hH_cocycle_and_add s hs t ht).1⟩
    have hZcoset : IsCosetUnion H (proj Z) :=
      fun c hc t ht => (Finset.mem_filter.mp ht).2.1 c hc
    have hZsign : ∀ c ∈ proj Z, ∀ t ∈ H,
        signedInd Z (xorVec c t) = signedInd Z c * ψ t * chi c t :=
      fun c hc t ht => (Finset.mem_filter.mp ht).2.2 c hc
    have hY_in_H_and_sign : ∀ b ∈ proj Y,
        xorVec b b₀ ∈ H ∧
        signedInd Y b =
          signedInd Y b₀ * ψ (xorVec b b₀) * chi b₀ (xorVec b b₀) := by
      intro b hb
      set t := xorVec b b₀
      have hb_eq : b = xorVec b₀ t := by
        simp [t, xorVec_comm b b₀, xorVec_cancel_left]
      have hconst_c : ∀ c ∈ proj Z,
          signedInd Z (xorVec c t) =
            signedInd Z c *
              (signedInd Y b * signedInd Y b₀ * chi b₀ t * chi t t) * chi c t := by
        intro c hc
        have hfc := hfiber_const c hc b hb
        have hYbsq : signedInd Y b * signedInd Y b = 1 :=
          signedInd_mul_self_of_mem_pure hYp hb
        have hchib_sq : chi b (xorVec c t) * chi b (xorVec c t) = 1 :=
          chi_mul_self b (xorVec c t)
        have hchi_exp :
            chi b (xorVec c t) = chi b₀ c * chi b₀ t * chi c t * chi t t := by
          calc
            chi b (xorVec c t) = chi (xorVec b₀ t) (xorVec c t) :=
              congrArg (fun x : U k => chi x (xorVec c t)) hb_eq
            _ = (chi b₀ c * chi b₀ t) * (chi t c * chi t t) := by
              rw [chi_xor_left b₀ t (xorVec c t),
                chi_xor_right b₀ c t, chi_xor_right t c t]
            _ = chi b₀ c * chi b₀ t * chi c t * chi t t := by
              rw [chi_comm t c]
              ring
        have hcb0c : chi b₀ c * chi b₀ c = 1 := chi_mul_self b₀ c
        calc
          signedInd Z (xorVec c t) =
              (signedInd Y b * signedInd Z (xorVec c t) * chi b (xorVec c t)) *
                signedInd Y b * chi b (xorVec c t) := by
            calc
              signedInd Z (xorVec c t) =
                  signedInd Z (xorVec c t) * (signedInd Y b * signedInd Y b) *
                    (chi b (xorVec c t) * chi b (xorVec c t)) := by
                rw [hYbsq, hchib_sq]
                ring
              _ = _ := by ring
          _ = (signedInd Y b₀ * signedInd Z c * chi b₀ c) *
                signedInd Y b * chi b (xorVec c t) := by
            rw [hfc]
          _ = (signedInd Y b₀ * signedInd Z c * chi b₀ c) *
                signedInd Y b * (chi b₀ c * chi b₀ t * chi c t * chi t t) := by
            rw [hchi_exp]
          _ = signedInd Z c *
                (signedInd Y b * signedInd Y b₀ * chi b₀ t * chi t t) *
                chi c t * (chi b₀ c * chi b₀ c) := by
            ring
          _ = signedInd Z c *
                (signedInd Y b * signedInd Y b₀ * chi b₀ t * chi t t) * chi c t := by
            rw [hcb0c, mul_one]
      have hψt : ψ t = signedInd Y b * signedInd Y b₀ * chi b₀ t * chi t t := by
        have h0 := hconst_c c₀ hc₀
        have hZ0sq : signedInd Z c₀ * signedInd Z c₀ = 1 :=
          signedInd_mul_self_of_mem_pure hZp hc₀
        have hch0sq : chi c₀ t * chi c₀ t = 1 := chi_mul_self c₀ t
        calc
          ψ t = signedInd Z (xorVec c₀ t) * signedInd Z c₀ * chi c₀ t := rfl
          _ = (signedInd Z c₀ *
                (signedInd Y b * signedInd Y b₀ * chi b₀ t * chi t t) * chi c₀ t) *
                signedInd Z c₀ * chi c₀ t := by
            rw [h0]
          _ = (signedInd Y b * signedInd Y b₀ * chi b₀ t * chi t t) *
                (signedInd Z c₀ * signedInd Z c₀) * (chi c₀ t * chi c₀ t) := by
            ring
          _ = signedInd Y b * signedInd Y b₀ * chi b₀ t * chi t t := by
            rw [hZ0sq, hch0sq]
            ring
      have htH : t ∈ H := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun c hc => hZ_shift_mem b hb c hc,
          fun c hc => ?_⟩
        rw [hψt]
        exact hconst_c c hc
      have hchitt : chi t t = 1 :=
        (chi_eq_one_iff t t).mpr (hH_even_dot t htH)
      have hY0sq : signedInd Y b₀ * signedInd Y b₀ = 1 :=
        signedInd_mul_self_of_mem_pure hYp hb₀
      have hchib0t : chi b₀ t * chi b₀ t = 1 := chi_mul_self b₀ t
      have hYb : signedInd Y b = signedInd Y b₀ * ψ t * chi b₀ t := by
        rw [hψt, hchitt]
        calc
          signedInd Y b =
              signedInd Y b * (signedInd Y b₀ * signedInd Y b₀) *
                (chi b₀ t * chi b₀ t) := by
            rw [hY0sq, hchib0t]
            ring
          _ = signedInd Y b₀ *
                (signedInd Y b * signedInd Y b₀ * chi b₀ t * 1) * chi b₀ t := by
            ring
      exact ⟨htH, hYb⟩
    have hYsub : proj Y ⊆ coset b₀ H := by
      intro b hb
      rw [mem_coset, xorVec_comm]
      exact (hY_in_H_and_sign b hb).1
    have hYsign : ∀ b ∈ proj Y,
        signedInd Y b =
          signedInd Y b₀ * ψ (xorVec b b₀) * chi b₀ (xorVec b b₀) :=
      fun b hb => (hY_in_H_and_sign b hb).2
    have hrow_walsh : ∀ u : U k,
        (X.card : ℤ) * Y.card * signedWalsh Z (xorVec u b₀) =
          triadDisc X Y Z * signedInd Y b₀ * chi u b₀ * signedInd X u := by
      intro u
      have hu := hrow u
      change (X.card : ℤ) * walshPairRow Y Z u =
        triadDisc X Y Z * signedInd X u at hu
      rw [walshPairRow_of_coset_struct hYp hHeven hψ_cocycle
        hYsub hZcoset hYsign hZsign u] at hu
      have hY0sq : signedInd Y b₀ * signedInd Y b₀ = 1 :=
        signedInd_mul_self_of_mem_pure hYp hb₀
      have hcusq : chi u b₀ * chi u b₀ = 1 := chi_mul_self u b₀
      calc
        (X.card : ℤ) * Y.card * signedWalsh Z (xorVec u b₀) =
            ((X.card : ℤ) * ((Y.card : ℤ) * signedInd Y b₀ * chi u b₀ *
              signedWalsh Z (xorVec u b₀))) * signedInd Y b₀ * chi u b₀ := by
          calc
            (X.card : ℤ) * Y.card * signedWalsh Z (xorVec u b₀) =
                (X.card : ℤ) * Y.card * signedWalsh Z (xorVec u b₀) *
                  (signedInd Y b₀ * signedInd Y b₀) * (chi u b₀ * chi u b₀) := by
              rw [hY0sq, hcusq]
              ring
            _ = _ := by ring
        _ = (triadDisc X Y Z * signedInd X u) * signedInd Y b₀ * chi u b₀ := by
          rw [hu]
        _ = triadDisc X Y Z * signedInd Y b₀ * chi u b₀ * signedInd X u := by
          ring
    let r : ℤ :=
      signedWalsh Z (xorVec a₀ b₀) * chi a₀ b₀ * signedInd X a₀
    have hDr :
        (X.card : ℤ) * Y.card * r = triadDisc X Y Z * signedInd Y b₀ := by
      have ha := hrow_walsh a₀
      have hXa0sq : signedInd X a₀ * signedInd X a₀ = 1 :=
        signedInd_mul_self_of_mem_pure hXp ha₀
      have hca0sq : chi a₀ b₀ * chi a₀ b₀ = 1 := chi_mul_self a₀ b₀
      calc
        (X.card : ℤ) * Y.card * r =
            ((X.card : ℤ) * Y.card * signedWalsh Z (xorVec a₀ b₀)) *
              chi a₀ b₀ * signedInd X a₀ := by
          simp only [r]
          ring
        _ = (triadDisc X Y Z * signedInd Y b₀ * chi a₀ b₀ * signedInd X a₀) *
              chi a₀ b₀ * signedInd X a₀ := by
          rw [ha]
        _ = triadDisc X Y Z * signedInd Y b₀ *
              (chi a₀ b₀ * chi a₀ b₀) * (signedInd X a₀ * signedInd X a₀) := by
          ring
        _ = triadDisc X Y Z * signedInd Y b₀ := by
          rw [hca0sq, hXa0sq]
          ring
    have hXY_ne : (X.card : ℤ) * Y.card ≠ 0 := by
      have hx0 : 0 < X.card := Finset.card_pos.mpr hXne
      have hy0 : 0 < Y.card := Finset.card_pos.mpr hYne
      positivity
    have hwalsh_r : ∀ u : U k,
        signedWalsh Z (xorVec u b₀) = r * chi u b₀ * signedInd X u := by
      intro u
      have hu := hrow_walsh u
      have hmul :
          ((X.card : ℤ) * Y.card) * signedWalsh Z (xorVec u b₀) =
            ((X.card : ℤ) * Y.card) * (r * chi u b₀ * signedInd X u) := by
        calc
          (X.card : ℤ) * Y.card * signedWalsh Z (xorVec u b₀) =
              (triadDisc X Y Z * signedInd Y b₀) * chi u b₀ * signedInd X u := hu
          _ = ((X.card : ℤ) * Y.card * r) * chi u b₀ * signedInd X u := by
            rw [← hDr]
          _ = ((X.card : ℤ) * Y.card) * (r * chi u b₀ * signedInd X u) := by
            ring
      exact mul_left_cancel₀ hXY_ne hmul
    have hr_sq : (X.card : ℤ) * r ^ 2 = (Z.card : ℤ) * 2 ^ k := by
      have hY0sq : signedInd Y b₀ ^ 2 = 1 :=
        signedInd_sq_eq_one_of_mem_pure hYp hb₀
      have hsq :
          ((X.card : ℤ) * Y.card * r) ^ 2 =
            (triadDisc X Y Z * signedInd Y b₀) ^ 2 :=
        congrArg (· ^ 2) hDr
      have hsq' :
          (X.card : ℤ) ^ 2 * (Y.card : ℤ) ^ 2 * r ^ 2 =
            (X.card : ℤ) * Y.card * Z.card * Y.card * 2 ^ k := by
        calc
          (X.card : ℤ) ^ 2 * (Y.card : ℤ) ^ 2 * r ^ 2 =
              ((X.card : ℤ) * Y.card * r) ^ 2 := by ring
          _ = (triadDisc X Y Z * signedInd Y b₀) ^ 2 := hsq
          _ = triadDisc X Y Z ^ 2 * signedInd Y b₀ ^ 2 := by ring
          _ = (X.card : ℤ) * Y.card * Z.card * Y.card * 2 ^ k := by
            rw [heq, hY0sq, mul_one]
      have hXY2_ne : (X.card : ℤ) * (Y.card : ℤ) ^ 2 ≠ 0 := by
        have hx0 : 0 < X.card := Finset.card_pos.mpr hXne
        have hy0 : 0 < Y.card := Finset.card_pos.mpr hYne
        positivity
      have hmul' :
          ((X.card : ℤ) * (Y.card : ℤ) ^ 2) * ((X.card : ℤ) * r ^ 2) =
            ((X.card : ℤ) * (Y.card : ℤ) ^ 2) * ((Z.card : ℤ) * 2 ^ k) := by
        calc
          ((X.card : ℤ) * (Y.card : ℤ) ^ 2) * ((X.card : ℤ) * r ^ 2) =
              (X.card : ℤ) ^ 2 * (Y.card : ℤ) ^ 2 * r ^ 2 := by ring
          _ = (X.card : ℤ) * Y.card * Z.card * Y.card * 2 ^ k := hsq'
          _ = ((X.card : ℤ) * (Y.card : ℤ) ^ 2) * ((Z.card : ℤ) * 2 ^ k) := by
            ring
      exact mul_left_cancel₀ hXY2_ne hmul'
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0] at hr_sq
      have hz0 : 0 < Z.card := Finset.card_pos.mpr hZne
      have hpos : (0 : ℤ) < (Z.card : ℤ) * 2 ^ k := by positivity
      linarith
    let M : ℕ := r.natAbs
    let σ : ℤ := if 0 < r then 1 else -1
    have hσ_pm : σ = 1 ∨ σ = -1 := by
      by_cases h : 0 < r <;> simp [σ, h]
    have hM_pos : 0 < M := Int.natAbs_pos.mpr hr_ne
    have hr_eq : r = σ * (M : ℤ) := by
      change r = (if 0 < r then (1 : ℤ) else -1) * (r.natAbs : ℤ)
      rw [Int.natCast_natAbs]
      by_cases h : 0 < r
      · rw [if_pos h, one_mul, abs_of_pos h]
      · rw [if_neg h, neg_one_mul, abs_of_nonpos (le_of_not_gt h), neg_neg]
    have hwalsh_M : ∀ u : U k,
        signedWalsh Z (xorVec u b₀) =
          σ * (M : ℤ) * chi u b₀ * signedInd X u := fun u => by
      rw [hwalsh_r u, hr_eq]
    have hXM_nat : X.card * M ^ 2 = Z.card * 2 ^ k := by
      have hσsq : σ ^ 2 = 1 := by
        rcases hσ_pm with h | h <;> simp [h]
      have h1 : (X.card : ℤ) * (M : ℤ) ^ 2 = (Z.card : ℤ) * 2 ^ k := by
        calc
          (X.card : ℤ) * (M : ℤ) ^ 2 =
              (X.card : ℤ) * (σ * (M : ℤ)) ^ 2 := by
            rw [mul_pow, hσsq, one_mul]
          _ = (X.card : ℤ) * r ^ 2 := by rw [← hr_eq]
          _ = (Z.card : ℤ) * 2 ^ k := hr_sq
      exact_mod_cast h1
    have hM_dvd : M ∣ 2 ^ k := by
      have hinv := signedWalsh_inversion Z c₀
      have hsum_dvd : (M : ℤ) ∣ signedInd Z c₀ * (2 ^ k : ℤ) := by
        rw [← hinv,
          ← sum_xorVec_right b₀ (fun w => signedWalsh Z w * chi w c₀)]
        refine ⟨∑ u : U k,
          σ * chi u b₀ * signedInd X u * chi (xorVec u b₀) c₀, ?_⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hwalsh_M u]
        ring
      rcases hsum_dvd with ⟨q', hq'⟩
      have hZ0sq : signedInd Z c₀ * signedInd Z c₀ = 1 :=
        signedInd_mul_self_of_mem_pure hZp hc₀
      have hM_int : (M : ℤ) ∣ (2 ^ k : ℤ) := by
        refine ⟨signedInd Z c₀ * q', ?_⟩
        calc
          (2 ^ k : ℤ) =
              (signedInd Z c₀ * signedInd Z c₀) * (2 ^ k : ℤ) := by
            rw [hZ0sq, one_mul]
          _ = signedInd Z c₀ * (signedInd Z c₀ * (2 ^ k : ℤ)) := by ring
          _ = signedInd Z c₀ * ((M : ℤ) * q') := by rw [hq']
          _ = (M : ℤ) * (signedInd Z c₀ * q') := by ring
      exact Int.ofNat_dvd.mp (by simpa using hM_int)
    have hX_shift_all : ∀ a : U k, ∀ t ∈ H,
        signedInd X (xorVec a t) = signedInd X a * ψ t * chi a t := by
      intro a t ht
      have h1 := hwalsh_M (xorVec a t)
      have hvec : xorVec (xorVec a t) b₀ = xorVec (xorVec a b₀) t := by
        rw [xorVec_assoc, xorVec_comm t b₀, ← xorVec_assoc]
      rw [hvec, signedWalsh_shift hHeven hZcoset hZsign (xorVec a b₀) ht,
        hwalsh_M a, chi_xor_left a b₀ t, chi_xor_left a t b₀,
        chi_comm t b₀] at h1
      have hfac_ne : σ * (M : ℤ) * chi a b₀ * chi b₀ t ≠ 0 := by
        have hσ_ne : σ ≠ 0 := by
          rcases hσ_pm with h | h <;> omega
        have hM_ne : (M : ℤ) ≠ 0 := by positivity
        have hc1_ne : chi a b₀ ≠ 0 := by
          rcases chi_cases' a b₀ with h | h <;> omega
        have hc2_ne : chi b₀ t ≠ 0 := by
          rcases chi_cases' b₀ t with h | h <;> omega
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ_ne hM_ne) hc1_ne) hc2_ne
      have hmul :
          (σ * (M : ℤ) * chi a b₀ * chi b₀ t) * signedInd X (xorVec a t) =
            (σ * (M : ℤ) * chi a b₀ * chi b₀ t) *
              (signedInd X a * ψ t * chi a t) := by
        calc
          (σ * (M : ℤ) * chi a b₀ * chi b₀ t) * signedInd X (xorVec a t) =
              σ * (M : ℤ) * (chi a b₀ * chi b₀ t) *
                signedInd X (xorVec a t) := by ring
          _ = ψ t * (chi a t * chi b₀ t) *
                (σ * (M : ℤ) * chi a b₀ * signedInd X a) := h1.symm
          _ = (σ * (M : ℤ) * chi a b₀ * chi b₀ t) *
                (signedInd X a * ψ t * chi a t) := by ring
      exact mul_left_cancel₀ hfac_ne hmul
    have hXcoset : IsCosetUnion H (proj X) := by
      intro a ha t ht
      rw [← signedInd_ne_zero_iff_mem_proj hXp, hX_shift_all a t ht]
      have h1 := signedInd_ne_zero_of_mem_pure hXp ha
      have h2 : ψ t ≠ 0 := by
        rcases hψ_pm_H t ht with h | h <;> omega
      have h3 : chi a t ≠ 0 := by
        rcases chi_cases' a t with h | h <;> omega
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    have hH_dvd_X : H.card ∣ X.card := by
      rw [← card_proj_eq_of_pure hXp]
      exact cosetUnion_card_dvd hH_sub hXcoset
    have hH_dvd_Z : H.card ∣ Z.card := by
      rw [← card_proj_eq_of_pure hZp]
      exact cosetUnion_card_dvd hH_sub hZcoset
    exact ⟨hXp, hYp, hZp, H, b₀, ψ, σ, M, hHeven, hψ_cocycle,
      hb₀, hYsub, hZcoset, hXcoset, hH_dvd_X, hH_dvd_Z,
      hYsign, hZsign, fun a _ t ht => hX_shift_all a t ht,
      hσ_pm, hM_pos, hM_dvd, hXM_nat, hwalsh_M⟩
  · rintro ⟨hXp, hYp, hZp, H, b₀, ψ, σ, M, hHeven, hψ, hb₀,
      hYsub, hZcoset, _hXcoset, _hHX, _hHZ, hYsign, hZsign,
      _hXsign, hσ, _hMpos, _hMdvd, hXM, hwalsh⟩
    have hrow : ∀ u : U k,
        walshPairRow Y Z u =
          (Y.card : ℤ) * signedInd Y b₀ * σ * (M : ℤ) * signedInd X u := by
      intro u
      rw [walshPairRow_of_coset_struct hYp hHeven hψ
        hYsub hZcoset hYsign hZsign u, hwalsh u]
      have hcu : chi u b₀ * chi u b₀ = 1 := chi_mul_self u b₀
      calc
        (Y.card : ℤ) * signedInd Y b₀ * chi u b₀ *
            (σ * (M : ℤ) * chi u b₀ * signedInd X u) =
            (Y.card : ℤ) * signedInd Y b₀ * σ * (M : ℤ) * signedInd X u *
              (chi u b₀ * chi u b₀) := by ring
        _ = (Y.card : ℤ) * signedInd Y b₀ * σ * (M : ℤ) * signedInd X u := by
          rw [hcu, mul_one]
    have hdisc : triadDisc X Y Z =
        (Y.card : ℤ) * signedInd Y b₀ * σ * (M : ℤ) * (X.card : ℤ) := by
      rw [triadDisc_eq, WalshK4Barrier.disc_eq_sum_walshPairRow]
      change ∑ u : U k, signedInd X u * walshPairRow Y Z u = _
      have hsumX : (∑ u : U k, signedInd X u ^ 2) = (X.card : ℤ) :=
        (WalshK4Barrier.sum_signedInd_sq_eq_iff X).mpr hXp
      calc
        ∑ u : U k, signedInd X u * walshPairRow Y Z u =
            ∑ u : U k,
              ((Y.card : ℤ) * signedInd Y b₀ * σ * (M : ℤ)) *
                signedInd X u ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hrow u]
          ring
        _ = (Y.card : ℤ) * signedInd Y b₀ * σ * (M : ℤ) *
              ∑ u : U k, signedInd X u ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        _ = (Y.card : ℤ) * signedInd Y b₀ * σ * (M : ℤ) * (X.card : ℤ) := by
          rw [hsumX]
    have hY0sq : signedInd Y b₀ ^ 2 = 1 :=
      signedInd_sq_eq_one_of_mem_pure hYp hb₀
    have hσsq : σ ^ 2 = 1 := by
      rcases hσ with h | h <;> simp [h]
    have hXM_int : (X.card : ℤ) * (M : ℤ) ^ 2 = (Z.card : ℤ) * 2 ^ k := by
      exact_mod_cast hXM
    calc
      triadDisc X Y Z ^ 2 =
          (X.card : ℤ) * (Y.card : ℤ) ^ 2 * ((X.card : ℤ) * (M : ℤ) ^ 2) *
            signedInd Y b₀ ^ 2 * σ ^ 2 := by
        rw [hdisc]
        ring
      _ = (X.card : ℤ) * (Y.card : ℤ) ^ 2 * ((Z.card : ℤ) * 2 ^ k) * 1 * 1 := by
        rw [hXM_int, hY0sq, hσsq]
      _ = (X.card : ℤ) * Y.card * Z.card * Y.card * 2 ^ k := by ring

end SignedSupportDAG
end FwzK4WalshCocycleBarrier
