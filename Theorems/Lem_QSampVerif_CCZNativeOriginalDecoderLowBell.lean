import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOutcomePads
import Theorems.Lem_QSampVerif_CCZPhysicalGateInstruments
import Theorems.Lem_QSampVerif_CCZOneBadDecoderLowBell

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev KeyTable (v : ℕ) := Fin 11 → Pad (Positions v) × Pad (Positions v)

private noncomputable def fixedBellDensity {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (raw : Fin 11 → BellRecord v) (decoded : Fin 11 → BellLabel)
    (p : KeyTable v) (A : (Fin 11 → Pad (Positions v)) → (Fin 11 → Pad (Positions v)) → Ref → ℂ) :
    Matrix Ref Ref ℂ :=
  let k j := (p j).1
  let u j := (p j).2
  if decodeBellPairs v 11 π k u raw = some decoded then amplitudeDensity (A k u) else 0

private theorem originalDecoderBellAccepted_lowerWeight {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (e f : Fin 11 → Pad (Positions v))
    (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (raw : Fin 11 → BellRecord v) (decoded : Fin 11 → BellLabel)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3^v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3^v) :
    let A k u := attackedBellPairs v 11 π k u e f ψ raw
    let H k u := measureRawPairs v 11 (encodeBellPairs v 11 π k u ψ) raw
    (∑ p : KeyTable v, fixedBellDensity π raw decoded p A) =
      if bellPairHistoryPasses v 11 π e f then ∑ p : KeyTable v, fixedBellDensity π raw decoded p H else 0 := by
  intro A H
  let E := rekeyBellPairTable e f
  have hTerm (p : KeyTable v) : fixedBellDensity π raw decoded p A =
      if bellPairHistoryPasses v 11 π e f then fixedBellDensity π raw decoded (E p) H else 0 := by
    ext r s
    have h := attackedBellPairs_rawDensity v 11 π (fun i => (p i).1) (fun i => (p i).2)
      e f ψ raw decoded r s he hf
    dsimp only at h
    by_cases hp : bellPairHistoryPasses v 11 π e f
    · rw [if_pos hp]
      simp only [hp,true_and] at h
      unfold fixedBellDensity
      simp only [amplitudeDensity,E,A,H,Matrix.ite_apply,Matrix.zero_apply,Matrix.vecMulVec_apply,Pi.star_apply]
      exact h
    · rw [if_neg hp]
      simp only [hp,false_and,if_false] at h
      unfold fixedBellDensity
      simp only [amplitudeDensity,A,Matrix.ite_apply,Matrix.zero_apply,Matrix.vecMulVec_apply,Pi.star_apply]
      exact h
  simp only [hTerm]
  by_cases hp : bellPairHistoryPasses v 11 π e f
  · simp only [hp,if_true]
    exact Equiv.sum_comp E (fun p => fixedBellDensity π raw decoded p H)
  · simp only [hp,if_false,Finset.sum_const_zero]

private theorem originalDecoderBellAccepted_conjugation {v : ℕ} {Ref Out : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v))
    (raw : Fin 11 → BellRecord v) (decoded : Fin 11 → BellLabel) (G : Matrix Out Ref ℂ)
    (A : (Fin 11 → Pad (Positions v)) → (Fin 11 → Pad (Positions v)) → Ref → ℂ) :
    (∑ p : KeyTable v, fixedBellDensity π raw decoded p (fun k u => G *ᵥ A k u)) =
      physicalConjugation G (∑ p : KeyTable v, fixedBellDensity π raw decoded p A) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold fixedBellDensity
  dsimp only
  split_ifs
  · exact (physicalConjugation_dyad G _ _).symm
  · rw [map_zero]

noncomputable def originalDecoderLiteralClearDensity {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (φ : (Fin 11 → BellRecord v) → Ref → ℂ) (G : Matrix Out Ref ℂ) :
    Matrix Out Out ℂ :=
  let m : ℕ → ℕ := fun _ => Width v
  let path := originalDecoderLiteralReadPath cap F π decoded
  let w k := path.select k (path.raw k)
  let accept (k : ℕ) (_ : Word v) := path.accept k
  let ξ (x : OriginalDecoderBasis v Ref 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  ∑ y : FutureUseOutcomes m w accept 0 11,
    let row := loadedSuffixPlain m (OriginalDecoderBasis v Ref) (originalDecoderPrepareAt v Ref π) w accept 0 11
      (futureUseMasksEquiv m 0 11 (fun j => q j)) y ξ
    amplitudeDensity (G *ᵥ (row ∘ (originalDecoderFinalBasis v Ref).symm))

private theorem originalDecoderLiteralClearDensity_eq {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (G : Matrix Out Ref ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length) :
    let raw j := originalDecoderClippedBell v cap (F.raw j.val)
    let e j := (originalDecoderHistoryPads q j).1
    let f j := (originalDecoderHistoryPads q j).2
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    let A k u := G *ᵥ attackedBellPairs v 11 π k u e f ψ raw
    (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded q φ G =
      ∑ p : KeyTable v, fixedBellDensity π raw decoded p A := by
  intro raw e f φ A
  let path := originalDecoderLiteralReadPath cap F π decoded
  let w k := path.select k (path.raw k)
  let accept (k : ℕ) (_ : Word v) := path.accept k
  have hSum := originalDecoderOutcomeSum_eq_bellDensity π w accept q raw φ G (fun j => rfl)
  dsimp only at hSum
  refine hSum.symm.trans ?_
  apply Finset.sum_congr rfl
  intro p _
  have hPass : (∀ j : Fin 11, w (0+j.val)+(physicalBellWordPad v 1 (fun _ => (p j).1) (fun _ => (p j).2)).1 ∈
        path.accept (0+j.val)) ↔ decodeBellPairs v 11 π (fun j => (p j).1) (fun j => (p j).2) raw = some decoded := by
    change (∀ j : Fin 11, path.select (0+j.val) (path.raw (0+j.val))+
      (physicalBellWordPad v 1 (fun _ => (p j).1) (fun _ => (p j).2)).1 ∈ path.accept (0+j.val)) ↔ _
    rw [← NativePacketReadPath.passes_table path 0 11,← originalDecoderPadTape_table]
    unfold path
    rw [originalDecoderLiteralReadPath_passes]
    rw [decodeBellPairs_eq_some]
    simp only [hWidth,true_and]
    rfl
  unfold fixedBellDensity
  dsimp only
  rw [if_congr hPass rfl rfl]
  split_ifs
  · dsimp only [A,φ]
    rw [encryptBellPackets_encode]
    congr 2
    funext r
    exact attackedPhysicalBellPackets_encoded v 11 π _ _ e f ψ raw r
  · rfl

/-- The original accepted eleven-Bell clear outcome density for one
low-weight history has the exact fault-free density or is zero,
with the very same native ciphertext continuation. -/
theorem originalDecoderLiteralClearDensity_lowWeight {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (G : Matrix Out Ref ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (originalDecoderHistoryPads q j).1).card < 3^v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (originalDecoderHistoryPads q j).2).card < 3^v) :
    let e j := (originalDecoderHistoryPads q j).1
    let f j := (originalDecoderHistoryPads q j).2
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    originalDecoderLiteralClearDensity π cap F decoded q φ G =
      if bellPairHistoryPasses v 11 π e f then
        originalDecoderLiteralClearDensity π cap F decoded (fun _ => (0,0)) φ G else 0 := by
  intro e f φ
  let t : ℂ := Fintype.card (Fin 11 → Word v)
  have ht : t ≠ 0 := by
    have : Nonempty (Fin 11 → Word v) := ⟨fun _ => 0⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply smul_right_injective _ ht
  change t • _ = t • _
  have hq := originalDecoderLiteralClearDensity_eq π cap F decoded q ψ G hWidth
  have h0 := originalDecoderLiteralClearDensity_eq π cap F decoded (fun _ => (0,0)) ψ G hWidth
  dsimp only at hq h0
  rw [hq,smul_ite,smul_zero,h0]
  let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
  let A k u := attackedBellPairs v 11 π k u e f ψ raw
  let H k u := measureRawPairs v 11 (encodeBellPairs v 11 π k u ψ) raw
  have hZero (j : Fin 11) : originalDecoderHistoryPads (v := v) (fun _ => (0,0)) j = (⟨0,0⟩,⟨0,0⟩) := by
    unfold originalDecoderHistoryPads bellFaultWordEquiv
    rfl
  have hClean (k u : Fin 11 → Pad (Positions v)) :
      attackedBellPairs v 11 π k u (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ raw = H k u := by
    funext r
    rw [← attackedPhysicalBellPackets_encoded]
    exact bellReadMatrix_clean v 11 (encodeBellPairs v 11 π k u ψ) raw r
  have hClean' (k u : Fin 11 → Pad (Positions v)) :
      attackedBellPairs v 11 π k u (fun j => (originalDecoderHistoryPads (fun _ => (0,0)) j).1)
        (fun j => (originalDecoderHistoryPads (fun _ => (0,0)) j).2) ψ raw = H k u := by
    simpa only [hZero] using hClean k u
  change (∑ p : KeyTable v, fixedBellDensity π raw decoded p (fun k u => G *ᵥ A k u)) =
    if bellPairHistoryPasses v 11 π e f then
      ∑ p : KeyTable v, fixedBellDensity π raw decoded p
        (fun k u => G *ᵥ attackedBellPairs v 11 π k u (fun j => (originalDecoderHistoryPads (fun _ => (0,0)) j).1)
          (fun j => (originalDecoderHistoryPads (fun _ => (0,0)) j).2) ψ raw) else 0
  simp only [hClean']
  rw [originalDecoderBellAccepted_conjugation π raw decoded G A]
  rw [originalDecoderBellAccepted_lowerWeight π e f ψ raw decoded he hf]
  by_cases h : bellPairHistoryPasses v 11 π e f
  · simp only [h,if_true]
    exact (originalDecoderBellAccepted_conjugation π raw decoded G H).symm
  · simp only [h,if_false,map_zero]

/-- An effective decoder history at arbitrary weight contributes
zero to the exact original accepted sum when it flips a checked trap. -/
theorem originalDecoderLiteralClearDensity_trapZero {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (G : Matrix Out Ref ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11)
    (hTrap : ¬ (MeasurementBasis.x.flipSupport (originalDecoderHistoryPads q j).1).map π.symm.toEmbedding ⊆
        MeasurementBasis.x.unchecked ∨
      ¬ (MeasurementBasis.z.flipSupport (originalDecoderHistoryPads q j).2).map π.symm.toEmbedding ⊆
        MeasurementBasis.z.unchecked) :
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    originalDecoderLiteralClearDensity π cap F decoded q φ G = 0 := by
  intro φ
  let t : ℂ := Fintype.card (Fin 11 → Word v)
  have ht : t ≠ 0 := by
    have : Nonempty (Fin 11 → Word v) := ⟨fun _ => 0⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply smul_right_injective _ ht
  change t • _ = t • 0
  have h := originalDecoderLiteralClearDensity_eq π cap F decoded q ψ G hWidth
  dsimp only at h
  rw [h,smul_zero]
  apply Finset.sum_eq_zero
  intro p _
  unfold fixedBellDensity
  dsimp only
  split_ifs with hp
  · rw [attackedBellPairs_accepted_trap_zero v 11 π _ _ _ _ ψ _ decoded hp j hTrap,Matrix.mulVec_zero]
    ext a b
    simp [amplitudeDensity,Matrix.vecMulVec_apply]
  · rfl

end QSampVerif.TriorthogonalCCZ
