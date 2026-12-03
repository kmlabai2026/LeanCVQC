import Theorems.Lem_QSampVerif_CCZNativeFaultHistory
import Theorems.Lem_QSampVerif_CCZNativeLowWeightDirectSlice
import Theorems.Lem_QSampVerif_CCZPhysicalBellReplay
import Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell

set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

/-- The bit-flip words for independent post-CNOT X/Z packet faults. -/
def bellPacketFaultWord (v n : ℕ) (e f : Fin n → Pad (Positions v)) : BellWord v n :=
  packBellWords v n (fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i)))

private theorem bellPacketFaultWord_unpack (v n : ℕ) (e f : Fin n → Pad (Positions v))
    (w : BellWord v n) :
    (packBellWords v n).symm (w + bellPacketFaultWord v n e f) =
      (packBellWords v n).symm w +
        fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i)) := by
  apply (packBellWords v n).injective
  rw [Equiv.apply_symm_apply, packBellWords_add, Equiv.apply_symm_apply]
  rfl

/-- The native H Fourier flip coordinate is exactly the two recovered
measured packet flips in their original positions. -/
theorem nativeUseHadamardFaultWord_eq (v : ℕ) (h : Fin 4)
    (q : BellWord v 1 × BellWord v 1) :
    bellPacketFaultWord v 1 (fun _ => nativeUseFaultPacket v (.hadamard h) q false)
      (fun _ => nativeUseFaultPacket v (.hadamard h) q true) = q.1 := by
  apply (packBellWords v 1).symm.injective
  unfold bellPacketFaultWord
  rw [Equiv.symm_apply_apply]
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact Prod.ext (nativeUseHadamardFault_flipMask v h q false) (nativeUseHadamardFault_flipMask v h q true)

/-- The native controlled Fourier flip coordinate is precisely the table of
the sixteen packet flips across both Bell layers. -/
theorem nativeUseControlledFaultWord_eq (v : ℕ) (c : Fin 3)
    (q : BellWord v 8 × BellWord v 8) :
    bellPacketFaultWord v 8 (fun i => nativeUseFaultPacket v (.controlled c) q (i,false))
      (fun i => nativeUseFaultPacket v (.controlled c) q (i,true)) = q.1 := by
  apply (packBellWords v 8).symm.injective
  unfold bellPacketFaultWord
  rw [Equiv.symm_apply_apply]
  funext i
  exact Prod.ext (nativeUseControlledFault_flipMask v c q i false)
    (nativeUseControlledFault_flipMask v c q i true)

private theorem decodeUnpaddedBell_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (r : BellRecord v) (b : BellLabel) :
    decodeBell v π ⟨0,0⟩ ⟨0,0⟩ r = some b ↔
      (MeasurementBasis.x).decode v π ⟨0,0⟩ r.1 = some b.1 ∧
        (MeasurementBasis.z).decode v π ⟨0,0⟩ r.2 = some b.2 := by
  rcases b with ⟨x,z⟩
  have hz : cnotPadUpdate (⟨0,0⟩ : Pad (Positions v)) ⟨0,0⟩ =
      (⟨0,0⟩,⟨0,0⟩) := by simp [cnotPadUpdate]
  unfold decodeBell MeasurementBasis.decode
  rw [hz]
  cases decodeRawX (strictDecX (Steane.checks v)) π ⟨0,0⟩ r.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π ⟨0,0⟩ r.2 <;> simp

/-- A strict unpadded Bell table under packetwise low-weight faults keeps its
entire original decoded table exactly when all local trap checks pass. -/
theorem strictBellWords_shifted_lowWeight (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (w : BellWord v n) (b : Fin n → BellLabel)
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (hW : w ∈ strictBellWords v n π b) :
    decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        ((packBellWords v n).symm (w + bellPacketFaultWord v n e f)) =
      if bellPairHistoryPasses v n π e f then some b else none := by
  let r := (packBellWords v n).symm w
  let a : Fin n → BellRecord v := fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i))
  have hW' (i : Fin n) :
      (MeasurementBasis.x).decode v π ⟨0,0⟩ (r i).1 = some (b i).1 ∧
        (MeasurementBasis.z).decode v π ⟨0,0⟩ (r i).2 = some (b i).2 := by
    have h := hW
    simp only [strictBellWords, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h i
  rw [bellPacketFaultWord_unpack]
  have hX (i : Fin n) :
      (MeasurementBasis.x).decode v π ⟨0,0⟩ ((r + a) i).1 =
        if (MeasurementBasis.x).undetectedFlip v π (e i) then some (b i).1 else none :=
    decodeUnpaddedWord_lowWeight v .x π (e i) (r i).1 (b i).1 (he i) (hW' i).1
  have hZ (i : Fin n) :
      (MeasurementBasis.z).decode v π ⟨0,0⟩ ((r + a) i).2 =
        if (MeasurementBasis.z).undetectedFlip v π (f i) then some (b i).2 else none :=
    decodeUnpaddedWord_lowWeight v .z π (f i) (r i).2 (b i).2 (hf i) (hW' i).2
  let D := decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (r + a)
  change D = _
  by_cases h : bellPairHistoryPasses v n π e f
  · rw [if_pos h]
    apply (decodeBellPairs_eq_some v n π _ _ _ _).2
    intro i
    exact (decodeUnpaddedBell_eq v π _ _).2 ⟨(hX i).trans (if_pos (h i).1), (hZ i).trans (if_pos (h i).2)⟩
  · rw [if_neg h]
    cases hd : D with
    | none => rfl
    | some c =>
      exfalso
      apply h
      intro i
      have hi := (decodeBellPairs_eq_some v n π _ _ _ c).1 hd i
      have hc := (decodeUnpaddedBell_eq v π _ _).1 hi
      rw [hX, hZ] at hc
      rcases hc with ⟨hx,hz⟩
      constructor
      · by_contra hn
        rw [if_neg hn] at hx
        cases hx
      · by_contra hn
        rw [if_neg hn] at hz
        cases hz

private theorem measureRawPairs_unpadded {A : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (φ : (Fin n → BellLabel) → A → ℂ) (raw : Fin n → BellRecord v) (a : A) :
    measureRawPairs v n (encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ)
      (fun i => ((raw i).1 ∘ π, (raw i).2 ∘ π)) a =
    measureRawPairs v n (encodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ) raw a := by
  let p : Fin n → Pad (Positions v) := fun _ => ⟨0,0⟩
  let ψ := encodeBellPairs v n (Equiv.refl _) p p φ
  have h := measureRawPairs_orientedPads v n π p p ψ raw a
  rw [encryptBellPackets_encode] at h
  have hC (i : Fin n) : cnotPadUpdate (p i) (p i) = (⟨0,0⟩,⟨0,0⟩) := by
    simp [p, cnotPadUpdate]
  have hReports : orientBellReports π p p raw = fun i => ((raw i).1 ∘ π, (raw i).2 ∘ π) := by
    funext i
    simp only [orientBellReports, hC, rawXIndex, rawZIndex, add_zero]
  simp only [hC, dotProduct_zero, zero_dotProduct, PauliBinary.sign_zero, mul_one, Finset.prod_const_one,
    one_mul, hReports] at h
  exact h.symm

/-- On the initialized encoded slice the literal loaded Bell read gives the
ideal logical Bell projection times a raw-record scalar independent of data
and reference, or the zero amplitude when a low-weight packet check fails. -/
theorem physicalBellRead_acceptedSlice_lowWeight {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (ψ : C → ℂ)
    (φ : (Fin n → BellLabel) → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ raw a)
    (w : BellWord v n) (b : Fin n → BellLabel) (e f : Fin n → Pad (Positions v))
    (hW : w ∈ strictBellWords v n π b)
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v) (a : A) :
    let y := w + bellPacketFaultWord v n e f
    let raw := (packBellWords v n).symm y
    (preparePhysicalBellRead v n π P *ᵥ ψ) (y,a) =
      if bellPairHistoryPasses v n π e f then
        (∏ i, bellScale v ⟨0,0⟩ ⟨0,0⟩ (raw i)) * logicalBellPairs n φ b a
      else 0 := by
  dsimp only
  rw [preparePhysicalBellRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ :=
    funext fun raw => funext (hEncode raw)
  rw [hInput, measureRawPairs_unpadded]
  have hd := strictBellWords_shifted_lowWeight v n π e f w b he hf hW
  by_cases h : bellPairHistoryPasses v n π e f
  · rw [if_pos h] at hd ⊢
    exact parallelEncryptedBell_branch v n π _ _ φ _ b hd a
  · rw [if_neg h] at hd ⊢
    exact measureRawPairs_reject_zero v n π _ _ φ _ a hd

/-- A surviving shifted Bell table enforces the checked trap-support
restriction at every constituent packet, at arbitrary fault weight. -/
theorem strictBellWords_shifted_support (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (w : BellWord v n) (b : Fin n → BellLabel)
    (hW : w ∈ strictBellWords v n π b)
    (hAccept : decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      ((packBellWords v n).symm (w + bellPacketFaultWord v n e f)) ≠ none) :
    ∀ i, ((MeasurementBasis.x).flipSupport (e i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport (f i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked := by
  let r := (packBellWords v n).symm w
  let a : Fin n → BellRecord v := fun i => ((MeasurementBasis.x).flipMask (e i), (MeasurementBasis.z).flipMask (f i))
  rw [bellPacketFaultWord_unpack] at hAccept
  change decodeBellPairs v n π _ _ (r+a) ≠ none at hAccept
  cases hDec : decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (r+a) with
  | none => exact False.elim (hAccept hDec)
  | some label =>
    intro i
    simp only [strictBellWords, Finset.mem_filter, Finset.mem_univ, true_and] at hW
    have h := (decodeUnpaddedBell_eq v π _ _).1 ((decodeBellPairs_eq_some v n π _ _ _ _).1 hDec i)
    constructor
    · apply shiftedUnpaddedWord_support_of_decode v .x π (e i) (r i).1
      · rw [(hW i).1]; exact Option.some_ne_none _
      · change (MeasurementBasis.x).decode v π ⟨0,0⟩ ((r+a) i).1 ≠ none
        rw [h.1]; exact Option.some_ne_none _
    · apply shiftedUnpaddedWord_support_of_decode v .z π (f i) (r i).2
      · rw [(hW i).2]; exact Option.some_ne_none _
      · change (MeasurementBasis.z).decode v π ⟨0,0⟩ ((r+a) i).2 ≠ none
        rw [h.2]; exact Option.some_ne_none _

/-- Touching a checked trap at any original Bell packet makes the whole
compatible law's encoded slice vanish, even with joint input entanglement. -/
theorem physicalBellRead_acceptedSlice_trap_zero {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (ψ : C → ℂ)
    (φ : (Fin n → BellLabel) → A → ℂ)
    (hEncode : ∀ raw a, (P *ᵥ ψ) (raw,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ raw a)
    (w : BellWord v n) (b : Fin n → BellLabel) (e f : Fin n → Pad (Positions v))
    (hW : w ∈ strictBellWords v n π b)
    (hTrap : ¬ ∀ i, ((MeasurementBasis.x).flipSupport (e i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport (f i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked) (a : A) :
    (preparePhysicalBellRead v n π P *ᵥ ψ) (w + bellPacketFaultWord v n e f,a) = 0 := by
  rw [preparePhysicalBellRead_apply]
  have hInput : (fun raw a => (P *ᵥ ψ) (raw,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ :=
    funext fun raw => funext (hEncode raw)
  rw [hInput, measureRawPairs_unpadded]
  apply measureRawPairs_reject_zero
  by_contra h
  exact hTrap (strictBellWords_shifted_support v n π e f w b hW h)

end QSampVerif.CCZInjection
