import Theorems.Lem_QSampVerif_TriorthogonalDecoderPacketPauli
import Theorems.Lem_QSampVerif_CCZOneBadDecoderTrap

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary Distillation CCZInjection
open scoped Matrix Classical

private abbrev Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The reconstructed physical masks on the actual eleven measured
data-control packets, after the literal 177 decoder CNOTs. -/
def decoderMeasuredControlPads {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (j : Fin 11) : Pad (Positions v) :=
  let w := decoderHadamardWire j
  decoderPhysicalPadTable (decoderReconstructedPadTable i q) (transversalAddress w.2 w.1)

theorem decoderMeasuredControlPads_formula {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) :
    decoderMeasuredControlPads i q = decoderBellDataFault (reconstructedDecoderInput i q) :=
  funext (decoderPhysicalPadTable_reconstructed_at i q)

/-- Exact raw decoder Bell row with the already reconstructed physical
Paulis on its original data inputs and independent physical Pauli faults
at the actual measurements. The only additional factor is a unit phase. -/
theorem reconstructedDecoderBell_eq_effective {Ref : Type*} (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (x : Ref) :
    let d := decoderMeasuredControlPads i syn
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
    readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
      (bellPairBankDataFault v 11 d (encodeBellPairs v 11 π p r ψ)) raw x =
      (∏ j, sign ((decoder j).1.z ⬝ᵥ (d j).x + (decoder j).2.z ⬝ᵥ (d j).x)) *
        attackedBellPairs v 11 π p r e f ψ raw x := by
  dsimp only
  rw [readAttackedBellPairBank_dataFault,readAttackedBellPairBank_encoded]
  rw [show (fun i' : Fin 11 => ⟨(decoder i').1.x + (decoderMeasuredControlPads i syn i').x,
      (decoder i').1.z + (decoderMeasuredControlPads i syn i').z⟩) =
      (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1) from by
    rw [decoderMeasuredControlPads_formula]
    rfl]
  rw [show (fun i' : Fin 11 => ⟨(decoder i').2.x + (decoderMeasuredControlPads i syn i').x,(decoder i').2.z⟩) =
      (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2) from by
    rw [decoderMeasuredControlPads_formula]
    funext j
    simp only [decoderEffectiveFaults,addPhysicalPads,add_zero]]

/-- The actual decoder Bell row with its incoming reconstructed physical
Pauli vanishes upon a checked-trap hit at one of the 22 relevant
locations. The original physical pad keys and raw report are fixed. -/
theorem reconstructedDecoderBell_checkedTrap_zero {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (useTape : Tape v) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) (j : Fin 11 × Fin 2)
    (hAccept : decodeBellPairs v 11 π p r raw = some b)
    (hTrap : ¬ (oneBadReadSupport v split i useTape syn decoder (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := i) (.inr j)).unchecked) :
    readAttackedBellPairBank v 11 (fun l => (decoder l).1) (fun l => (decoder l).2)
      (bellPairBankDataFault v 11 (decoderMeasuredControlPads i syn) (encodeBellPairs v 11 π p r ψ)) raw = 0 := by
  funext x
  have h := oneBadDecoder_accepted_trap_zero v split i π useTape syn decoder p r ψ raw b j hAccept hTrap
  rw [reconstructedDecoderBell_eq_effective]
  rw [show attackedBellPairs v 11 π p r
    (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1)
    (fun j => (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2) ψ raw = 0 from h]
  simp

end QSampVerif.TriorthogonalCCZ
