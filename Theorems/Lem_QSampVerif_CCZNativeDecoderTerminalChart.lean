import Theorems.Lem_QSampVerif_CCZNativeDecoderLivePlacement

set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 2900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The original decoder's 42 data packets and its two fresh packets
for each of the eleven H reads. -/
abbrev NativeDecoderBank := (Fin 3 × Fin 14) ⊕ (Fin 11 × Fin 2)

/-- An H read retains its first resource packet and original data as
the raw Bell pair, and installs its second resource packet as live data. -/
def decoderTerminalRelabel : NativeDecoderBank → NativeDecoderBank
  | .inl p =>
    if h : decoderHadamards.idxOf p < 11 then .inr (⟨decoderHadamards.idxOf p,h⟩,1) else .inl p
  | .inr (g,b) => if b = 1 then .inl (decoderHadamardWire g) else .inr (g,b)

private theorem decoderHadamardWire_idx (g : Fin 11) : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
  decoderHadamards_nodup.idxOf_getElem g.val g.isLt

theorem decoderTerminalRelabel_involutive : Function.Involutive decoderTerminalRelabel := by
  intro a
  rcases a with p | ⟨g,b⟩
  · by_cases h : decoderHadamards.idxOf p < 11
    · rw [show decoderTerminalRelabel (.inl p) = .inr (⟨decoderHadamards.idxOf p,h⟩,1) from dif_pos h]
      change (if (1 : Fin 2) = 1 then (Sum.inl (decoderHadamardWire ⟨decoderHadamards.idxOf p,h⟩) : NativeDecoderBank)
        else .inr (⟨decoderHadamards.idxOf p,h⟩,1)) = .inl p
      rw [if_pos rfl]
      exact congrArg Sum.inl (List.getElem_idxOf h)
    · rw [show decoderTerminalRelabel (.inl p) = .inl p from dif_neg h]
      exact dif_neg h
  · fin_cases b
    · rfl
    · change decoderTerminalRelabel (decoderTerminalRelabel (.inr (g,1))) = _
      have h : decoderHadamards.idxOf (decoderHadamardWire g) < 11 := by rw [decoderHadamardWire_idx]; exact g.isLt
      rw [show decoderTerminalRelabel (.inr (g,1)) = .inl (decoderHadamardWire g) by
        change (if (1 : Fin 2) = 1 then (Sum.inl (decoderHadamardWire g) : NativeDecoderBank) else .inr (g,1)) = _
        rw [if_pos rfl]]
      rw [show decoderTerminalRelabel (.inl (decoderHadamardWire g)) =
        .inr (⟨decoderHadamards.idxOf (decoderHadamardWire g),h⟩,1) from dif_pos h]
      exact congrArg (fun j : Fin 11 => Sum.inr (j,(1 : Fin 2))) (Fin.ext (decoderHadamardWire_idx g))

def decoderTerminalRelabelEquiv : NativeDecoderBank ≃ NativeDecoderBank :=
  decoderTerminalRelabel_involutive.toPerm decoderTerminalRelabel

/-- The mathematical relabeling is precisely the physical packet row
written by the original decoder, with its member selections already fixed. -/
def decoderBankAux (member : Fin 14 → Fin 3 → Bool) : NativeDecoderBank → CCZNodeAuxPacket
  | .inl (r,i) => CCZNodeAuxPacket.useOutput (member i) i r
  | .inr (g,b) => CCZNodeAuxPacket.decoderH g b

theorem decoderBankAux_terminalWork (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) :
    decoderBankAux member (decoderTerminalRelabelEquiv (.inl p)) = CCZNodeAuxPacket.decoderPacketAfter member 11 p := by
  change decoderBankAux member (decoderTerminalRelabel (.inl p)) = _
  unfold CCZNodeAuxPacket.decoderPacketAfter
  change decoderBankAux member (if h : decoderHadamards.idxOf p < 11 then .inr (⟨decoderHadamards.idxOf p,h⟩,1) else .inl p) =
    if h : decoderHadamards.idxOf p < 11 then CCZNodeAuxPacket.decoderH ⟨decoderHadamards.idxOf p,h⟩ 1
    else CCZNodeAuxPacket.useOutput (member p.2) p.2 p.1
  by_cases hp : decoderHadamards.idxOf p < 11
  · rw [dif_pos hp,dif_pos hp]
    rfl
  · rw [dif_neg hp,dif_neg hp]
    rfl

theorem decoderBankAux_terminalRead (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) (b : Fin 2) :
    decoderBankAux member (decoderTerminalRelabelEquiv (.inr (g,1-b))) =
      (cczDecoderBellPacketChoice g b).selected member := by
  fin_cases b
  · change decoderBankAux member (decoderTerminalRelabelEquiv (.inr (g,1))) =
      (cczDecoderBellPacketChoice g 0).selected member
    rw [cczDecoderBellPacketChoice_data]
    rfl
  · change decoderBankAux member (decoderTerminalRelabelEquiv (.inr (g,0))) =
      (cczDecoderBellPacketChoice g 1).selected member
    rw [cczDecoderBellPacketChoice_first]
    rfl

end QSampVerif.TriorthogonalCCZ
