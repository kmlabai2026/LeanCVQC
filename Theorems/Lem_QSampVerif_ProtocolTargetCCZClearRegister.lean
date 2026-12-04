import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauli
import Theorems.Lem_QSampVerif_ProtocolTargetCCZWholeRegister

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Matrix Classical

private abbrev W (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- The low-weight clear CCZ trajectory rejoins the complete original
live register. The part carried into later gates is precisely the
compiled logical CCZ on its named operands, with the retired lower
packets and the entire outside reference still present. -/
theorem targetCCZPauliWholeRegister_ccz {Ref : Type*} {v logical ambient : ℕ}
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before after : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical) (chosen : Fin 3 → Bool)
    (hInput : ∀ (i : Fin 3) j, place (useBankPacketIndex (.inl ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr i))),j) = before (operand i,j))
    (hOutput : ∀ (i : Fin 3) j, place (useBankPacketIndex (useBankWorkingRole chosen 10 i),j) = after (operand i,j))
    (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range place)
    (hKeep : ∀ i : OutsideSelection operand, ∀ j, after (i.val,j) = before (i.val,j))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (b : UseDecodedRecord) (ψ : Qubits logical → Ref → ℂ) (memory : AmbientPacketReference place → Ref)
    (q : ∀ s : Fin 10, W v s × W v s) (y : ∀ s : Fin 10, W v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    let zero : Pad (Positions v) := ⟨0,0⟩
    let spectator := targetCCZRegisterReference place before operand hOutside memory
    let localInput (z : Qubits 3) (t : AmbientPacketReference place) :=
      focusSelectedRegister operand (Equiv.refl _) (fun _ => zero) ψ z (spectator t)
    let initial (x : Qubits 6) (r : AmbientPacketReference place) := (magicState (x 0,x 1,x 2) : ℂ) * localInput ![x 3,x 4,x 5] r
    let ideal := logicalInstruction (.ccz (operand 0) (operand 1) (operand 2)) ψ
    let coeff := targetCCZPauliTrajectoryCoeff v split tracks π b q y 10 * (branchScale : ℂ)
    ∀ x : Qubits ambient,
      let bank := ambientPacketBasis place x
      let terminal := localTerminalUseBasis v split tracks chosen 0 bank.1
      let lower (j : Fin 6) :=
        let p := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm j
        terminal.1.2 p.1 p.2
      targetCCZPauliPlainTrajectory v split tracks π b initial q y 10 (terminal.2.1,(),lower,bank.2) =
        coeff * (nativeUseClearLower v tracks 3 lower *
          encodeRegister v logical (Equiv.refl _) (fun _ => zero) ideal (ambientPacketBasis after x).1 (memory bank.2)) := by
  intro zero spectator localInput initial ideal coeff x bank terminal lower
  have hLowStep := targetCCZPauliPlainTrajectory_ccz v split tracks π aux b localInput q y hY hLow
    terminal.2.1 lower bank.2
  rw [hLowStep]
  have hKeys : LivePreparedRoster.replaceKeys operand (fun _ => zero) (fun _ => zero) = fun _ => zero := by
    funext r
    by_cases hr : r ∈ Set.range operand
    · obtain ⟨i,rfl⟩ := hr
      exact LivePreparedRoster.replaceKeys_written operand _ _ i
    · exact LivePreparedRoster.replaceKeys_kept operand _ _ r (fun i hi => hr ⟨i,hi⟩)
  have hPlaced := (targetCCZWholeRegister_basis place before after operand chosen hInput hOutput hOutside hKeep
    (Equiv.refl _) (fun _ => zero) (fun _ => zero) ψ memory x).2
  rw [hKeys] at hPlaced
  rw [hPlaced]
  rfl

end QSampVerif
