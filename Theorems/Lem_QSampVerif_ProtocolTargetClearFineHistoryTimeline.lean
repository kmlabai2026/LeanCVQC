import Theorems.Lem_QSampVerif_ProtocolTargetClearFineRefinement
import Theorems.Lem_QSampVerif_ProtocolTargetClearGateHistoryTimeline

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4050000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

private theorem nativePlainMass_at_eq {B : ℕ → Type*} [∀ j, Fintype (B j)] (flow : ∀ j, B j → ℂ)
    {i j : ℕ} (e : i = j) : nativePlainMass (flow i) = nativePlainMass (flow j) := by
  cases e
  rfl

/-- The exact clear Born factor of the original complete native
trajectory is the reduced fine-history weight, on arbitrary initial
live and retired amplitudes. -/
theorem targetClearFineHistoryMass_eq_actual {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (q : ∀ j, Word v lam C j × Word v lam C j) (y : ∀ j, Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let χ : B 0 → ℂ := targetClearLoadedGate orders 0 ψ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let flow := loadedClearTimeline U (fun j => y j+(q j).1) χ
    nativePlainMass (flow (physicalReadPathEnd 0 (targetReadRounds lam C).length)) =
      targetClearFineHistoryMass R hOut π split tracks (fun j => (q j).1) ψ
        (targetClearFineHistoryOfAbsoluteWords π b output y hY) := by
  intro B U χ flow
  let row := targetClearFineHistoryOfAbsoluteWords π b output y hY
  let passed := targetClearGateHistoryRow π split tracks (fun j => (q j).1) 0 (Last lam C) (by rw [Nat.zero_add]) row.1 ψ
  let k := Start lam C
  let h := C.outW.length
  have hGateEnd : physicalReadPathEnd 0 (Last lam C) ≤ Last lam C := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
  have hGate := targetClearTimeline_actualGateHistory R hOut π split tracks b output orders hOrder q y hY χ
    0 (Last lam C) (by rw [Nat.zero_add]) ψ rfl
  have hPassed : flow (targetReadGateStart lam C (physicalReadPathEnd 0 (Last lam C))) =
      targetClearLoadedGate orders (physicalReadPathEnd 0 (Last lam C)) passed ∘ Equiv.cast
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (physicalReadPathEnd 0 (Last lam C)) hGateEnd) :=
    hGate
  have hStart := targetClearFineHistoryTerminalInput_at R hOut split tracks orders flow passed hPassed
  have hTerm := targetClearTimeline_terminalFineRow R hOut π split tracks b q y χ
  change flow (physicalReadPathEnd k h) = targetChronologicalTerminalFineRow R hOut π split tracks
    (fun j => (q (k+j.val)).1) row.2 (flow k) at hTerm
  rw [hStart] at hTerm
  have hEnd : physicalReadPathEnd 0 (targetReadRounds lam C).length = physicalReadPathEnd k h := by
    rw [physicalReadPathEnd_eq_add,physicalReadPathEnd_eq_add,Nat.zero_add,targetReadRounds_length_eq,targetTerminalWires_length]
  exact (nativePlainMass_at_eq flow hEnd).trans (congrArg nativePlainMass hTerm)

end QSampVerif
