import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalResidualBank
import Theorems.Lem_QSampVerif_ProtocolTargetPacketBankAverage
import Theorems.Lem_QSampVerif_NativePacketUniformReference

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev End (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length+C.outW.length

/-- Average every independent original pad remaining after the output
read. This leaves the joint work and retired bank fully mixed and
preserves exactly the outside marginal of the compatible clear row. -/
theorem targetChronologicalResidual_average {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R] [DecidableEq R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (ρ : Matrix (targetChronologicalBasis v lam C R hOut split tracks (End lam C))
      (targetChronologicalBasis v lam C R hOut split tracks (End lam C)) ℂ) :
    let A := (TargetResidualPacketIndex lam C hOut → Report v) × R
    let E : targetChronologicalBasis v lam C R hOut split tracks (End lam C) ≃ A :=
      targetChronologicalResidualBankBasis v lam C R hOut split tracks
    let ρ' : Matrix A A ℂ := ρ.submatrix E.symm E.symm
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (End lam C)
        P * ρ * Pᴴ) =
      (liveReference (TargetResidualPacketIndex lam C hOut → Report v)
        (@traceExtracted (TargetResidualPacketIndex lam C hOut → Report v) R _ ρ')).submatrix E E := by
  intro A E ρ'
  let key := targetChronologicalResidualBankKeys v lam C hOut
  let P (p : TargetResidualPacketIndex lam C hOut → Pad (Positions v)) :=
    packetBankPadMatrix π p ⊗ₖ (1 : Matrix R R ℂ)
  have hPad (s : OriginalTargetResidualPads v lam C hOut) :
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (End lam C) =
      (P (key s)).submatrix E E :=
    targetChronologicalResidualPad_packetBank hOut π split tracks (1 : Matrix R R ℂ) s
  let B := targetChronologicalBasis v lam C R hOut split tracks (End lam C)
  have hSum : (∑ s : OriginalTargetResidualPads v lam C hOut,
      let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (End lam C)
      P * ρ * Pᴴ) = ∑ s, (P (key s)).submatrix E E * ρ * ((P (key s)).submatrix E E)ᴴ := by
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun M : Matrix B B ℂ => M * ρ * Mᴴ) (hPad s)
  rw [hSum]
  exact @packetBankPadMatrix_indexed_average_on B (TargetResidualPacketIndex lam C hOut) R
    (OriginalTargetResidualPads v lam C hOut) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    v π E key ρ

end QSampVerif
