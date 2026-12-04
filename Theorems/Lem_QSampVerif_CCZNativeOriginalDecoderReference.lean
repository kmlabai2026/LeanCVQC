import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLiteral
import Theorems.Lem_QSampVerif_NativePacketUniformReference

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)

/-- The actual original decoder response coefficients, retaining the
complete adaptive reply record, conserve normalized reference mass
across all eleven original Bell rounds. -/
theorem originalDecoderDirectHistory_uniform_reference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (OriginalDecoderBasis v Ref 0) ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    letI := nativePacketPauliHistoryFintype m step 11
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (step j).outW.length => originalDecoderBellSelector v cap raw
    let W (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v Ref (Equiv.refl _) j
    (∑ hist : NativePacketPauliHistory m step 11,
      refMass (nativePacketUniformReference (OriginalDecoderBasis v Ref 11))
        (nativePreparedPacketDirectHistoryOperator m step select next initial W G 11 hist)) =
      refMass (nativePacketUniformReference (OriginalDecoderBasis v Ref 0)) G := by
  intro m select W
  apply nativePreparedPacketDirectHistory_reference_on m step select next initial W G
    (fun j => nativePacketUniformReference (OriginalDecoderBasis v Ref j)) 11
  intro j hj tr
  apply Eq.symm
  apply nativePreparedPacketReference_uniform
  · exact originalDecoderPrepareAt_isometry v Ref (Equiv.refl _) j hj
  · exact Fintype.card_congr ((originalDecoderBasisSplit v Ref j hj).trans
      ((packBellWords v 1).prodCongr (Equiv.refl _)))

end QSampVerif.TriorthogonalCCZ
