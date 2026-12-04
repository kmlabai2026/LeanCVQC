import Theorems.Lem_QSampVerif_NativeSourceSparseIdealReply
import Theorems.Lem_QSampVerif_NativeSourceIdealClockDyad

set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeMarkedRoundBranch nativeMarkedSecondLinear nativeSourceOriginalPacket resetMarkedReport

/-- The fixed ideal physical branch acts by the original ideal word
at its complete cipher and raw reports. -/
theorem nativeSourceIdealPhysicalWord_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (diag : DefectSetting) (r : SourceRecord S κ L first) (w : Qubits 19) (phase : Bool)
    (label : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) :
    let packet := nativeSourceOriginalPacket S κ L first reference r
    let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from r.2.2)
    let twirl : IdealTwirlCoins := (phase,nativeTwirlTapePrefix (18 : Fin 19) w)
    nativeMarkedRoundBranch next anchor diag false false ⟨.ideal,axes,w,phase⟩ [] label raw firstKet =
      nativeMarkedSecondLinear next anchor [] raw
        (nativeSourceIdealRecordedWord S κ L first next anchor axes reference r twirl label ψ) := by
  intro packet firstKet twirl
  let word := nativeIdealTwirlWord n twirl ++ reconstructionCircuit (retainedLabelLayout n) axes
  let prepared := runLayered word (retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ firstKet))
  let visible := resetMarkedReport label prepared
  let recorded := nativeSourceIdealRecordedWord S κ L first next anchor axes reference r twirl label ψ
  let after := nativeMarkedSecondLinear next anchor [] raw
  have hPart : visible = recorded := (retainedRecordedKet_chart label prepared).symm
  have h := nativeMarkedRoundBranch_ideal_raw next anchor diag axes w phase false label raw firstKet
  exact (h.trans (if_pos rfl)).trans (congrArg (fun v => after v) hPart)

/-- Apply the original ideal reserved reply in matrix coordinates on
its normalized recorded ket. -/
theorem nativeSourceIdealPhysicalWord_matrix {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (diag : DefectSetting) (r : SourceRecord S κ L first) (w : Qubits 19) (phase : Bool)
    (label : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) (before : QState (regularTagWidth n))
    (hBefore : before = nativeSourceIdealRecordedWord S κ L first next anchor axes reference r
      (phase,nativeTwirlTapePrefix (18 : Fin 19) w) label ψ) :
    let packet := nativeSourceOriginalPacket S κ L first reference r
    let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from r.2.2)
    (nativeMarkedSecondLinear next anchor [] raw).toMatrix' *ᵥ before =
      nativeMarkedRoundBranch next anchor diag false false ⟨.ideal,axes,w,phase⟩ [] label raw firstKet := by
  intro packet firstKet
  let after := nativeMarkedSecondLinear next anchor [] raw
  have hPhysical := nativeSourceIdealPhysicalWord_eq S κ L first next anchor axes reference diag r w phase label raw ψ
  exact (LinearMap.toMatrix'_mulVec after before).trans
    ((congrArg (fun v : QState (regularTagWidth n) => after v) hBefore).trans hPhysical.symm)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
