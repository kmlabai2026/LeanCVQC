import Theorems.Lem_QSampVerif_NativeSourceCanonicalPhase

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeSourceSavedPhaseKet nativeMarkedSecondLinear nativeSourcePhaseBranchKet

private theorem nativeSourceSavedLabel_ports {tape s : ℕ} (payload : Fin 36 ↪ Fin tape)
    (second : Fin s ↪ Fin tape) (base : Qubits tape) (raw : Qubits s) (row : DefectSetting)
    (hPayload : base ∘ payload = markedDefectPayloadBits row)
    (hOff : ∀ j, payload j ∉ Set.range second) :
    Steane.replaceBits second base raw ∘ (nativeSourceDecodedLabelPorts.trans payload) = row.2 := by
  funext j
  let i := markedDefectPayloadIndex (.inr j)
  change Steane.replaceBits second base raw (payload i) = row.2 j
  rw [Steane.replaceBits_outside second base raw (payload i) (hOff i)]
  have h := congrFun hPayload i
  simpa only [i,markedDefectPayloadBits,Equiv.symm_apply_apply,defectRecordBit,Function.comp_apply] using h

private theorem nativeSourceReady_saved {W A S B F : Prop} (h : W ∧ A ∧ S ∧ B ∧ F) : W ∧ A ∧ S ∧ F :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

/-- The saved phase's original decoded label stays on the private
formatter ports read by the same final verifier. -/
theorem nativeSourceCanonicalSavedCall {n κ level bits cap t : ℕ} {S : QFHEScheme} {f : Str → Str}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (coins : RSPAttemptCoins S κ level bits) (code : Str) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hFit : 36 ≤ cap)
    (hDecode : ∀ {width : ℕ} (raw : Template width) (a : Qubits width),
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let packet := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code packet raw)) =
        markedDefectPayload (axes,markedDefectLabels
          (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw)))) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let work := Padded.width M.toTM2ComputableAux cap t
    let w := nativeSourceCanonicalDiagnosisTemplate r s axes coins code
    let L := nativeSourceAttemptProgramLayout r s work
    let a := nativeSourceAttemptSeed r s work
    let old u := preparationBits (oldSourceLabel S κ level first axes (sourceFirstDecoder code) (coins.keygen,coins.encrypt,u))
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap →
    ∃ (T : NativeSourceLoggedCall n (regularTagWidth n) (nativeSourceAttemptTapeWidth r s work+2))
      (e : (Qubits r × Unit × Qubits next.outW.length) ≃ T.call.Report),
      T.call.input = regularTagInputWire n ∧ T.call.seed = nativeSourcePhaseBlock a (fun _ => false) ∧
      T.tests.length = 2 ∧
      (∃ hActive hScratch hApart,
        let d := nativeSourceTapeDiagnosisLayout n M L hFit (nativeSourceAttemptActive r s work)
          (nativeSourceAttemptScratch r s work) hActive hScratch hApart
        let layer := nativeSourceTapeDiagnosisCircuit M L w d next anchor pair z tail
        let second := nativeSourceFixedReply (reentryResponseStep next anchor []) [] (nativeSourceAttemptSecondRaw r s work)
        T.call.circuit = nativeSourceTapeFirstPhase first (rspAttemptFirstPacket (.prepare axes) coins)
          (nativeSourceAttemptFirstRaw r s work) layer ++
          Steane.embedCircuit (coreWire (regularTagWidth n+nativeSourceAttemptTapeWidth r s work) 2) second) ∧
      (∀ u, T.label (T.call.record (e u)) = old u.1) ∧
      ∀ u ψ, T.call.ket (e u) ψ = (Real.sqrt (nativeSourceCipherWeight S κ level) : ℂ)⁻¹ •
        nativeSourceSavedPhaseKet first next anchor axes (sourceFirstDecoder code) coins pair z tail u.1 u.2.2 ψ := by
  intro r s work w L a old hTime hCap
  let slices := nativeSourceAttemptSlices r s work
  let F := nativeSourceAttemptFirstRaw r s work
  let B := nativeSourceAttemptSecondRaw r s work
  let active := nativeSourceAttemptActive r s work
  let scratch := nativeSourceAttemptScratch r s work
  let ports := nativeSourceDecodedLabelPorts.trans (markedProgramRecordPorts M L hFit)
  have hActive : active ∉ Set.range L.work := nativeSourceTapeSlice_off slices (by decide : (3 : Fin 6) ≠ 5) _
  have hScratch : ∀ j, scratch j ∉ Set.range L.work := nativeSourceTapeSlice_off slices (by decide : (4 : Fin 6) ≠ 5)
  have hApart (j : Fin 42) : active ≠ scratch j := fun h =>
    nativeSourceTapeSlice_off slices (by decide : (3 : Fin 6) ≠ 4) _ ⟨j,h.symm⟩
  have hReady := nativeSourceCanonicalDiagnosis_ready first s work axes coins code f hDecode
  have hCompiler := nativeSourceTapeCompiledSavedPhase M L w hFit active scratch hActive hScratch hApart
    first next anchor axes (sourceFirstDecoder code) coins pair z tail F B a (nativeSourceAttemptSeed_blank r s work 0 (by decide))
    (nativeSourceTapeSlice_off slices (by decide : (0 : Fin 6) ≠ 5))
    (nativeSourceTapeSlice_off slices (by decide : (0 : Fin 6) ≠ 1))
    (nativeSourceTapeSlice_off slices (by decide : (1 : Fin 6) ≠ 5)) hTime hCap
    (fun u => nativeSourceReady_saved (hReady u))
  obtain ⟨record,T,e,_,hPayload,hCircuit,hInput,hSeed,hGuard,hRaw,hKet⟩ := hCompiler
  refine ⟨NativeSourceLoggedCall.phase T ports hGuard,e,hInput,hSeed,rfl,⟨hActive,hScratch,hApart,hCircuit⟩,?_,hKet⟩
  intro u
  change (NativeSourceLoggedCall.phase T ports hGuard).label (T.record (e u)) = old u.1
  rw [NativeSourceLoggedCall.phase_label T ports hGuard _ _ (hRaw u)]
  apply nativeSourceSavedLabel_ports (markedProgramRecordPorts M L hFit) B (record u.1)
    (reentryResponseReport next anchor [] u.2.2) (axes,old u.1) (hPayload u.1)
  intro j
  have hPort : markedProgramRecordPorts M L hFit j ∈ Set.range L.work := ⟨_,rfl⟩
  have hOff : markedProgramRecordPorts M L hFit j ∉ Set.range B := by
    rintro ⟨k,hk⟩
    exact nativeSourceTapeSlice_off slices (by decide : (1 : Fin 6) ≠ 5) k (hk.symm ▸ hPort)
  exact hOff

end QSampVerif.HNTest.NativeLabel
