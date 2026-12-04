import Theorems.Lem_QSampVerif_NativeSourceLoggedCall
import Theorems.Lem_QSampVerif_NativeSourceTapeCompiledPhase
import Theorems.Lem_QSampVerif_NativeSourceTapeRealLabel
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeSourceReconstructedPhaseKet nativeMarkedSecondLinear nativeSourcePhaseBranchKet

/-- The actual bounded diagnosis work, original raw rows and private
phase flags share one canonical local allocation. -/
def nativeSourceCanonicalDiagnosisTemplate {S : QFHEScheme} {κ level bits : ℕ}
    (r s : ℕ) (axes : SourceAxisRequest) (coins : RSPAttemptCoins S κ level bits) (code : Str) :
    Template (r+s) :=
  nativeSourceFixedDiagnosisTemplate axes (S.gen κ level (List.ofFn coins.keygen)).1 code
    (rspAttemptFirstPacket (.prepare axes) coins) (nativeSourceAttemptFirstTemplate r s)

/-- Every accepting reconstructed phase produces exactly the protected
label read by the terminal verifier, on the original canonical slice. -/
theorem nativeSourceCanonicalReconstructedCall {n κ level bits cap t : ℕ} {S : QFHEScheme} {f : Str → Str}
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
    let A := nativeSourceAttemptAnswer r s work
    let a := nativeSourceAttemptSeed r s work
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap →
    ∃ (T : NativeSourceLoggedCall n (regularTagWidth n) (nativeSourceAttemptTapeWidth r s work+2))
      (e : (Qubits r × Qubits 9 × Qubits next.outW.length) ≃ T.call.Report),
      T.call.input = regularTagInputWire n ∧ T.call.seed = nativeSourcePhaseBlock a (fun _ => false) ∧
      T.tests.length = 2 ∧
      (∃ hActive hScratch hApart,
        let d := nativeSourceTapeDiagnosisLayout n M L hFit (nativeSourceAttemptActive r s work)
          (nativeSourceAttemptScratch r s work) hActive hScratch hApart
        let layer := nativeSourceTapeDiagnosisCircuit M L w d next anchor pair z tail
        let second := (nativeSourceTapeReentryLayout n (nativeSourceAttemptTapeWidth r s work) A).moveLabel ++
          nativeSourceFixedReply (reentryResponseStep next anchor []) [] (nativeSourceAttemptSecondRaw r s work)
        T.call.circuit = nativeSourceTapeFirstPhase first (rspAttemptFirstPacket (.prepare axes) coins)
          (nativeSourceAttemptFirstRaw r s work) layer ++
          Steane.embedCircuit (coreWire (regularTagWidth n+nativeSourceAttemptTapeWidth r s work) 2) second) ∧
      (∀ u, T.label (T.call.record (e u)) = u.2.1) ∧
      ∀ u ψ, T.call.ket (e u) ψ = (Real.sqrt (nativeSourceCipherWeight S κ level) : ℂ)⁻¹ •
        nativeSourceReconstructedPhaseKet first next anchor axes (sourceFirstDecoder code) coins pair z tail ψ u.1 u.2.1 u.2.2 := by
  intro r s work w L A a hTime hCap
  let slices := nativeSourceAttemptSlices r s work
  let F := nativeSourceAttemptFirstRaw r s work
  let B := nativeSourceAttemptSecondRaw r s work
  let active := nativeSourceAttemptActive r s work
  let scratch := nativeSourceAttemptScratch r s work
  have hActive : active ∉ Set.range L.work := nativeSourceTapeSlice_off slices (by decide : (3 : Fin 6) ≠ 5) _
  have hScratch : ∀ j, scratch j ∉ Set.range L.work := nativeSourceTapeSlice_off slices (by decide : (4 : Fin 6) ≠ 5)
  have hApart (j : Fin 42) : active ≠ scratch j := fun h =>
    nativeSourceTapeSlice_off slices (by decide : (3 : Fin 6) ≠ 4) _ ⟨j,h.symm⟩
  have hAB : ∀ j, A j ∉ Set.range B := nativeSourceTapeSlice_off slices (by decide : (2 : Fin 6) ≠ 1)
  have hReady := nativeSourceCanonicalDiagnosis_ready first s work axes coins code f hDecode
  have hCompiler := nativeSourceTapeCompiledReconstructedPhase M L w hFit active scratch hActive hScratch hApart
    first next anchor axes (sourceFirstDecoder code) coins pair z tail F A B a (nativeSourceAttemptSeed_blank r s work 0 (by decide))
    (nativeSourceTapeSlice_off slices (by decide : (2 : Fin 6) ≠ 5))
    (nativeSourceTapeSlice_off slices (by decide : (1 : Fin 6) ≠ 5))
    (nativeSourceTapeSlice_off slices (by decide : (1 : Fin 6) ≠ 2))
    (nativeSourceTapeSlice_off slices (by decide : (0 : Fin 6) ≠ 5))
    (nativeSourceTapeSlice_off slices (by decide : (0 : Fin 6) ≠ 2))
    (nativeSourceTapeSlice_off slices (by decide : (0 : Fin 6) ≠ 1)) hAB hTime hCap hReady
  obtain ⟨record,T,e,_,hCircuit,hInput,hSeed,hGuard,hRaw,hKet⟩ := hCompiler
  refine ⟨NativeSourceLoggedCall.phase T A hGuard,e,hInput,hSeed,rfl,⟨hActive,hScratch,hApart,hCircuit⟩,?_,hKet⟩
  intro u
  change (NativeSourceLoggedCall.phase T A hGuard).label (T.record (e u)) = u.2.1
  rw [NativeSourceLoggedCall.phase_label T A hGuard _ _ (hRaw u)]
  funext j
  exact (Steane.replaceBits_outside B _ _ _ (hAB j)).trans (Steane.replaceBits_inside A _ _ j)

end QSampVerif.HNTest.NativeLabel
