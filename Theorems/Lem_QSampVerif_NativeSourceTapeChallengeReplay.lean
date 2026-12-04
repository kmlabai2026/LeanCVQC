import Theorems.Lem_QSampVerif_NativeSourceTapePreparedCut
import Theorems.Lem_QSampVerif_NativeSourceFixedBellRecord

set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- The comparison at the literal cut has the acceptance of the
complete chronological circuit with the original encrypted response
and its ordered raw copy. The continuation acts on the physical chart
and the challenge report remains available as a spectator. -/
theorem nativeSourceTapePreparedCut_recordedCircuit (n tape k extra K C : ℕ) (a : Qubits tape)
    (stages : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1)+tape))
    (first : RoundStep (nativeSourceWidth n k+tape)) (G : Layered (nativeSourceWidth n (k+extra)+tape))
    (answer : Fin (nativeSourceWidth n (k+extra)+tape)) (ek ct : Str) :
    let m := nativeSourceWidth n (k+extra)+tape
    let prep := nativeSourceTapePrepareCut n tape k a stages
    let core := nativeSourceTapeFuturePlacement n tape k extra
    let e := nativePlacedSourceBodyCore first prep core answer K C
    let s := placeSourceRound core first
    let msg := tup [ek,ct]
    let out := s.outW
    let data := NativeForgottenReport.dataWire m out.length
    let all := Steane.embedCircuit data (Steane.embedCircuit core prep) ++
      recordFixedReply s msg ++ Steane.embedCircuit data G
    nativePublicSourceBranchValue first prep core answer K C (Steane.embedCircuit e G) (e answer) ek ct =
      ∑ x : Qubits (m+out.length), if x (data answer) then ‖runLayered all (zeroState _) x‖^2 else 0 := by
  intro m prep core e s msg out data all
  let φ := runLayered prep (zeroState (nativeSourceWidth n k+tape))
  let χ := Steane.onRegister core (runLayered first.circ (loadX first.inW (padEnc msg) φ))
  have hPrep : runLayered (Steane.embedCircuit data (Steane.embedCircuit core prep)) (zeroState (m+out.length)) =
      withPacket (Steane.onRegister core φ) (fun _ : Fin out.length => false) := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit core prep))
      (zeroState (m+out.length)) = _
    rw [← withPacket_zero m out.length,withPacket_embed,← Steane.onRegister_zero core,Steane.run_onRegister]
  have hFirst : runLayered (Steane.embedCircuit data (s.nativeResponse msg))
      (withPacket (Steane.onRegister core φ) (fun _ : Fin out.length => false)) =
      NativeForgottenReport.freshReport out χ := by
    rw [show data = coreWire m out.length from rfl,withPacket_embed,s.nativeResponse_run,s.responseMatrix_mulVec]
    have hResponse : runLayered s.circ (loadX s.inW (padEnc msg) (Steane.onRegister core φ)) = χ := by
      change runLayered (Steane.embedCircuit core first.circ)
        (loadX (first.inW.map core) (padEnc msg) (Steane.onRegister core φ)) = _
      rw [Steane.onRegister_loadX,Steane.run_onRegister]
    rw [hResponse]
    funext x
    change (if x ∘ packetWire m out.length = (fun _ => false) then χ (x ∘ coreWire m out.length) else 0) =
      (if ∀ j, (x ∘ packetWire m out.length) j = false then χ (x ∘ coreWire m out.length) else 0)
    exact if_congr ⟨fun h => congrFun h,fun h => funext h⟩ rfl rfl
  have hRun : runLayered all (zeroState (m+out.length)) =
      runLayered (NativeForgottenReport.runWithForgottenReport out G) (NativeForgottenReport.freshReport out χ) := by
    have hAppend (U W : Layered (m+out.length)) (ψ : QState (m+out.length)) :
        runLayered (U++W) ψ = runLayered W (runLayered U ψ) := List.foldl_append ..
    unfold all recordFixedReply NativeForgottenReport.runWithForgottenReport
    simp only [hAppend,hPrep]
    change runLayered (Steane.embedCircuit data G) (runLayered (NativeForgottenReport.copyReport out)
      (runLayered (Steane.embedCircuit data (s.nativeResponse msg)) _)) = _
    rw [hFirst]
  rw [nativePlacedSourceBranchValue_eq_body,hRun]
  exact (NativeForgottenReport.runWithForgottenReport_event out G χ (fun x => x answer)).symm

end QSampVerif.HNTest.NativeLabel
