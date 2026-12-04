import Theorems.Lem_QSampVerif_NativeSourceTapePreparedCut
import Theorems.Lem_QSampVerif_NativeSourceFixedBellRecord

set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- A coherent copy of the original encrypted first reply gives the
same guarded continuation weight as summing its actual raw branches. -/
theorem nativeSourceRecordedFirstResponse_event {m : ℕ} (step : RoundStep m) (msg : Str) (ψ : QState m)
    (G : Layered m) (accept : Qubits m → Bool) :
    let out := step.outW
    let e := NativeForgottenReport.dataWire m out.length
    let C := recordFixedReply step msg ++ Steane.embedCircuit e G
    let φ := runLayered step.circ (loadX step.inW (padEnc msg) ψ)
    (∑ z : Qubits (m+out.length), if accept (z ∘ e) then
      ‖runLayered C (withPacket ψ (fun _ => false)) z‖^2 else 0) =
      ∑ raw : Qubits out.length, ∑ x : Qubits m, if accept x then ‖runLayered G (project out raw φ) x‖^2 else 0 := by
  intro out e C φ
  have hInput : runLayered (Steane.embedCircuit e (step.nativeResponse msg))
      (withPacket (n := m) (packet := out.length) ψ (fun _ => false)) = NativeForgottenReport.freshReport out φ := by
    rw [show e = coreWire m out.length from rfl,withPacket_embed,step.nativeResponse_run,step.responseMatrix_mulVec]
    funext x
    change (if x ∘ packetWire m out.length = (fun _ => false) then φ (x ∘ coreWire m out.length) else 0) =
      (if ∀ j, (x ∘ packetWire m out.length) j = false then φ (x ∘ coreWire m out.length) else 0)
    exact if_congr ⟨fun h => congrFun h,fun h => funext h⟩ rfl rfl
  have hRun : runLayered C (withPacket (n := m) (packet := out.length) ψ (fun _ => false)) =
      runLayered (NativeForgottenReport.runWithForgottenReport out G) (NativeForgottenReport.freshReport out φ) := by
    have hAppend (U V : Layered (m+out.length)) (ξ : QState (m+out.length)) :
        runLayered (U++V) ξ = runLayered V (runLayered U ξ) := List.foldl_append ..
    unfold C recordFixedReply NativeForgottenReport.runWithForgottenReport
    simp only [hAppend]
    change runLayered (Steane.embedCircuit e G) (runLayered (NativeForgottenReport.copyReport out)
      (runLayered (Steane.embedCircuit e (step.nativeResponse msg)) _)) = _
    rw [hInput]
  rw [hRun]
  exact NativeForgottenReport.runWithForgottenReport_event out G φ accept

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
  have hResponse : runLayered s.circ (loadX s.inW (padEnc msg) (Steane.onRegister core φ)) = χ := by
    change runLayered (Steane.embedCircuit core first.circ)
      (loadX (first.inW.map core) (padEnc msg) (Steane.onRegister core φ)) = _
    rw [Steane.onRegister_loadX,Steane.run_onRegister]
  have hRun : runLayered all (zeroState (m+out.length)) =
      runLayered (recordFixedReply s msg ++ Steane.embedCircuit data G)
        (withPacket (Steane.onRegister core φ) (fun _ : Fin out.length => false)) := by
    have hAppend (U W : Layered (m+out.length)) (ψ : QState (m+out.length)) :
        runLayered (U++W) ψ = runLayered W (runLayered U ψ) := List.foldl_append ..
    unfold all
    simp only [hAppend,hPrep]
  rw [nativePlacedSourceBranchValue_eq_body,hRun]
  have hEvent := nativeSourceRecordedFirstResponse_event s msg (Steane.onRegister core φ) G (fun x => x answer)
  dsimp only at hEvent
  rw [hResponse] at hEvent
  exact hEvent.symm

end QSampVerif.HNTest.NativeLabel
