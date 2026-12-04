import Theorems.Lem_QSampVerif_NativeSourceTapePathSum
import Theorems.Lem_QSampVerif_NativeSourceTapeVote
import Theorems.Lem_QSampVerif_NativeTapeProgramTargets

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- An original fixed nonchallenged response becomes a recorded source
stage with its exact raw branch and no additional postselection. -/
noncomputable def nativeSourceReplyStage {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) : NativeSourceRecordedStage n tape where
  Report := Qubits s.outW.length
  finiteReport := inferInstance
  circuit := nativeSourceFixedReply s message dst
  guard := fun _ => true
  next a raw := Steane.replaceBits dst a raw
  state _ raw ψ := response (some s) message ψ raw

theorem nativeSourceReplyStage_replays {n tape : ℕ} (s : RoundStep n) (message : Str)
    (dst : Fin s.outW.length ↪ Fin tape) (a : Qubits tape) (hBlank : ∀ j, a (dst j) = false)
    (rest : List (NativeSourceRecordedStage n tape))
    (hNext : ∀ raw, NativeSourceRecordedStage.Replays rest (Steane.replaceBits dst a raw)) :
    NativeSourceRecordedStage.Replays (nativeSourceReplyStage s message dst :: rest) a := by
  refine ⟨fun ψ => ?_,hNext⟩
  exact nativeSourceFixedReply_run s message dst a hBlank ψ

private noncomputable def sourceProgramWork {tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (a : Qubits tape) : Qubits (Padded.width M.toTM2ComputableAux cap t) :=
  if h : ∀ j, a (L.work j) = false then (programCircuit_basis M cap t L w a h hTime hCap).choose else fun _ => false

/-- A bounded private formatter updates the exact workspace basis of
the actual tape while preserving the arbitrary prover ket. This stage
has one branch because its input is a protected raw record. -/
noncomputable def nativeSourceProgramStage {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    NativeSourceRecordedStage n tape where
  Report := Unit
  finiteReport := inferInstance
  circuit := Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)
  guard := fun _ => true
  next a _ := Steane.replaceBits L.work a (sourceProgramWork M L w hTime hCap a)
  state _ _ ψ := ψ

theorem nativeSourceProgramStage_replays {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (a : Qubits tape) (hBlank : ∀ j, a (L.work j) = false) (rest : List (NativeSourceRecordedStage n tape)) :
    let s : NativeSourceRecordedStage n tape := nativeSourceProgramStage M L w hTime hCap
    NativeSourceRecordedStage.Replays rest (s.next a ()) →
      NativeSourceRecordedStage.Replays (s::rest) a := by
  intro s hNext
  refine ⟨fun ψ => ?_,fun raw => ?_⟩
  · let b := Steane.replaceBits L.work a (sourceProgramWork M L w hTime hCap a)
    change markedHistoryFiber (fun _ => true) true
      (runLayered (Steane.embedCircuit (packetWire n tape) (programCircuit M cap t L w)) (withPacket ψ a)) =
      ∑ _ : Unit, withPacket ψ b
    simp only [Fintype.sum_unique]
    apply withPacket_compute _ a b
    simpa only [b,sourceProgramWork,dif_pos hBlank] using
      (programCircuit_basis M cap t L w a hBlank hTime hCap).choose_spec.1
  · change Unit at raw
    cases raw
    exact hNext

/-- Read the original formatter's output ports directly on the
chronological tape. The original raw response and earlier guards are
among the untouched cells outside its allocated workspace. -/
theorem nativeSourceProgramStage_record {n tape width cap t size : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (a : Qubits tape) (hBlank : ∀ j, a (L.work j) = false) (hFit : size ≤ cap)
    (record : Qubits size) (hOutput : f (instantiate (a ∘ L.source) w) = List.ofFn record) :
    let s : NativeSourceRecordedStage n tape := nativeSourceProgramStage M L w hTime hCap
    let b := s.next a ()
    b ∘ markedProgramRecordPorts M L hFit = record ∧
      ∀ j, j ∉ Set.range L.work → b j = a j := by
  intro s b
  constructor
  · funext i
    let payload := Padded.outputWire M.toTM2ComputableAux cap t (payloadWire cap (Fin.castLE hFit i))
    let z := sourceProgramWork M L w hTime hCap a
    have hCompiled :
        z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f (instantiate (a ∘ L.source) w)) := by
      simpa only [z,sourceProgramWork,dif_pos hBlank] using
        (programCircuit_basis M cap t L w a hBlank hTime hCap).choose_spec.2
    change Steane.replaceBits L.work a z (L.work payload) = record i
    rw [Steane.replaceBits_inside]
    have hValue := congrFun hCompiled (payloadWire cap (Fin.castLE hFit i))
    change z payload = _ at hValue
    have hIndex : (Fin.castLE hFit i).val < (List.ofFn record).length := by
      simpa only [List.length_ofFn,Fin.val_castLE] using i.isLt
    rw [hValue,paddedBank_payload,hOutput,List.getD_eq_getElem _ _ hIndex,List.getElem_ofFn]
    rfl
  · intro j hj
    exact Steane.replaceBits_outside _ _ _ _ hj

end QSampVerif.HNTest.NativeLabel
