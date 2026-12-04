import Theorems.Lem_QSampVerif_NativeSourceTerminalReadout
import Theorems.Lem_QSampVerif_ProtocolNativeProtectedPostBell
import Theorems.Lem_QSampVerif_RSPCompiledBellController

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- A protected tape produced by the original local circuits realizes
an original verifier log. The test rows are decoded from their own raw
records, and the later verifier uses the same retained labels. -/
theorem nativeSourceTerminalProtectedLog_realized
    {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap)
    (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (later : Str)
    {tape : ℕ} (record : Qubits tape) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    ∀ (live : ℕ → ℕ) (width : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
      (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape),
      let read (j : ℕ) : Qubits 9 :=
        if h : j < N then (T ⟨j,h⟩).label (record ∘ slot ⟨j,h⟩) else fun _ => false
      let log := nativeSourceProtectedLog p.modes.length N request read
      (∀ i, ∃ row : (T i).call.Report, record ∘ slot i = (T i).call.record row) →
      (∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ u v, (T i).label ((T i).call.record (e (u,v))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn u)) (List.ofFn v)) →
      ∃ w, ProtocolSourceLogRealized S p cap later log w := by
  intro N request live width T slot read log hSupport hTests
  have hRows (i : Fin N) : ∃ pair : Str × Str,
    ∀ trial, request i.val = .test trial →
      read i.val 0 = trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code)
        (.test trial) (coins i.val) pair.1) pair.2 := by
    cases hReq : request i.val with
    | prepare axes =>
      exact ⟨([],[]),fun _ h => nomatch h⟩
    | test trial =>
      obtain ⟨r,s,e,hBorn⟩ := hTests i trial hReq
      obtain ⟨row,hRow⟩ := hSupport i
      let out := e.symm row
      refine ⟨(List.ofFn out.1,List.ofFn out.2),?_⟩
      intro trial' hEq
      have hTrial : trial = trial' := RSPAttemptRequest.test.inj hEq
      subst trial'
      have hRead : read i.val 0 = (T i).label ((T i).call.record row) 0 := by
        unfold read
        rw [dif_pos i.isLt,hRow]
      exact hRead.trans (by simpa only [out,Prod.mk.eta,Equiv.apply_symm_apply] using hBorn out.1 out.2)
  choose output hOutput using hRows
  let raw (j : ℕ) := if h : j < N then output ⟨j,h⟩ else ([],[])
  apply protocolNativeProtectedSourceLog_realized p cap A hCode coins raw read later
  intro j hj hTest
  let i : Fin N := ⟨j,hj⟩
  cases hReq : request j with
  | prepare axes =>
    change sourceRequestPrepares request j = false at hTest
    simp only [sourceRequestPrepares,hReq,Bool.true_eq_false] at hTest
  | test trial =>
    have hVal := hOutput i trial hReq
    change read j 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins
      (fun k => ((raw k).1.take cap,(raw k).2.take cap)) j
    rw [hCode,nativeSourceIndexedWin_clip hPackets hCap hNine]
    rw [rspIndexedWin,show rspIndexedRequest p.calibration p.defect p.modes coins j = .test trial from hReq]
    have hRow : raw j = output i := dif_pos hj
    rw [hRow]
    exact hVal

/-- The physical terminal can read the fixed protected addresses
directly on any supported source record. -/
theorem nativeSourceTerminalPlacedLog_realized
    {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap)
    (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (later : Str)
    {tape : ℕ} (record : Qubits tape) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    ∀ (live : ℕ → ℕ) (width : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
      (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (label : ℕ → Fin 9 → Fin tape),
      (∀ i : Fin N, ∀ j, label i.val j = slot i ((T i).ports j)) →
      (∀ i, ∃ row : (T i).call.Report, record ∘ slot i = (T i).call.record row) →
      (∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ u v, (T i).label ((T i).call.record (e (u,v))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn u)) (List.ofFn v)) →
      ∃ w, ProtocolSourceLogRealized S p cap later
        (nativeSourceProtectedLog p.modes.length N request (fun i j => record (label i j))) w := by
  intro N request live width T slot label hLabel hSupport hTests
  obtain ⟨w,hReal⟩ := nativeSourceTerminalProtectedLog_realized p cap A hCode hPackets hCap hNine
    coins later record live width T slot hSupport hTests
  refine ⟨w,?_⟩
  let read (j : ℕ) : Qubits 9 :=
    if h : j < N then (T ⟨j,h⟩).label (record ∘ slot ⟨j,h⟩) else fun _ => false
  have hLog : nativeSourceProtectedLog p.modes.length N request read =
      nativeSourceProtectedLog p.modes.length N request (fun i j => record (label i j)) := by
    apply nativeSourceProtectedLog_congr
    intro i hi
    simp only [read,dif_pos hi]
    funext j
    exact congrArg record (hLabel ⟨i,hi⟩ j).symm
  exact hLog ▸ hReal

end QSampVerif.HNTest.NativeLabel

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

/-- Every realized source record gives the same literal Bell
question as its protected verifier log. -/
theorem ProtocolSourceLogRealized.fixedBellMessage {S : QFHEScheme} {p : RSPPublicSetup} {cap : ℕ}
    {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) :
    rspVerifierTagMessage p.side log = rspFixedBellRequest p.calibration p.modes.length p.defect p.side
      (rspAttemptCount p.calibration p.modes.length p.defect)
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape) := by
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let raw := history.map (fun row => row.2.take cap)
  have hLen : raw.length = 2*N := by
    unfold raw
    rw [List.length_map]
    exact h.1
  have hLog := h.2.2
  change rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape raw = log at hLog
  rw [← hLog,rspVerifierPrefixLog_eq_indexed,show raw.length/2 = N by omega]
  exact rspIndexedLog_tagMessage_eq_fixed ..

/-- Appending the literal Bell report preserves the completed source
log used by the original post-Bell program. -/
theorem ProtocolSourceLogRealized.appendBell_log {S : QFHEScheme} {p : RSPPublicSetup} [NeZero p.side]
    {cap : ℕ} {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) (message report : Str) :
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode)
      tape ((history++[(message,report)]).map (fun row => row.2.take cap)) = log := by
  let raw := history.map (fun row => row.2.take cap)
  have hLen : raw.length = 2*rspAttemptCount p.calibration p.modes.length p.defect := by
    unfold raw
    rw [List.length_map]
    exact h.1
  have hAppend := (RSPMBQCSharedReplay.frontLog_appendBell S p tape raw (report.take cap) hLen).1
  simpa only [List.map_append,List.map_singleton,raw] using hAppend.trans h.2.2

end QSampVerif.HNTest.NativeMeasurement
