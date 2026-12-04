import Theorems.Lem_QSampVerif_RSPNativeMarkedPriorHistory
import Theorems.Lem_QSampVerif_NativeMarkedCounterRates

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMarkedKeepLayout MarkedRuntimeAttempt
open NativeTapeTemplate Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- In an original scheduled attempt, the keep and test marginals can
be evaluated on the preceding state, before the current prover reply
or private G/B measurement has taken place. -/
theorem scheduledMarked_branchMass {S : QFHEScheme} {rounds cap time privateWidth tapeWidth original : ℕ}
    {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (i : Fin rounds) (work : Fin rounds → Fin privateWidth ↪ Fin base)
    (tapeInBase : Fin tapeWidth ↪ Fin base) (hOff : ∀ j, tapeInBase j ∉ Set.range (work i))
    (seedInTape : Fin original ↪ Fin tapeWidth) (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits tapeWidth → RSPMarkedTape modes.length)
    (c : SourceCounters i.val modes.length d) (b : Bool) :
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire))
      (anchors : Fin rounds → Fin 9) (prepass : Layered area),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchors j)
    let seed := (seedInTape.trans tapeInBase).trans (coreWire base reserved)
    let readTape (x : Qubits area) := x ∘ baseWire ∘ tapeInBase
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed (tape ∘ readTape)
    let branch (x : Qubits area) := rspIndexedChoice C₀ modes.length d
      (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (readTape x ∘ seedInTape))) i.val
    (if b then X.tagMass i.val c .keep + X.tagMass i.val c .keepFailure else
      X.tagMass i.val c .testLoss + X.tagMass i.val c .testWin) =
      ∑ x : Qubits area, if X.counts i.val x = c ∧ branch x = b then ‖X.state i.val x‖^2 else 0 := by
  intro W reserved extra area baseWire formats anchors prepass A seed readTape X branch
  let choose (raw : Qubits tapeWidth) := rspIndexedChoice C₀ modes.length d
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (raw ∘ seedInTape))) i.val
  have hState : X.state (i.val+1) = runLayered ((A i).circuit i) (X.state i.val) :=
    prefixState_succ A prepass i.val i.isLt
  have hRead (x : Qubits area) (_hx : X.state (i.val+1) x ≠ 0) :
      NativeMarkedCounterTrajectory.isKeep (X.attempt i.val x) = branch x :=
    nativeMarkedRunAttempt_isKeep (S := S) A decode C₀ d κ L bits clip modes seed (tape ∘ readTape) i.val x
  have hComm := scheduled_priorCounterFiber (S := S) (time := time) P base M hWidth i (le_refl i.val) work tapeInBase
    hOff seedInTape decode C₀ d κ L bits clip modes tape (fun counter raw => (counter,choose raw)) (c,b)
    formats anchors (X.state i.val)
  exact X.tagMass_branch_of_commutes i.val c branch ((A i).circuit i) hState (fun _ => rfl) hRead b hComm

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
