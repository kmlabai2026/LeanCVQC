import Theorems.Lem_QSampVerif_ProtocolPostBellSuffix

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram
open scoped Classical Matrix

/-- The actual later quantum test is the same for any two accepted Bell
prefixes having the same chronological computation labels. The two original
Bell predicates are still evaluated on their own private tag records. -/
theorem ProtocolPostBellComputationSuffixCallbacksWith.effect_eq {S : QFHEScheme} {b : ℕ}
    {V : ClassicalVerifier} {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (callbacks : ProtocolPostBellComputationSuffixCallbacksWith S b V suffix offset family false)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript)
    (P : Prover) (event : Finset Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let raw (tr : Transcript) := tr.map fun row => row.2.take (V.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect
      p.modes (sourceFirstDecoder p.evalCode) tape (raw tr)
    let output (tape : Str) (tr : Transcript) := V.output (V.view x tape tr)
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let after := V.rounds x-start
    left.length = start → right.length = start → leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ _ : NeZero p.side,
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw left) = true ∧
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw right) = true) →
    adaptiveEffect P (next leftTape) (fun tr => acceptedEvent (output leftTape tr) event) start after left =
      adaptiveEffect P (next rightTape) (fun tr => acceptedEvent (output rightTape tr) event) start after right := by
  intro x plans p N sourceBits start raw log output next after hLeft hRight hTape hLog hBell
  obtain ⟨hOut,hNext⟩ := callbacks lam C leftTape rightTape left right hLeft hRight hTape hLog hBell
  apply adaptiveEffect_congr_accepting_suffix
  · intro tail ht ⟨extra,hLen,hEvent⟩
    have hSome : (output leftTape (left++tail++extra)).isSome = true := by
      cases h : output leftTape (left++tail++extra) with
      | none => simp only [h, acceptedEvent, Option.map_none, Option.getD_none, Bool.false_eq_true] at hEvent
      | some _ => rfl
    exact congrArg (List.take (V.msgBound x)) (hNext tail ht ⟨extra,hLen,hSome⟩)
  · intro tail ht
    exact congrArg (fun o => acceptedEvent o event) (hOut tail ht)

end QSampVerif.HNTest.NativeMeasurement
