import Theorems.Lem_QSampVerif_ProtocolTargetHonestActor

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout NativeFixedTranscript

/-- The original target runtime rejects a missing bounded live table
before trying to decode any terminal reply. -/
def ProtocolTargetRejectsAbsent (V prior : ClassicalVerifier)
    (context retained seed hStep cStep : Str → Str) (capacity : Str → ℕ) : Prop :=
  ∀ lam C tape (tr : Transcript),
    let x := commonInput lam C
    let view := V.view x tape tr
    let n := targetCompletedLogicalGates lam C (tr.length-prior.rounds x)
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions := targetLiveCompiledInstructions lam C n (tup [context view,retained view])
    (∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
    targetLiteralLive context retained seed hStep cStep V lam C tape tr n = none → V.output view = none

/-- The physical target commands, strict feedback, output and capacity
belong to the same actual verifier and the same initial typed bank. -/
def ProtocolNativeLiteralTargetRuntime (V prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset bank retained context seed : Str → Str) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) : Prop :=
  ∃ (roots prepare feedback bounds hStep cStep hFeedback command send sendContext hadamard ccz terminal : Str → Str)
    (capacity : Str → ℕ),
    TargetHadamardTranscriptAdvanceSpec hFeedback ∧
    (∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live])) ∧
    TargetCCZRootFromViewSpec roots ∧ TargetCCZPrepareRequestSpec roots offset prepare ∧
    TargetCCZTranscriptAdvanceSpec split tracks feedback ∧ TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep ∧
    TargetCCZTranscriptCommandSpec split tracks command ∧ TargetFrontContextSpec prior.rounds bank sendContext ∧
    TargetCCZSendFromViewSpec sendContext prepare command bounds send ∧
    (∀ (view table : Str) (i : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz i stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz i stage) (tup [view,table]),retained view])) ∧
    TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal ∧
    (∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) ∧
    (∀ lam C tape (tr : Transcript) perm roster,
      let view := V.view (commonInput lam C) tape tr
      let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
      bank view = tup [perm,tup roster] →
      capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n) ∧
    ProtocolTargetActualCallbacks V prior Pprep context bank retained seed hStep cStep hadamard ccz terminal capacity ∧
    ProtocolTargetRejectsAbsent V prior context retained seed hStep cStep capacity

end QSampVerif.HNTest.NativeMeasurement
