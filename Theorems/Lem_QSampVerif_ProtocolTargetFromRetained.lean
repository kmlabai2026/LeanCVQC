import Theorems.Lem_QSampVerif_ProtocolTargetFrontReplay
import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryCertification
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedKeys
import Theorems.Lem_QSampVerif_ProtocolTargetOutputWidth

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open NativeEvalProgram TrapCode Distillation TriorthogonalCCZ

/-- Extend the actual Section 10 state with the original target word.
The two CCZ callbacks receive the final Section 10 state on the same
literal view and can load its retained masks using the selected roots.
H feedback, bounded replay, and terminal logical readout are fixed here. -/
theorem protocolAppendTargetFromRetained {prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hPrefix : prior.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds bank retained cczStep cczSend : Str → Str}
    (hBounds : PolyTimeComputable bounds) (hBank : PolyTimeComputable bank) (hRetained : PolyTimeComputable retained)
    (hCCZStep : PolyTimeComputable cczStep) (hCCZSend : PolyTimeComputable cczSend)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hPrefixRounds : ∀ lam C, prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover)
      (context seed hStep hadamard ccz terminal : Str → Str) (capacity : Str → ℕ),
      V.IsPPT ∧ IsQPTProver P ∧ V.msgBound = prior.msgBound ∧ V.coinLen = prior.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = prior.rounds x+(targetReadRounds lam C).length ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      (∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
        ccz args = cczSend (tup [args,retained view])) ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      TargetFrontContextSpec prior.rounds bank context ∧ TargetInitialFromViewSpec context seed ∧
      TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal ∧
      (∃ hadamardFeedback : Str → Str, TargetHadamardTranscriptAdvanceSpec hadamardFeedback ∧
        ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) =
          hadamardFeedback (tup [tup [ctx,unary i],live])) ∧
      (∀ lam C tape tr perm roster,
        let x := commonInput lam C
        let view := V.view x tape tr
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        bank view = tup [perm,tup roster] →
        capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n) ∧
      ∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (tr.length < start → V.next view = prior.next (prior.view x tape tr)) ∧
        (accepted = false → V.output view = none) ∧
        ((∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
          (∀ (i : Fin (targetReadRounds lam C).length), start+i.val = tr.length →
            V.next view = if accepted then (current.map fun s =>
              TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[i] (tup [view,s])).getD [] else []) ∧
          (current = none → V.output view = none) ∧
          ∀ (roster : List Str),
            let μ := protocolScale lam C.encode.length
            let v := Nat.clog 3 (μ^3)
            ∀ (π : Equiv.Perm (Positions v))
              (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin (Pprep lam C).n)
              (key : Fin (targetTerminalWires lam C).length → Pad (Positions v))
              (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
              (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
              current = some (tup live) →
              bank view = tup [wireList (List.ofFn (flatTrapPermutation π)),tup roster] →
              (∀ i : Fin (targetTerminalWires lam C).length,
                live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
              let raw (i : Fin (targetTerminalWires lam C).length) :=
                (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
              let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
                MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
              else none
              V.output view = if accepted then targetTerminalOutput answers else none) := by
  obtain ⟨context,hContext,hCtx⟩ := targetFrontContext_polytime hPrefix.2.2.1 hBank
  obtain ⟨seed,hSeed,hSeedAt⟩ := targetInitialFromView_polytime hContext
  obtain ⟨cap,hCap,hCapAt⟩ := targetReplayCapacityFromView_polytime hContext hBounds
  obtain ⟨hFeedback,hHFeedback,hHFeedbackAt⟩ := targetHadamardTranscriptAdvance_polytime
  obtain ⟨hStep,hHStep,hHStepAt⟩ := targetHadamardReplayWithRetained_polytime hHFeedback
  obtain ⟨hadamard,terminal,hH,hZ,hHadamardAt,hTerminalAt⟩ := targetBoundaryPrograms_polytime hContext hBounds
  obtain ⟨ccz,hC,hCAt⟩ := targetCCZCommandWithRetained_polytime hRetained hCCZSend
  obtain ⟨rawOutput,hRawOutput,hOut⟩ := targetTerminalFromView_polytime hContext
  obtain ⟨output,hOutput,hSized⟩ := targetSizedOutputFromView_polytime hRawOutput
  let capacity (w : Str) := (cap w).length
  have hCapacity : PolyTimeComputable (fun w => unary (capacity w)) := unaryLength_polytime.comp hCap
  let advance (tag : Bool) (payload table : Str) :=
    targetVerifierOption ((if tag then cczStep else hStep) (tup [payload,table]))
  have hSteps (tag : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state) := by
    cases tag
    · exact ⟨_,targetVerifierOption_polytime.comp hHStep,fun _ _ => rfl⟩
    · exact ⟨_,targetVerifierOption_polytime.comp hCCZStep,fun _ _ => rfl⟩
  obtain ⟨read,hRead,hr⟩ := targetLiveReplayFromView_polytime hPrefix.2.2.1 hCapacity hSeed
    (hContext.tup2 hRetained) hSteps
  obtain ⟨viewOf,hViewOf,hv⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨V,P,hV,hP,hMsg,hCoin,hSize,hAt⟩ := protocolAppendTargetViewRuntime Pprep hPrefix hPrep
    M hBounds hRetained (hRead.comp hViewOf) hH hC hZ hOutput hBoundsAt hPrefixRounds
  refine ⟨V,P,context,seed,hStep,hadamard,ccz,terminal,capacity,hV,hP,hMsg,hCoin,hSize,hCAt,?_,hCtx,hSeedAt,hHadamardAt,hTerminalAt,⟨hFeedback,hHFeedbackAt,hHStepAt⟩,?_,?_⟩
  · intro lam C tape tr sample hSample
    rw [(hAt lam C tape tr).1] at hSample
    split at hSample
    · let v := V.view (commonInput lam C) tape tr
      change ((targetVerifierOption ((read ∘ viewOf) (tup [v,retained v]))).bind fun s =>
        targetVerifierOption (output (tup [v,s]))) = some sample at hSample
      cases hLive : targetVerifierOption ((read ∘ viewOf) (tup [v,retained v])) with
      | none => rw [hLive] at hSample; contradiction
      | some s =>
        rw [hLive,Option.bind_some,hSized V lam C tape tr s,targetVerifierOption_encOpt] at hSample
        exact targetSizedOutput_length hSample
    · contradiction
  · intro lam C tape tr perm roster x view v hb
    let depth := Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
    have hctx := hCtx V lam C tape tr perm roster hb
    have hAt := hCapAt V lam C tape tr perm roster (7^v) (3*7^v) (4^depth) (prior.rounds x)
      (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hctx (hBoundsAt lam C)
    change (cap view).length = _
    rw [hAt]
    exact List.length_replicate
  intro lam C tape tr x view start accepted advance' instructions current
  obtain ⟨hFinish,hBefore,hNext⟩ := hAt lam C tape tr
  refine ⟨hBefore,?_,?_⟩
  · intro hReject
    rw [hFinish,show (prior.output (prior.view x tape (tr.take start))).isSome = false from hReject]
    rfl
  intro hFit
  have hCurrent : targetVerifierOption ((read ∘ viewOf) (tup [view,retained view])) = current := by
    change targetVerifierOption (read (viewOf (tup [view,retained view]))) = _
    rw [show viewOf (tup [view,retained view]) = view from hv ![view,retained view],hr V lam C tape tr hFit]
    exact targetVerifierOption_encOpt current
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [hNext i hi,hCurrent]
  · intro hRejected
    rw [hFinish,hCurrent,hRejected]
    simp
  intro roster μ v π live place key hLive hRounds hlive hBankAt hPacket raw answers
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  have hc := hCtx V lam C tape tr (wireList (List.ofFn (flatTrapPermutation π))) roster hBankAt
  have hOutAt := hOut V lam C tape tr start π live place key (4^depth) roster hLive hRounds hPacket hc
  rw [hFinish,hCurrent,hlive]
  change (if accepted then targetVerifierOption (output (tup [view,tup live])) else none) = _
  have hDecoded : targetVerifierOption (output (tup [view,tup live])) = targetTerminalOutput answers := by
    rw [hSized V lam C tape tr (tup live),hOutAt,targetVerifierOption_encOpt]
    change targetSizedOutput (targetTerminalWires lam C).length (encOpt (targetTerminalOutput answers)) = _
    have hLength : answers.length = (targetTerminalWires lam C).length := List.length_ofFn
    exact (congrArg (fun n => targetSizedOutput n (encOpt (targetTerminalOutput answers))) hLength.symm).trans
      (targetSizedOutput_terminal answers)
  rw [hDecoded]

end QSampVerif
