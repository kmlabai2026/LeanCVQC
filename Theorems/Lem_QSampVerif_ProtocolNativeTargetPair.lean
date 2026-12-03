import Theorems.Lem_QSampVerif_ProtocolCCZNativePair
import Theorems.Lem_QSampVerif_ProtocolTargetCCZViewRuntime

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram TrapCode TriorthogonalCCZ UnaryTupleArithmetic Distillation RealCompilerLayout

attribute [local irreducible] protocolScale


/-- Locate the original preparation coins using the public verifier
clock and the actual suffix coin budget. -/
theorem protocolNativeTargetOffset_polytime {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : front.IsPPT) (hSpec : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C, f (commonInput lam C) = offset (commonInput lam C) := by
  obtain ⟨coins,hCoins,hc⟩ := protocolPreparationCoinLen_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  refine ⟨fun x => subtract (tup [unary (front.coinLen x),coins x]),
    hSubtract.comp (hFront.2.2.2.1.tup2 hCoins),?_⟩
  intro lam C
  have h := hSpec lam C []
  obtain ⟨_,_,_,_,hoff,_,_,hCoin,_,_⟩ := h
  change subtract (tup [unary (front.coinLen (commonInput lam C)),coins (commonInput lam C)]) = _
  rw [hc]
  change subtract (input (![front.coinLen (commonInput lam C),(protocolPreparationCoinWidths lam C).sum] : Fin 2 → ℕ)) = _
  rw [hs]
  change unary (front.coinLen (commonInput lam C)-(protocolPreparationCoinWidths lam C).sum) = _
  rw [hCoin,Nat.add_sub_cancel]
  exact hoff.symm

/-- The actual polynomial-time verifier and honest prover through the
compiled target word. The native commands and feedback use the same
original preparation roster, Section 10 state, and private tape. -/
theorem protocolNativeTargetPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (front beforeCCZ prior V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str)
      (family : ℕ → TargetCircuit → PublicSource)
      (context seed hadamardStep cczStep : Str → Str) (capacity : Str → ℕ)
      (decode : Str → Str) (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ prior.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧ ProtocolSharedEvalFits V Pprep ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      (∀ n g r (E : EvalCircuit) (hFit : E.N ≤ n),
        decode (NativeProgramEncoding.evalProgram n g r E hFit) = NativeProgramEncoding.rawEvalProgram n g r E hFit) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧
      (∀ lam C, let x := commonInput lam C
        prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
        V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) ∧
      (∀ lam C tape tr, let x := commonInput lam C
        tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
      (∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hadamardStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (accepted = false → V.output view = none) ∧
        ((∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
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
              V.output view = if accepted then targetTerminalOutput answers else none)) ∧
      TargetFrontContextSpec prior.rounds bank context ∧ TargetInitialFromViewSpec context seed ∧
      (∀ lam C tape tr perm roster,
        let x := commonInput lam C
        let view := V.view x tape tr
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        bank view = tup [perm,tup roster] →
        capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n) ∧
      ∃ hadamard ccz terminal bounds : Str → Str,
      (∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
        unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) ∧
      TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal ∧
      (∃ roots offsetOf prepare feedback command send sendContext : Str → Str,
        TargetFrontContextSpec prior.rounds bank sendContext ∧
        (∀ lam C, offsetOf (commonInput lam C) = offset (commonInput lam C)) ∧
        TargetCCZRootFromViewSpec roots ∧ TargetCCZPrepareRequestSpec roots offsetOf prepare ∧
        TargetCCZTranscriptAdvanceSpec split tracks feedback ∧ TargetCCZTranscriptCommandSpec split tracks command ∧
        TargetCCZAdvanceFromViewSpec prepare feedback bounds cczStep ∧ TargetCCZSendFromViewSpec sendContext prepare command bounds send ∧
        ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
          ccz args = send (tup [args,retained view])) ∧
      (∃ hadamardFeedback : Str → Str, TargetHadamardTranscriptAdvanceSpec hadamardFeedback ∧
        ∀ ctx state i live, hadamardStep (tup [tup [tup [ctx,state],unary i],live]) =
          hadamardFeedback (tup [tup [ctx,unary i],live])) ∧
      (∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hadamardStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
          (∀ (i : Fin (targetReadRounds lam C).length), start+i.val = tr.length →
            V.next view = if accepted then (current.map fun s =>
              TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[i] (tup [view,s])).getD [] else [])) ∧
      V.msgBound = prior.msgBound ∧ ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase ∧
      (∀ lam C tape tr,
        let x := commonInput lam C
        (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) ∧
      ProtocolHonestPreparationImplementation S family Pprep physicalBase := by
  obtain ⟨front,beforeCCZ,prior,Pprep,Pbefore,suffix,setup,offset,config,encodeSource,geometry,physicalBase,bank,bounds,
    state,decode,check,family,M,alphabet,hFront,hBeforeCCZ,hPrior,hPrep,hPBefore,hState,hBounds,hBank,hGeo,hBase,
    hFrontSpec,hAuth,hMsg,hCoin,hDecode,hSize,hFirst,hBefore,hAccept,hComplete,hRun,hFits,hContinuations,hPreparationLayout,hImpl⟩ := protocolNativeCCZPair hS b split tracks
  let _ := alphabet
  have hClock (lam : ℕ) (C : TargetCircuit) : prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C := by
    rw [(hSize lam C).1]
    exact (hSize lam C).2.2.1
  have hBoundsAt (lam : ℕ) (C : TargetCircuit) := (hSize lam C).2.2.2.2.2
  obtain ⟨context,hContext,hContextAt⟩ := targetFrontContext_polytime hPrior.2.2.1 hBank
  obtain ⟨roots,hRoots,hRootsAt⟩ := targetCCZRootFromView_polytime
  obtain ⟨offsetOf,hOffset,hOffsetAt⟩ := protocolNativeTargetOffset_polytime hFront hFrontSpec
  obtain ⟨prepare,hPrepare,hPrepareAt⟩ := targetCCZPrepareRequest_polytime hRoots hOffset
  obtain ⟨feedback,hFeedback,hFeedbackAt⟩ := targetCCZTranscriptAdvance_polytime split tracks
  obtain ⟨command,hCommand,hCommandAt⟩ := targetCCZTranscriptCommand_polytime split tracks
  obtain ⟨step,hStep,hStepAt⟩ := targetCCZAdvanceFromView_polytime hPrepare hFeedback hBounds
  obtain ⟨send,hSend,hSendAt⟩ := targetCCZSendFromView_polytime hContext hPrepare hCommand hBounds
  obtain ⟨V,P,readContext,seed,hStepModel,hadamard,ccz,terminal,capacity,hV,hP,hVMsg,hVCoin,hVSize,hCCZAt,hOutputWidth,hReadContext,hSeedAt,hHadamardAt,hTerminalAt,hHStepAt,hPublicCap,hRuntime⟩ :=
    protocolAppendTargetFromRetained Pprep hPrior hPrep M hBounds hBank hState hStep hSend hBoundsAt hClock
  have hFitsV : ProtocolSharedEvalFits V Pprep := by
    unfold ProtocolSharedEvalFits at hFits ⊢
    rw [hVMsg]
    exact hFits
  refine ⟨front,beforeCCZ,prior,V,Pprep,P,suffix,setup,offset,config,encodeSource,geometry,physicalBase,bank,state,family,
    readContext,seed,hStepModel,step,capacity,decode,M,alphabet,hFront,hPrior,hV,hPrep,hP,hVMsg.trans hMsg,hVCoin.trans hCoin,hFitsV,
    hFrontSpec,hAuth,hContinuations,hOutputWidth,hDecode,hComplete,?_,?_,?_,?_,hReadContext,hSeedAt,hPublicCap,?_⟩
  · intro lam C x
    obtain ⟨hRound,hLength,hP⟩ := hVSize lam C
    have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    refine ⟨hPriorRound,?_,hLength,hP⟩
    rw [hRound,hPriorRound,protocolThroughTargetRounds]
    omega
  · intro lam C tape tr x hi
    exact (hRuntime lam C tape tr).1 hi
  · intro lam C tape tr x hi
    have hPriorRound : prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C := (hSize lam C).2.2.1
    have hi' : tr.length < prior.rounds x := by omega
    exact ((hRuntime lam C tape tr).1 hi').trans (hBefore lam C tape tr hi)
  · intro lam C tape tr x view start accepted advance instructions current
    refine ⟨(hRuntime lam C tape tr).2.1,?_⟩
    intro hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).2
  refine ⟨hadamard,ccz,terminal,bounds,hBoundsAt,hHadamardAt,hTerminalAt,?_,hHStepAt,?_,hVMsg,hPreparationLayout,?_,hImpl⟩
  · exact ⟨roots,offsetOf,prepare,feedback,command,send,context,hContextAt,hOffsetAt,hRootsAt,hPrepareAt,
      hFeedbackAt,hCommandAt,hStepAt,hSendAt,hCCZAt⟩
  · intro lam C tape tr x view start accepted advance instructions current hFit
    exact ((hRuntime lam C tape tr).2.2 hFit).1
  intro lam C tape tr x hOutput
  cases hPrior : prior.output (prior.view x tape (tr.take (prior.rounds x))) with
  | some s => rfl
  | none =>
    have hReject := (hRuntime lam C tape tr).2.1 (by
      change (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = false
      rw [hPrior]
      rfl)
    change V.output (V.view x tape tr) = none at hReject
    rw [hReject] at hOutput
    cases hOutput

end QSampVerif.HNTest.NativeMeasurement
