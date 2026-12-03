import Theorems.Lem_QSampVerif_ProtocolTargetPairedCallbacks
import Theorems.Lem_QSampVerif_ProtocolTargetPairedPrior

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The original target's accepted-output and active command callbacks
depend on the typed CCZ state and its actual clipped target suffix. -/
def ProtocolTargetSuffixQuotient (beforeCCZ prior V : ClassicalVerifier) (offset bank retained : Str → Str) : Prop :=
  ∀ lam C leftTape rightTape (left right : List (Str × Str)),
    let x := commonInput lam C
    let start := prior.rounds x
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    let acceptedL := (prior.output (prior.view x leftTape (left.take start))).isSome
    let acceptedR := (prior.output (prior.view x rightTape (right.take start))).isSome
    start ≤ left.length → left.length = right.length → acceptedL = acceptedR →
    leftTape.drop (offset x).length = rightTape.drop (offset x).length →
    (acceptedL = true → bank viewL = bank viewR ∧ retained viewL = retained viewR) →
    (∀ j, beforeCCZ.rounds x ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x)) →
    (V.rounds x ≤ left.length → V.output viewL = V.output viewR) ∧
    (acceptedL = true → left.length < V.rounds x → V.next viewL = V.next viewR)

/-- Build the target suffix quotient from the original interpreter and
its physical command and strict decoder specifications. -/
theorem protocolTargetSuffixQuotient_of_replay
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {context seed roots offsetOf prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal command send sendContext : Str → Str} {capacity : Str → ℕ}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = prior.rounds x+(targetReadRounds lam C).length)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offsetOf prepare)
    (hOff : ∀ lam C, offsetOf (commonInput lam C) = offset (commonInput lam C))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hHadamardSend : TargetHadamardSendSpec context bounds hadamard) (hTerminal : TargetTerminalSendSpec context bounds terminal)
    (hSendContext : TargetFrontContextSpec prior.rounds bank sendContext) (hCmd : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
      ccz args = send (tup [args,retained view]))
    (hBounds : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hCapacity : ∀ lam C tape tr perm roster,
        let x := commonInput lam C
        let view := V.view x tape tr
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        bank view = tup [perm,tup roster] →
        capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n)
    (hRuntime : ∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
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
              V.output view = if accepted then targetTerminalOutput answers else none)) :
    ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained := by
  intro lam C leftTape rightTape left right x start viewL viewR acceptedL acceptedR
    hClock hLen hAccepted hTape hSaved hRaw
  by_cases hPass : acceptedL = true
  · have hPassR : acceptedR = true := hAccepted.symm.trans hPass
    have hStart : start = front.rounds x+1+protocolThroughCCZRounds lam C := (hClocks lam C).1
    have hEnd : V.rounds x = start+(targetReadRounds lam C).length := (hClocks lam C).2
    obtain ⟨hBank,hRetained⟩ := hSaved hPass
    obtain ⟨B,R,s,hPerm,hRoster,hJobs,hDepth,hStateL,hStateR,hRetainedL,hRetainedR,hBankL,hBankR,hActualOffset⟩ :=
      targetPairedAcceptedLayout hFront hAuth hLayout hRun hMsg hFrontMsg lam C leftTape rightTape left right
        hStart hClock hLen hPass hBank hRetained hRaw
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let ambient := (Pprep lam C).n
    let slots := protocolTargetSlots_fit lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let parts := wireList (List.ofFn (flatTrapPermutation R.π))
    let replay (tape : Str) (tr : List (Str × Str)) :=
      let view := V.view x tape tr
      let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
        (tup [context view,retained view])
      let advance (tag : Bool) (payload table : Str) :=
        targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
      instructions.foldl (targetLiveAdvance advance) (some (seed view))
    let fit (tape : Str) (tr : List (Str × Str)) :=
      let view := V.view x tape tr
      let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
        (tup [context view,retained view])
      let advance (tag : Bool) (payload table : Str) :=
        targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
      ∀ pre : List (Bool × Str), pre <+: instructions →
        (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤
          targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) ambient
    have hModel (tape : Str) (tr : List (Str × Str))
        (hAccepted : (prior.output (prior.view x tape (tr.take start))).isSome = true)
        (hBankAt : bank (V.view x tape tr) = tup [parts,tup R.roster]) (hFit : fit tape tr) :
        (protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length →
          TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (replay tape tr)) ∧
        ∀ r : Fin (targetReadRounds lam C).length, start+r.val = tr.length →
          V.next (V.view x tape tr) = ((replay tape tr).map fun live =>
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape tr,live])).getD [] := by
      have hCap := hCapacity lam C tape tr _ _ hBankAt
      unfold fit at hFit
      rw [← hCap] at hFit
      obtain ⟨hNext,hReject,hOutput⟩ := (hRuntime lam C tape tr).2.2 hFit
      refine ⟨?_,?_⟩
      · intro hTerminalLength
        refine ⟨hReject,?_⟩
        intro live place keys hLive hCurrent hRows
        have hModelOut := hOutput R.roster R.π live place keys hLive hTerminalLength hCurrent hBankAt hRows
        change V.output (V.view x tape tr) = _ at hModelOut
        rw [hAccepted,if_pos rfl] at hModelOut
        rw [hModelOut]
        unfold targetTerminalDecodeFromTranscript
        congr 1
        apply congrArg List.ofFn
        funext i
        rw [List.getD_eq_getElem _ _ (by have := i.isLt; omega)]
      · intro r hr
        have h := hNext r hr
        rw [hAccepted,if_pos rfl] at h
        exact h
    have hRaw' (j : ℕ) (hj : start ≤ j) :
        (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x) := by
      have hBefore : beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
      have hBound : beforeCCZ.rounds x ≤ start := by rw [hBefore,hStart,protocolThroughCCZRounds]; omega
      exact hRaw j (hBound.trans hj)
    obtain ⟨_,_,_,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C (offset x).length (offset x).length
      leftTape rightTape le_rfl hTape
    obtain ⟨hOut,hNext⟩ := targetCallbacks_eq_of_pairedReplay hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep
      hHadamardSend hTerminal hSendContext hCmd hSend hWrap V lam C leftTape rightTape left right ambient (beforeCCZ.rounds x)
      (offset x).length gates reports B R s hPerm hRoster hJobs hDepth hStateL hStateR hRetainedL hRetainedR hBankL hBankR
      ((hOff lam C).trans hActualOffset) (hBounds lam C) hClock hLen slots.1 slots.2 hOrder hRaw'
      (fun hf => (hModel leftTape left hPass hBankL hf).1) (fun hf => (hModel rightTape right hPassR hBankR hf).1)
      (fun hf => (hModel leftTape left hPass hBankL hf).2) (fun hf => (hModel rightTape right hPassR hBankR hf).2)
    constructor
    · intro hFull
      apply hOut
      rw [hEnd,targetReadRounds_length_eq] at hFull
      change start+targetReadGateStart lam C (compiledTargetWord lam C).length+(targetTerminalWires lam C).length ≤ left.length
      exact (Nat.add_assoc ..).trans_le hFull
    · intro _ hMore
      rw [hEnd] at hMore
      let r : Fin (targetReadRounds lam C).length := ⟨left.length-start,by omega⟩
      exact hNext r (by change start+(left.length-start) = left.length; omega)
  · have hNoL : acceptedL = false := Bool.eq_false_of_not_eq_true hPass
    have hNoR : acceptedR = false := hAccepted.symm.trans hNoL
    constructor
    · intro _
      exact (((hRuntime lam C leftTape left).2.1 hNoL).trans (((hRuntime lam C rightTape right).2.1 hNoR).symm))
    · intro hLive
      exact False.elim (hPass hLive)

end QSampVerif.HNTest.NativeMeasurement
