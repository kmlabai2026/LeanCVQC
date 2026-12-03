import Theorems.Lem_QSampVerif_ProtocolTargetLiteralGateState
import Theorems.Lem_QSampVerif_ProtocolTargetActualHadamard

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical BigOperators
attribute [local irreducible] protocolScale

/-- The original H gate advances the literal compiled invariant with
its full incoming weight, including the actual target feedback and
previous interpreter workspace. -/
theorem targetLiteralHadamard_full_mass
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hSend : TargetHadamardSendSpec context bounds hadamard)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (base past : Transcript)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (first offsetBits rounds startOfTarget : ℕ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let ambient := P.n
    let start := startOfTarget+targetReadGateStart lam C i.val
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M ambient gates reports) rfl rounds
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    base.length = clock x → base.length = P.steps.length+startOfTarget → ∀ (hFit : start+1 ≤ rounds),
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ tr, base <+: tr →
        R.stateAt split tracks first (V.msgBound x) tr = some state ∧
        retained (V.view x tape tr) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      (∀ table, live past i.val = some table →
        ∀ r : Fin (targetReadRounds lam C).length, r.val = targetReadGateStart lam C i.val →
          V.next (V.view x tape past) =
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
              (tup [V.view x tape past,table])) →
      ∀ (resource : Fin (compiledTargetWord lam C).length → QState ambient)
        (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) (pads : RegisterKeys v 2),
        let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
        let pair := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
        TargetResourceWithin B.place support →
        (∀ g (x y : Qubits ambient), (∀ w ∈ support g, x w = y w) → resource g x = resource g y) →
        support i = Set.range pair →
        (∀ x, resource i x = encryptedHadamardResource v R.π (pads 0) (pads 1)
          ((ambientPacketBasis pair x).1 0) ((ambientPacketBasis pair x).1 1)) →
        (∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
          B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
          ∀ r : Fin 2, pads r = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth r) →
        ∀ ψ : QState Q.n,
        TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base i.val past ψ →
        (sharedEvalPlacement M P gates reports rounds ⟨start,Nat.lt_of_succ_le hFit⟩).WorkspaceZero M.toTM2ComputableAux ψ →
        bornWeight ψ ≤ ∑ path : Path Q (P.steps.length+start) 1,
          let leaf := adaptivePath Q next (P.steps.length+start) 1 path past ψ
          if TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base (i.val+1) leaf.1 leaf.2
          then bornWeight leaf.2 else 0 := by
  intro x μ v depth gates reports P ambient start Q next live hBase hAbsolute hFit B R state hPerm hRoster hJobs hDepth
    hAt hOffset hBounds hDispatch resource support pads plans pair hWithin hSupport hActive hResource hPad ψ hReady hClean
  obtain ⟨hPrefix,hPast,chart,old,φ,mask,hLive,hPhysical,hCore,hψ⟩ := hReady
  obtain ⟨nextChart,hNext,hKeep,_⟩ := targetHadamardLiveSuccessor i q hGate chart B.place
  let hCount : 2*(3*7^v) ≤ reports := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans (protocolTargetSlots_fit lam C).2
  let hSlots : 2*(3*7^v) ≤ gates := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans (protocolTargetSlots_fit lam C).1
  obtain ⟨ξ,hLoaded,_⟩ := targetHadamardBoundary_step i q hGate chart nextChart B.place hNext hKeep R.π
    (pads 0) (pads 1) old resource support hWithin hSupport φ hPhysical hCount hSlots hActive hResource
  have hBank : bank (V.view x tape past) = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact (hAt past hPrefix).2.2
  have hCmd := targetHadamardHonestBoundary_next hContext hSend V Pprep hCap lam C tape past i q hGate
    B chart old hBank hBounds (hDispatch _ hLive)
  let good := fun tr ψ => TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base (i.val+1) tr ψ
  let E := nativeBellReadEval (pairs := 1) ((targetHadamardLiveAddress i q hGate chart).trans B.place)
  have hGates : E.circ.flatten.length ≤ gates := (packetCliffordEval_sizes (nativeBellReadGateWord 1) (List.finRange 2)
    ((targetHadamardLiveAddress i q hGate chart).trans B.place)).1.le.trans
      (by simpa only [nativeBellReadGateWord_length,Nat.one_mul] using hSlots)
  rw [hψ] at hClean ⊢
  apply targetHadamardAdaptive_full_mass M P gates reports rounds start hFit next past i q hGate chart B.place R.π
    (pads 0) (pads 1) old (targetLogicalStateAt lam C i.val) ξ φ mask hCore good hCount hDecoder hGates
    hLoaded hClean hCmd
  intro raw hDecode tr hForward hLength hRaw outMask hMask
  obtain ⟨label,hLabel⟩ := Option.isSome_iff_exists.mp hDecode
  have hPastAt : past.length = clock x+targetReadGateStart lam C i.val := hPast.trans (congrArg (·+targetReadGateStart lam C i.val) hBase)
  obtain ⟨newChart,hUpdated,hNew⟩ := targetActualHadamard_successor (retained := retained) hContext hSeed hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V Pprep hCap lam C tape past tr i q hGate first offsetBits
    B R state hPerm hRoster hJobs hDepth (fun history h => hAt history (hPrefix.trans h))
    hOffset hBounds hPastAt hForward (hLength.trans (congrArg (·+1) hPastAt))
    chart old pads resource support φ hLive hPhysical hWithin hSupport hActive hResource hPad raw label hLabel (hPastAt ▸ hRaw) hGates
  have hGateClock : targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val+1 := by
    rw [targetReadGateStart_succ lam C i,hGate]
    rfl
  have hNewLength : tr.length = base.length+targetReadGateStart lam C (i.val+1) := by rw [hLength,hPast,hGateClock,Nat.add_assoc]
  exact ⟨hPrefix.trans hForward,hNewLength,newChart,_,_,outMask,hUpdated,hNew,hMask,rfl⟩

end QSampVerif
