import Theorems.Lem_QSampVerif_ProtocolCCZRuntimePair
import Theorems.Lem_QSampVerif_ProtocolCCZRunFromFront
import Theorems.Lem_QSampVerif_ProtocolCCZCompactCommands
import Theorems.Lem_QSampVerif_ProtocolCCZStaticNodeCommands
import Theorems.Lem_QSampVerif_ProtocolOriginalFourSuffix

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram NativeRoundSerializer TrapCode TriorthogonalCCZ

attribute [local irreducible] protocolScale Fintype.equivFin

/-- The actual preparation geometry and original core are shared by all
later native stages, including circuits with no CCZ roots. -/
def ProtocolNativePreparationLayoutSpec (Pprep : ℕ → TargetCircuit → Prover)
    (offset geometry physicalBase : Str → Str) : Prop :=
  ∀ lam C, let x := commonInput lam C
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) ∧
    physicalBase x = unary (physicalBase x).length ∧
    ∀ tape, (physicalBase x).length+
      mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape) ≤ (Pprep lam C).n

/-- A fixed typed CCZ run reads one accepted preparation transcript.
Every continuation has the same chart and chronological private orders. -/
def ProtocolCCZContinuationSpec (front beforeCCZ V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (bank state : Str → Str) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) : Prop :=
  (∀ lam C tape (tr : List (Str × Str)),
    let x := commonInput lam C
    front.output (front.view x tape (tr.take (front.rounds x))) = none → V.output (V.view x tape tr) = none) ∧
  (∀ lam C tape (past : List (Str × Str)),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let core := (Pprep lam C).n
    past.length = front.rounds x → (front.output (front.view x tape past)).isSome = true →
    ∃ R : NativeCCZRun v depth core,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = protocolCCZDistillationRounds lam C ∧
      R.orders = protocolDistillationOrderTable lam C (front.coinLen x-(protocolPreparationCoinWidths lam C).sum) tape ∧
      ∀ tr : List (Str × Str), tr.take (front.rounds x) = past →
        let view := V.view x tape tr
        let start := beforeCCZ.rounds x
        let accepted := (beforeCCZ.output (beforeCCZ.view x tape (tr.take start))).isSome
        let current := R.stateAt split tracks start (V.msgBound x) tr
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        V.output view = (if accepted then current.map (fun _ => []) else none) ∧
        ∀ (_after : start ≤ tr.length) (h : tr.length-start < R.horizon),
          V.next view = if accepted then (current.map (R.command split tracks (tr.length-start)
            (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] else []) ∧
  ProtocolFourGadgetPathSpec front beforeCCZ Pprep ∧
  (∀ lam C, let x := commonInput lam C
    beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C) ∧
  (∀ x tape (tr : List (Str × Str)), tr.length < beforeCCZ.rounds x →
    V.next (V.view x tape tr) = beforeCCZ.next (beforeCCZ.view x tape tr)) ∧ V.msgBound = beforeCCZ.msgBound

/-- The initial source, pad and mask coins occupy the part of the verifier
tape preceding the original preparation words. -/
theorem ProtocolPreparationFrontSpec.preparationOffset_eq_coinLen_sub {S : QFHEScheme} {b : ℕ}
    {front : ClassicalVerifier} {suffix setup offset config encodeSource : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) :
    let x := commonInput lam C
    front.coinLen x-(protocolPreparationCoinWidths lam C).sum = (offset x).length := by
  intro x
  let plans := protocolRosterPlansFromTape lam C (offset x).length []
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let boundary := rspFrontPreparationOffset S p plans
  let rest := (protocolPreparationCoinWidths lam C).sum
  have hOffset : offset x = unary boundary := (hFront lam C []).2.2.2.2.1
  have hCoins : front.coinLen x = boundary+rest := (hFront lam C []).2.2.2.2.2.2.2.1
  have hLength : (offset x).length = boundary := (congrArg List.length hOffset).trans List.length_replicate
  exact (congrArg (·-rest) hCoins).trans ((Nat.add_sub_cancel boundary rest).trans hLength.symm)

/-- The CCZ replay is determined by the typed preparation bank, the
later private order tape, and the clipped raw reports after its start. -/
def ProtocolCCZSuffixQuotient (front beforeCCZ V : ClassicalVerifier) (offset bank state : Str → Str) : Prop :=
  ∀ lam C leftTape rightTape (left right : List (Str × Str)),
    let x := commonInput lam C
    let cut := front.rounds x
    let start := beforeCCZ.rounds x
    let boundary := (offset x).length
    let acceptL := (front.output (front.view x leftTape (left.take cut))).isSome
    let acceptR := (front.output (front.view x rightTape (right.take cut))).isSome
    start ≤ left.length → left.length = right.length →
    leftTape.drop boundary = rightTape.drop boundary → acceptL = acceptR →
    beforeCCZ.output (beforeCCZ.view x leftTape (left.take start)) =
      beforeCCZ.output (beforeCCZ.view x rightTape (right.take start)) →
    (acceptL = true → bank (V.view x leftTape left) = bank (V.view x rightTape right)) →
    (∀ j, start ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) =
      (right.getD j ([],[])).2.take (V.msgBound x)) →
    (left.length < V.rounds x → V.next (V.view x leftTape left) = V.next (V.view x rightTape right)) ∧
    V.output (V.view x leftTape left) = V.output (V.view x rightTape right) ∧
    (acceptL = true → state (V.view x leftTape left) = state (V.view x rightTape right))

/-- All original Section 10 commands on passing continuations are placed
in the active computation interval of the same preparation tape. -/
def ProtocolCCZActivePathSpec (front beforeCCZ V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset physicalBase : Str → Str) : Prop :=
  ∀ lam C tape (tr : List (Str × Str)) k,
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    front.rounds x+1 ≤ k → beforeCCZ.rounds x ≤ k → k < V.rounds x → k ≤ tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand (Pprep lam C).n gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram (Pprep lam C).n gates reports cmd.circuit cmd.dataFits ∧
      ProtocolPreparationPlaced offset physicalBase lam C tape cmd

/-- The actual native preparation and distillation pair through Section
10, including the state needed by the literal Section 11 target verifier. -/
theorem protocolNativeCCZPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (front beforeCCZ V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (suffix setup offset config encodeSource geometry physicalBase bank bounds state decode check : Str → Str)
      (family : ℕ → TargetCircuit → PublicSource)
      (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ beforeCCZ.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
        PolyTimeComputable state ∧ PolyTimeComputable bounds ∧ PolyTimeComputable bank ∧
        PolyTimeComputable geometry ∧ PolyTimeComputable physicalBase ∧
        ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family ∧
        ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
        V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
        (∀ n g r (E : EvalCircuit) (hFit : E.N ≤ n),
          decode (NativeProgramEncoding.evalProgram n g r E hFit) = NativeProgramEncoding.rawEvalProgram n g r E hFit) ∧
        (∀ lam C, let x := commonInput lam C
          let core := (Pprep lam C).n
          (Pprep lam C).steps.length = front.rounds x ∧
          beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C ∧
          V.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
          (P lam C).steps.length = V.rounds x ∧
          P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
            (sharedEvalBounds M core (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
            (protocolThroughCCZRounds lam C) ∧
          bounds x = tup [unary core,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) ∧
        (∀ lam C tape tr,
          let x := commonInput lam C
          let view := V.view x tape tr
          tr.length < beforeCCZ.rounds x → V.next view = beforeCCZ.next (beforeCCZ.view x tape tr)) ∧
        (∀ lam C tape tr,
          let x := commonInput lam C
          tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
        (∀ lam C tape tr (accept : ℕ → Bool),
          let x := commonInput lam C
          let view := beforeCCZ.view x tape tr
          let localRound := tr.length-(front.rounds x+1)
          let completed := min localRound (protocolFourAndGadgetRounds lam C)
          let accepted := (front.output (front.view x tape (tr.take (front.rounds x)))).isSome
          (∀ i < completed, check (tup [view,unary i]) = [accept i]) →
          beforeCCZ.output view = if accepted && ((List.range completed).map accept).all id then some [] else none) ∧
        (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
          S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
          ProtocolPreparationCompleteBound front Pprep lam C ε) ∧
        (∀ lam C tape (tr : List (Str × Str)),
          let x := commonInput lam C
          let μ := protocolScale lam C.encode.length
          let v := Nat.clog 3 (μ^3)
          let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
          let boundary := (offset x).length
          let core := (Pprep lam C).n
          let view := V.view x tape tr
          let accepted := (beforeCCZ.output (beforeCCZ.view x tape (tr.take (beforeCCZ.rounds x)))).isSome
          front.rounds x ≤ tr.length → (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
          ∃ R : NativeCCZRun v depth core,
            R.jobs = protocolPreparationJobs lam C ∧ R.horizon = protocolCCZDistillationRounds lam C ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            R.orders = protocolDistillationOrderTable lam C boundary tape ∧
            let current := R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr
            state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
            V.output view = (if accepted then current.map (fun _ => []) else none) ∧
            ∀ (_after : beforeCCZ.rounds x ≤ tr.length) (h : tr.length-beforeCCZ.rounds x < R.horizon),
              V.next view = if accepted then (current.map (R.command split tracks (tr.length-beforeCCZ.rounds x)
                (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] else []) ∧
        ProtocolSharedEvalFits V Pprep ∧ ProtocolCCZContinuationSpec front beforeCCZ V Pprep bank state split tracks ∧
        ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase ∧
        ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
        ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank ∧
        ProtocolCCZSuffixQuotient front beforeCCZ V offset bank state ∧
        ProtocolFourGadgetActivePathSpec front beforeCCZ Pprep offset physicalBase ∧
        ProtocolCCZActivePathSpec front beforeCCZ V Pprep offset physicalBase ∧
        ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank := by
  obtain ⟨front,W,Pprep,_,setup,offset,config,source,suffix,geometry,physicalBase,family,
      reveal,bank,context,bounds,fourSend,terminalSend,terminalCommand,send,fourCheck,check,decode,M,alphabet,
      hFront,hW,hPrep,_,hFrontSpec,hBank,hContext,hBounds,hGeo,hBase,hAuth,_,_,
      hMsg,hCoin,hDecode,_,hReveal,hGeometry,hMonitor,hFourDispatch,hContextAt,hTerminalSend,hTerminalCommand,
      hPrepComplete,hFits,hBeforeReject,hFourPath,hImpl,hFourQuotient,hFourTyped⟩ := protocolFourAndGadgetPair hS b
  let _ := alphabet
  have hBoundsAt (lam : ℕ) (C : TargetCircuit) := (hGeometry lam C).2.2.2.1
  have hEarlier (lam : ℕ) (C : TargetCircuit) : W.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolFourAndGadgetRounds lam C := by
    rw [(hGeometry lam C).1,(hGeometry lam C).2.1]
  obtain ⟨V,P,state,hV,hP,hState,hVMsg,hVCoin,hVSize,hVBefore,hVReject,hR⟩ := protocolAppendCCZRuntimePair Pprep hW hPrep M
    hBounds hContext hBoundsAt hEarlier split tracks
  have hFitsV : ProtocolSharedEvalFits V Pprep := by
    unfold ProtocolSharedEvalFits at hFits ⊢
    rw [hVMsg]
    exact hFits
  have hReplayAt (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
      let x := commonInput lam C
      let μ := protocolScale lam C.encode.length
      let v := Nat.clog 3 (μ^3)
      let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
      let boundary := (offset x).length
      let core := (Pprep lam C).n
      let view := V.view x tape tr
      let accepted := (W.output (W.view x tape (tr.take (W.rounds x)))).isSome
      ∀ R : NativeCCZRun v depth core,
        R.jobs = protocolPreparationJobs lam C → R.horizon = protocolCCZDistillationRounds lam C →
        R.orders = protocolDistillationOrderTable lam C boundary tape → offset x = unary boundary →
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
        let current := R.stateAt split tracks (W.rounds x) (V.msgBound x) tr
        state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        V.output view = (if accepted then current.map (fun _ => []) else none) ∧
        ∀ (_after : W.rounds x ≤ tr.length) (h : tr.length-W.rounds x < R.horizon),
          V.next view = if accepted then (current.map (R.command split tracks (tr.length-W.rounds x)
            (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] else [] := by
    intro x μ v depth boundary core view accepted R hJobs hHorizon hOrder hOffset hb
    let perm := wireList (List.ofFn (flatTrapPermutation R.π))
    let orders := tup (R.orders.map fun b => [b])
    have hOldView : W.view x tape tr = view := by
      change W.view x tape tr = V.view x tape tr
      unfold ClassicalVerifier.view
      rw [hVMsg]
    have hbW : bank (W.view x tape tr) = tup [perm,tup R.roster] := by rw [hOldView]; exact hb
    have hctx : context (W.view x tape tr) = tup [preparationJobsCode R.jobs,unary (4^depth),unary (7^v),tup R.roster,perm,orders] := by
      have h := hContextAt lam C tape tr perm R.roster hOffset hbW
      change context (W.view x tape tr) = tup [preparationJobsCode R.jobs,unary (4^depth),unary (7^v),tup R.roster,
        perm,tup (R.orders.map fun b => [b])]
      rw [hJobs,hOrder]
      exact h
    have hModel : R.context = cczClockReplayContext depth v R.jobs R.roster perm orders := rfl
    obtain ⟨hst,hFinish,_,hSend⟩ := hR lam C tape tr R perm orders hJobs hHorizon hModel hctx
    rw [← hVMsg] at hst hFinish hSend
    exact ⟨hst,hFinish,hSend⟩
  refine ⟨front,W,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,bounds,state,decode,check,family,M,alphabet,
    hFront,hW,hV,hPrep,hP,hState,hBounds,hBank,hGeo,hBase,hFrontSpec,hAuth,hVMsg.trans hMsg,hVCoin.trans hCoin,hDecode,
    ?_,?_,?_,?_,hPrepComplete,?_,hFitsV,?_,fun lam C => (hGeometry lam C).2.2.2.2,hImpl,hFourQuotient,?_,hFourPath,?_,?_⟩
  · intro lam C x core
    have hG := hGeometry lam C
    have hSize := hVSize lam C
    refine ⟨hG.2.1,hG.1,?_,hSize.2.1,hSize.2.2,hBoundsAt lam C⟩
    rw [show V.rounds x = W.rounds x+protocolCCZDistillationRounds lam C from hSize.1,
      show W.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C from hG.1,protocolThroughCCZRounds]
    omega
  · intro lam C tape tr x view hBefore
    exact hVBefore x tape tr hBefore
  · intro lam C tape tr x hBefore
    have hWCount : W.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C := (hGeometry lam C).1
    have hCompleted : min (tr.length-(front.rounds x+1)) (protocolFourAndGadgetRounds lam C) = 0 := by
      rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_min]
    have hWNext := (hMonitor lam C tape tr (fun _ => true) (by
      intro i hi
      change i < min (tr.length-(front.rounds x+1)) (protocolFourAndGadgetRounds lam C) at hi
      rw [hCompleted] at hi
      omega)).1
    change W.next (W.view x tape tr) = (if tr.length < front.rounds x then _ else _) at hWNext
    rw [if_pos hBefore] at hWNext
    exact (hVBefore x tape tr (by omega)).trans hWNext
  · intro lam C tape tr accept x view localRound completed accepted hChecks
    exact (hMonitor lam C tape tr accept hChecks).2
  · intro lam C tape tr x μ v depth boundary core view accepted hFull hAccept
    let base := (physicalBase x).length
    have hG := hGeometry lam C
    obtain ⟨R,hJobs,hRoster,hPi,hOrder,hHorizon,hOffset,hBankAt,_⟩ := nativeCCZRun_fromAcceptedFront hFrontSpec hAuth
      (hVMsg.trans hMsg) lam C tape tr base core hG.2.2.2.2.1 hG.2.2.2.2.2.1
      (hG.2.2.2.2.2.2 tape) hFull hAccept
    have hb : bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
      change bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]
      rw [hBankAt,hPi,hRoster]
    have hCore := hReplayAt lam C tape tr R hJobs hHorizon hOrder hOffset hb
    exact ⟨R,hJobs,hHorizon,hb,hOrder,hCore⟩
  · refine ⟨?_,?_,hFourPath.toPath,fun lam C => (hGeometry lam C).1,hVBefore,hVMsg⟩
    · intro lam C tape tr x hReject
      have hRounds : front.rounds x ≤ W.rounds x := by
        rw [show W.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C from (hGeometry lam C).1]
        omega
      have hBefore : W.output (W.view x tape (tr.take (W.rounds x))) = none := by
        apply hBeforeReject x tape (tr.take (W.rounds x))
        rwa [List.take_take,Nat.min_eq_left hRounds]
      exact (hVReject x tape tr hBefore).1
    · intro lam C tape past x μ v depth core hPast hAccept
      let base := (physicalBase x).length
      have hG := hGeometry lam C
      obtain ⟨R,hJobs,hHorizon,hOrder,hOffset,_,hBankAt⟩ := nativeCCZRun_forAcceptedContinuations hFrontSpec hAuth
        (hVMsg.trans hMsg) lam C tape past base core hG.2.2.2.2.1 hG.2.2.2.2.2.1 (hG.2.2.2.2.2.2 tape) hPast hAccept
      have hOrderExact : R.orders = protocolDistillationOrderTable lam C
          (front.coinLen x-(protocolPreparationCoinWidths lam C).sum) tape := by
        rw [hFrontSpec.preparationOffset_eq_coinLen_sub lam C]
        exact hOrder
      refine ⟨R,hJobs,hHorizon,hOrderExact,fun tr htr => ?_⟩
      have h := hBankAt tr htr
      exact ⟨h,hReplayAt lam C tape tr R hJobs hHorizon hOrder hOffset h⟩

  · intro lam C leftTape rightTape left right x cut start boundary acceptL acceptR hStart hLen hTape hAccepted
      hBefore hBank hRaw
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let core := (Pprep lam C).n
    let base := (physicalBase x).length
    have hStartR : start ≤ right.length := hLen ▸ hStart
    have hW : W.rounds x = cut+1+protocolFourAndGadgetRounds lam C := (hGeometry lam C).1
    have hCut : cut ≤ start := by dsimp only [start]; rw [hW]; omega
    by_cases hPass : acceptL = true
    · have hPassR : acceptR = true := hAccepted.symm.trans hPass
      have hG := hGeometry lam C
      obtain ⟨R,hJobsL,hRosterL,hPiL,hOrderL,hHorizonL,hOffsetL,hBankL,_⟩ := nativeCCZRun_fromAcceptedFront hFrontSpec hAuth
        (hVMsg.trans hMsg) lam C leftTape left base core hG.2.2.2.2.1 hG.2.2.2.2.2.1
        (hG.2.2.2.2.2.2 leftTape) (hCut.trans hStart) hPass
      obtain ⟨T,hJobsR,hRosterR,hPiR,hOrderR,hHorizonR,hOffsetR,hBankR,_⟩ := nativeCCZRun_fromAcceptedFront hFrontSpec hAuth
        (hVMsg.trans hMsg) lam C rightTape right base core hG.2.2.2.2.1 hG.2.2.2.2.2.1
        (hG.2.2.2.2.2.2 rightTape) (hCut.trans hStartR) hPassR
      have hSerializedL : bank (V.view x leftTape left) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
        rw [hBankL,hPiL,hRosterL]
      have hSerializedR : bank (V.view x rightTape right) = tup [wireList (List.ofFn (flatTrapPermutation T.π)),tup T.roster] := by
        rw [hBankR,hPiR,hRosterR]
      obtain ⟨_,_,_,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl hTape
      have hRun : R = T := R.eq_of_serialized_bank T (hJobsL.trans hJobsR.symm)
        (hOrderL.trans (hOrder.trans hOrderR.symm)) (hSerializedL.symm.trans ((hBank hPass).trans hSerializedR))
      obtain ⟨hStateL,hOutL,hNextL⟩ := hReplayAt lam C leftTape left R hJobsL hHorizonL hOrderL hOffsetL hSerializedL
      obtain ⟨hStateR,hOutR,hNextR⟩ := hReplayAt lam C rightTape right T hJobsR hHorizonR hOrderR hOffsetR hSerializedR
      subst T
      let rawL := R.stateAt split tracks start (V.msgBound x) left
      let rawR := R.stateAt split tracks start (V.msgBound x) right
      have hState : rawL = rawR := R.stateAt_congr_report_suffix split tracks start (V.msgBound x) left right hLen hRaw
      have hBefore' : (W.output (W.view x leftTape (left.take start))).isSome =
          (W.output (W.view x rightTape (right.take start))).isSome := congrArg Option.isSome hBefore
      refine ⟨?_,?_,?_⟩
      · intro hEarly
        have hHorizon : V.rounds x = start + R.horizon := by
          change V.rounds x = W.rounds x+R.horizon
          rw [hHorizonL]
          exact (hVSize lam C).1
        have hRelL : left.length-start < R.horizon := by omega
        have hRelR : right.length-start < R.horizon := by omega
        let send (j : ℕ) (hj : j < R.horizon) (accepted : Bool) (raw : Option (NativeCCZKeyState v)) : Str :=
          if accepted then (raw.map (R.command split tracks j (protocolFourGateSlots lam C)
            (protocolFourReportSlots lam C) hj)).getD [] else []
        let passL := (W.output (W.view x leftTape (left.take start))).isSome
        let passR := (W.output (W.view x rightTape (right.take start))).isSome
        have hPassBefore : passL = passR := hBefore'
        have hSendLength (j k : ℕ) (he : j = k) (hj : j < R.horizon) (hk : k < R.horizon) :
            send j hj passR rawR = send k hk passR rawR := by cases he; rfl
        calc
          _ = send (left.length-start) hRelL passL rawL := hNextL hStart hRelL
          _ = send (right.length-start) hRelR passR rawR := by
            rw [hPassBefore,hState]
            exact hSendLength _ _ (congrArg (fun n => n-start) hLen) _ _
          _ = _ := (hNextR hStartR hRelR).symm
      · rw [hOutL,hOutR,hBefore',show R.stateAt split tracks (W.rounds x) (V.msgBound x) left =
          R.stateAt split tracks (W.rounds x) (V.msgBound x) right from hState]
      · intro _
        rw [hStateL,hStateR,show R.stateAt split tracks (W.rounds x) (V.msgBound x) left =
          R.stateAt split tracks (W.rounds x) (V.msgBound x) right from hState]
    · have hFrontNone : front.output (front.view x leftTape (left.take cut)) = none := by
        cases h : front.output (front.view x leftTape (left.take cut))
        · rfl
        · exact False.elim (hPass (by change (front.output _).isSome = true; rw [h]; rfl))
      have hBeforeNone : W.output (W.view x leftTape (left.take start)) = none := by
        apply hBeforeReject x leftTape (left.take start)
        rw [List.take_take,Nat.min_eq_left hCut]
        exact hFrontNone
      obtain ⟨hOutL,hNextL⟩ := hVReject x leftTape left hBeforeNone
      obtain ⟨hOutR,hNextR⟩ := hVReject x rightTape right (hBefore.symm.trans hBeforeNone)
      exact ⟨fun _ => (hNextL hStart).trans (hNextR hStartR).symm,hOutL.trans hOutR.symm,fun h => (hPass h).elim⟩

  · intro lam C tape tr k x gates reports hFirst hStart hEnd hLen hAccept
    let start := W.rounds x
    let cut := front.rounds x
    let past := tr.take cut
    let q := tr.take k
    let base := (physicalBase x).length
    let core := (Pprep lam C).n
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    have hGeometryAt := hGeometry lam C
    have hFit : base+mbqcPlanVertices plans ≤ core := hGeometryAt.2.2.2.2.2.2 tape
    have hBeforeCut : cut ≤ start := by
      change front.rounds x ≤ W.rounds x
      rw [show W.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C from hGeometryAt.1]
      omega
    have hFrontAccepted : (front.output (front.view x tape past)).isSome = true := by
      cases h : front.output (front.view x tape past) with
      | none =>
        have hEarlierNone : W.output (W.view x tape (tr.take start)) = none := by
          apply hBeforeReject x tape (tr.take start)
          rw [List.take_take,Nat.min_eq_left hBeforeCut]
          exact h
        rw [(hVReject x tape tr hEarlierNone).1] at hAccept
        cases hAccept
      | some s => rfl
    have hPastLen : past.length = cut := by
      rw [List.length_take,Nat.min_eq_left (show cut ≤ tr.length by dsimp only [cut]; omega)]
    obtain ⟨R,hJobs,hHorizon,hOrders,hOffset,hLayout,hBankAt⟩ := nativeCCZRun_forAcceptedContinuations hFrontSpec hAuth
      (hVMsg.trans hMsg) lam C tape past base core hGeometryAt.2.2.2.2.1 hGeometryAt.2.2.2.2.2.1 hFit hPastLen hFrontAccepted
    obtain ⟨_,hOut,_⟩ := hReplayAt lam C tape tr R hJobs hHorizon hOrders hOffset (hBankAt tr rfl)
    let accepted := (W.output (W.view x tape (tr.take start))).isSome
    let current := R.stateAt split tracks start (V.msgBound x) tr
    change V.output (V.view x tape tr) = (if accepted then current.map (fun _ => []) else none) at hOut
    have hPass : accepted = true ∧ current.isSome = true := by
      rw [hOut] at hAccept
      cases ha : accepted <;> simp [ha] at hAccept ⊢
      exact hAccept
    have hQTake : q.take cut = past := by
      change (tr.take k).take cut = _
      rw [List.take_take,Nat.min_eq_left (show cut ≤ k by dsimp only [cut]; omega)]
    have hQStart : q.take start = tr.take start := by
      rw [List.take_take,Nat.min_eq_left hStart]
    have hQlen : q.length = k := by
      rw [List.length_take,Nat.min_eq_left hLen]
    have hIndex : q.length-start < R.horizon := by
      rw [hQlen,hHorizon]
      have hEnd' := (hVSize lam C).1
      change V.rounds x = start+protocolCCZDistillationRounds lam C at hEnd'
      omega
    obtain ⟨hGate,hReport⟩ := protocolCCZStaticSlots_fit lam C
    obtain ⟨cmd,hRead,hCommand,hCompact⟩ := R.acceptedPrefix_placedOn hFit hLayout split tracks start (V.msgBound x) k gates reports tr
      hPass.2 hIndex hGate hReport
    obtain ⟨_,_,hNext⟩ := hReplayAt lam C tape q R hJobs hHorizon hOrders hOffset (hBankAt q hQTake)
    have hSend := hNext (by rw [hQlen]; exact hStart) hIndex
    change V.next (V.view x tape q) = (if (W.output (W.view x tape (q.take start))).isSome then _ else []) at hSend
    rw [hQStart,if_pos hPass.1,hCommand] at hSend
    exact ⟨cmd,hRead,by rw [hSend]; exact hFitsV.takeProgram lam C cmd.circuit cmd.dataFits,hFit,hCompact⟩
  · obtain ⟨hRoute,hTail⟩ := protocolFourRoute_of_dispatch hFourDispatch
    exact ⟨reveal,context,bounds,send,check,fourSend,fourCheck,terminalSend,terminalCommand,
      hFourTyped,hMonitor,hRoute,⟨hTerminalSend,hTerminalCommand⟩,hTail,hContextAt,hFits,
      fun lam C => ⟨(hGeometry lam C).1,(hGeometry lam C).2.1,hBoundsAt lam C⟩,hReveal⟩

end QSampVerif.HNTest.NativeMeasurement
