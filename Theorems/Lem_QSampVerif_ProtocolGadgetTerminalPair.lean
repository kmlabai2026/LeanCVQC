import Theorems.Lem_QSampVerif_ProtocolFourDistillationBase
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCallbacks
import Theorems.Lem_QSampVerif_ProtocolFourGadgetCompact
import Theorems.Lem_QSampVerif_ProtocolCCZFrontAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceCCZBank

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram UnaryTupleArithmetic
open Distillation TriorthogonalCCZ NativeRoundSerializer

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- The disclosure and four-ary stage sends literal commands on each
earlier accepted continuation of the original preparation. -/
def ProtocolFourGadgetPathSpec (front V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) : Prop :=
  ∀ lam C tape (tr : List (Str × Str)) k,
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    front.rounds x+1 ≤ k → k < V.rounds x → k ≤ tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand (Pprep lam C).n gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram (Pprep lam C).n gates reports cmd.circuit cmd.dataFits

/-- Placement of an original physical command in the preparation interval
allocated from the actual input and private tape. -/
def ProtocolPreparationPlaced {core gates : ℕ} (offset physicalBase : Str → Str) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (cmd : SharedEvalCommand core gates) : Prop :=
  let x := commonInput lam C
  let base := (physicalBase x).length
  let width := mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape)
  ∃ hFit : base+width ≤ core, cmd.PlacedOn (wireOffset base hFit)

def ProtocolFourGadgetActivePathSpec (front V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset physicalBase : Str → Str) : Prop :=
  ∀ lam C tape (tr : List (Str × Str)) k,
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    front.rounds x+1 ≤ k → k < V.rounds x → k ≤ tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand (Pprep lam C).n gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram (Pprep lam C).n gates reports cmd.circuit cmd.dataFits ∧
      ProtocolPreparationPlaced offset physicalBase lam C tape cmd

theorem ProtocolFourGadgetActivePathSpec.toPath {front V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {offset physicalBase : Str → Str} (h : ProtocolFourGadgetActivePathSpec front V Pprep offset physicalBase) :
    ProtocolFourGadgetPathSpec front V Pprep := by
  intro lam C tape tr k _ _ _ hStart hEnd hLen hPass
  obtain ⟨cmd,hRead,hSend,_⟩ := h lam C tape tr k hStart hEnd hLen hPass
  exact ⟨cmd,hRead,hSend⟩

/-- Once preparation completes, the disclosure, four-ary distillation,
and gadget decoration callbacks use the accepted bank, decoded reveal
and order data, and clipped raw reports of their own rounds. -/
def ProtocolFourGadgetSuffixQuotient (front V : ClassicalVerifier) (offset bank : Str → Str) : Prop :=
  ∀ lam C leftTape rightTape (left right : List (Str × Str)),
    let x := commonInput lam C
    let cut := front.rounds x
    let boundary := (offset x).length
    let acceptL := (front.output (front.view x leftTape (left.take cut))).isSome
    let acceptR := (front.output (front.view x rightTape (right.take cut))).isSome
    cut ≤ left.length → left.length = right.length →
    (protocolPreparationReveal lam C boundary leftTape = protocolPreparationReveal lam C boundary rightTape ∧
      protocolDistillationOrderTable lam C boundary leftTape = protocolDistillationOrderTable lam C boundary rightTape) →
    acceptL = acceptR →
    (acceptL = true → ∃ perm roster, roster.length = (protocolPreparationJobs lam C).length ∧
      bank (V.view x leftTape left) = tup [perm,tup roster] ∧
      bank (V.view x rightTape right) = tup [perm,tup roster]) →
    (∀ j, cut+1 ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) =
      (right.getD j ([],[])).2.take (V.msgBound x)) →
    V.next (V.view x leftTape left) = V.next (V.view x rightTape right) ∧
    V.output (V.view x leftTape left) = V.output (V.view x rightTape right)

/-- The actual native controller callbacks are certified against the
selected Four tree wires, original terminal pad records and exact raw
reply at the post-disclosure clock. -/
def ProtocolFourTypedCallbacks (front : ClassicalVerifier) (context bounds fourSend fourCheck : Str → Str) : Prop :=
  ∃ command reply verdict : Str → Str,
    FourRosterCommandSpec command ∧ FourRosterVerdictSpec verdict ∧ FourRosterReplySpec verdict reply ∧
    FourRosterSendSpec context bounds command fourSend ∧
    FourRosterCheckSpec context reply fourCheck (fun x => front.rounds x+1)

/-- At the original post-preparation clock, the monitor reads exactly the
checks of the completed Four and terminal gadget rounds. -/
def ProtocolFourStageState (front V : ClassicalVerifier) (reveal send check : Str → Str) : Prop :=
  ∀ lam C (tape : Str) (tr : List (Str × Str)) (accept : ℕ → Bool),
    let x := commonInput lam C
    let view := V.view x tape tr
    let root := front.rounds x+1
    let localRound := tr.length-root
    let completed := min localRound (protocolFourAndGadgetRounds lam C)
    let accepted := (front.output (front.view x tape (tr.take (front.rounds x)))).isSome
    (∀ i < completed, check (tup [view,unary i]) = [accept i]) →
    V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
      else if accepted then
        if tr.length = front.rounds x then reveal (tup [x,tape])
        else if root ≤ tr.length ∧ localRound < protocolFourAndGadgetRounds lam C ∧
          ((List.range completed).map accept).all id = true then send (tup [view,unary localRound])
        else []
      else []) ∧
    V.output view = if accepted && ((List.range completed).map accept).all id then some [] else none

/-- The actual preparation, disclosure, four-ary tree nodes, and terminal
gadget decorations share one uniform prover core and verifier transcript. -/
theorem protocolFourAndGadgetPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ) :
    ∃ (front V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (setup offset config source suffix geometry physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
      (reveal bank context bounds fourSend terminalSend terminalCommand send fourCheck check decode : Str → Str)
      (M : TM2ComputableInPolyTime (id : Str → Str) id decode) (alphabet : ∀ k, Fintype (M.tm.Γ k)),
      letI := alphabet
      front.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config source family ∧
      PolyTimeComputable bank ∧ PolyTimeComputable context ∧ PolyTimeComputable bounds ∧
      PolyTimeComputable geometry ∧ PolyTimeComputable physicalBase ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank ∧
      PolyTimeComputable terminalSend ∧ PolyTimeComputable terminalCommand ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
        decode (NativeProgramEncoding.evalProgram n g r E hFit) = NativeProgramEncoding.rawEvalProgram n g r E hFit) ∧
      (∀ lam C, P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
        (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
        (protocolFourAndGadgetRounds lam C)) ∧
      (∀ lam C tape, let x := commonInput lam C
        reveal (tup [x,tape]) = protocolPreparationReveal lam C (offset x).length tape) ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C ∧
        (Pprep lam C).steps.length = front.rounds x ∧
        (P lam C).steps.length = V.rounds x ∧
        bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)] ∧
        geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) ∧
        physicalBase x = unary (physicalBase x).length ∧
        ∀ tape, (physicalBase x).length+
          mbqcPlanVertices (protocolRosterPlansFromTape lam C (offset x).length tape) ≤ (Pprep lam C).n) ∧
      ProtocolFourStageState front V reveal send check ∧
      (∀ lam C tape tr i, let x := commonInput lam C
        let view := V.view x tape tr
        let r := protocolFourDistillationRounds lam C
        send (tup [view,unary i]) =
          (if i < r then fourSend (tup [view,unary i]) else terminalSend (tup [view,unary (i-r)])) ∧
        check (tup [view,unary i]) = (if i < r then fourCheck (tup [view,unary i]) else [true])) ∧
      (∀ lam C tape tr (perm : Str) (roster : List Str),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let first := (offset x).length
        let view := V.view x tape tr
        offset x = unary first → bank view = tup [perm,tup roster] →
        context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
          tup roster,perm,tup ((protocolDistillationOrderTable lam C first tape).map fun bit => [bit])]) ∧
      (∀ (W : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str))
        (depth v ambient gates reports : ℕ) (jobs : List PreparationTreeKind) (roster : List Str) (perm order : Str)
        (i : Fin (gadgetTerminalJobIndices jobs).length),
        let view := W.view x tape tr
        let job := (gadgetTerminalJobIndices jobs)[i]
        ∀ h : job < roster.length,
          context view = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order] →
          bounds x = tup [unary ambient,unary gates,unary reports] →
          terminalSend (tup [view,unary i.val]) =
            terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),roster[job]'h])) ∧
      (∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : PreparationLeafPlacement .cnotPair v base ambient sourceRounds plans)
        (keys : List Str) (hFirst : 0 < L.selected.length) (gates reports : ℕ),
        2*(3*7^v) ≤ gates →
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let selected := preparationSelectedRunBank .cnotPair v base L.first copies keys L.selected
        terminalCommand (tup [unary ambient,unary gates,unary reports,unary (7^v),tup selected]) =
          gadgetTerminalProgram v (gadgetTerminalFirstLeaf L hFirst) gates reports) ∧
      (∀ (lam : ℕ) (C : TargetCircuit) (ε : ℝ), 0 ≤ ε →
        S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε →
        ProtocolPreparationCompleteBound front Pprep lam C ε) ∧ ProtocolSharedEvalFits V Pprep ∧
      (∀ x tape (tr : List (Str × Str)),
        front.output (front.view x tape (tr.take (front.rounds x))) = none → V.output (V.view x tape tr) = none) ∧
      ProtocolFourGadgetActivePathSpec front V Pprep offset physicalBase ∧ ProtocolHonestPreparationImplementation S family Pprep physicalBase ∧
      ProtocolFourGadgetSuffixQuotient front V offset bank ∧
      ProtocolFourTypedCallbacks front context bounds fourSend fourCheck := by
  obtain ⟨⟨front,prep,setup,offset,config,source,suffix,geo,base,sizes,reveal,bank,context,bounds,family,
    hFront,hPrep,hFrontSpec,hPrepComplete,hFits,hGeo,hBase,hSizes,hReveal,hBank,hContext,hBounds,hAuth,hPublicPrep,hRevealAt,hCtx,hImpl⟩⟩ :=
    protocolFourDistillationBase hS b
  let core (lam : ℕ) (C : TargetCircuit) := (prep lam C).n
  have hPrepRounds (lam : ℕ) (C : TargetCircuit) : (prep lam C).steps.length = front.rounds (commonInput lam C) :=
    (hPublicPrep lam C).1
  have hSizesAt (lam : ℕ) (C : TargetCircuit) : sizes (commonInput lam C) =
      input (![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
        protocolFourDistillationRounds lam C] : Fin 4 → ℕ) := (hPublicPrep lam C).2.1
  obtain ⟨command,hCommand,hCommandExact,hCommandAt⟩ := fourDistillationRosterCircuit_compact_polytime
  obtain ⟨verdict,hVerdict,hVerdictAt⟩ := fourDistillationVerdict_polytime
  obtain ⟨verify,hVerify,hVerifyAt⟩ := fourDistillationReply_polytime hVerdict
  choose dim hDim hD using (fun j : Fin 4 => tupField_polytime j)
  let first (x : Str) := front.rounds x+1
  have hOne : PolyTimeComputable (fun _ : Str => unary 1) := by
    have h : StringTransducers.rewriteBits (unary 1) [] (fun _ => []) = fun _ => unary 1 := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_eq_nil_iff]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hFirst : PolyTimeComputable (fun x => unary (first x)) := by
    have h : (fun x => unary (first x)) = fun x => unary (front.rounds x) ++ unary 1 :=
      funext fun x => List.replicate_add (front.rounds x) 1 true
    rw [h]
    exact hFront.2.2.1.append hOne
  obtain ⟨fourSend,hFourSend,hFourSendAt⟩ := fourDistillationSendFromView_polytime hContext hBounds hCommand
  obtain ⟨fourCheck,hFourCheck,hFourCheckAt⟩ := fourDistillationCheckFromView_polytime hContext hVerify hFirst
  obtain ⟨terminalCommand,hTerminalCommand,hTerm⟩ := gadgetTerminalFirstLeafProgram_polytime
  obtain ⟨terminalSend,hTerminalSend,hTerminalAt⟩ := gadgetTerminalSendFromView_polytime hContext hBounds hTerminalCommand
  obtain ⟨fourCount,hFourCount,hCount⟩ := protocolFourDistillationRounds_polytime
  have hTrivial : PolyTimeComputable (fun _ : Str => [true]) := hOne
  obtain ⟨send,hSend,hSendAt⟩ := switchVerifierStage_polytime hFourCount hFourSend hTerminalSend
  obtain ⟨check,hCheck,hCheckAt⟩ := switchVerifierStage_polytime hFourCount hFourCheck hTrivial
  obtain ⟨total,hTotal,hTotalAt⟩ := protocolFourAndGadgetRounds_polytime
  let rounds (x : Str) := (total x).length
  have hRounds : PolyTimeComputable (fun x => unary (rounds x)) := unaryLength_polytime.comp hTotal
  have hRoundsAt (lam : ℕ) (C : TargetCircuit) : rounds (commonInput lam C) = protocolFourAndGadgetRounds lam C := by
    change (total (commonInput lam C)).length = _
    rw [hTotalAt]
    exact List.length_replicate
  obtain ⟨V,pass,hV,hPass,hMsg,hCoin,hRound,hReject,hReplay⟩ :=
    verifierPreparationMonitored_polytime hFront hRounds hReveal hSend hCheck
  let sizesWithTerminal (w : Str) := tup [dim 0 (sizes w),dim 1 (sizes w),dim 2 (sizes w),total w]
  have hPublic : PolyTimeComputable sizesWithTerminal := by
    apply tuple_polytime [dim 0 ∘ sizes,dim 1 ∘ sizes,dim 2 ∘ sizes,total]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    all_goals first | exact (hDim _).comp hSizes | exact hTotal
  have hPublicAt (lam : ℕ) (C : TargetCircuit) : sizesWithTerminal (commonInput lam C) =
      input (![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
        protocolFourAndGadgetRounds lam C] : Fin 4 → ℕ) := by
    let a : Fin 4 → ℕ := ![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
      protocolFourDistillationRounds lam C]
    change tup [dim 0 (sizes (commonInput lam C)),dim 1 (sizes (commonInput lam C)),
      dim 2 (sizes (commonInput lam C)),total (commonInput lam C)] = _
    rw [hSizesAt,hTotalAt,show dim 0 (input a) = unary (a 0) from hD 0 (unary ∘ a),
      show dim 1 (input a) = unary (a 1) from hD 1 (unary ∘ a),
      show dim 2 (input a) = unary (a 2) from hD 2 (unary ∘ a)]
    rfl
  obtain ⟨decode,M,hAlphabet,hDecode⟩ := evalProgramDecoder_normalized
  obtain ⟨alphabet⟩ := hAlphabet
  let _ : ∀ k, Fintype (M.tm.Γ k) := alphabet
  let disclosed := fun lam C => (prep lam C).appendDisclosure
  have hDisclosed : IsQPTProver disclosed := Prover.appendDisclosure_qpt prep hPrep
  let Q := fun lam C => appendSharedPipeline M.toTM2ComputableAux (disclosed lam C)
    (sharedEvalBounds M (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
    (protocolFourAndGadgetRounds lam C)
  have hQ : IsQPTProver Q :=
    appendSharedEvalPipeline_qpt M disclosed hDisclosed protocolFourGateSlots protocolFourReportSlots
      protocolFourAndGadgetRounds ⟨sizesWithTerminal,hPublic,hPublicAt⟩
  have hFitsV : ProtocolSharedEvalFits V prep := by
    unfold ProtocolSharedEvalFits at hFits ⊢
    rw [hMsg]
    exact hFits
  refine ⟨front,V,prep,Q,setup,offset,config,source,suffix,geo,base,family,reveal,bank,context,bounds,
    fourSend,terminalSend,terminalCommand,send,fourCheck,check,decode,M,alphabet,
    hFront,hV,hPrep,hQ,hFrontSpec,hBank,hContext,hBounds,hGeo,hBase,hAuth,hTerminalSend,hTerminalCommand,
    hMsg,hCoin,hDecode,fun _ _ => rfl,hRevealAt,?_,?_,?_,?_,hTerminalAt,hTerm,hPrepComplete,hFitsV,hReject,?_,hImpl,?_,
    ⟨command,verify,verdict,hCommandExact,hVerdictAt,hVerifyAt,hFourSendAt,hFourCheckAt⟩⟩
  · intro lam C x
    have hR : V.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C :=
      (hRound x).trans (congrArg (fun n => front.rounds x+1+n) (hRoundsAt lam C))
    have hP := hPublicPrep lam C
    refine ⟨hR,hP.1,?_,hP.2.2⟩
    · let d := sharedEvalBounds M (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      calc
        _ = (disclosed lam C).steps.length+protocolFourAndGadgetRounds lam C :=
          appendSharedPipeline_rounds M.toTM2ComputableAux (disclosed lam C) d rfl _
        _ = front.rounds x+1+protocolFourAndGadgetRounds lam C := by
          change (prep lam C).appendDisclosure.steps.length+protocolFourAndGadgetRounds lam C = _
          rw [Prover.appendDisclosure_rounds,hPrepRounds]
        _ = _ := hR.symm
  · intro lam C tape tr accept x view root localRound completed accepted hAt
    have h := hReplay x tape tr
    dsimp only at h
    rw [hRoundsAt lam C] at h
    have hWord := verifierCheckWords_eq completed (fun i => check (tup [view,unary i])) accept hAt
    change (List.range (min (tr.length-(front.rounds x+1)) (protocolFourAndGadgetRounds lam C))).flatMap
      (fun i => check (tup [V.view x tape tr,unary i])) = _ at hWord
    rw [hWord] at h
    exact h.2
  · intro lam C tape tr i x view r
    exact ⟨hSendAt V x tape tr r i (hCount lam C),hCheckAt V x tape tr r i (hCount lam C)⟩
  · intro lam C tape tr perm roster x μ v depth first view hOff hBank'
    exact hCtx V lam C tape tr perm roster hOff hBank'
  · intro lam C tape tr k x gates reports hStart hBefore hEnd hAccepted
    let root := front.rounds x+1
    let q := tr.take k
    let pos := k-root
    let allRounds := protocolFourAndGadgetRounds lam C
    let fourRounds := protocolFourDistillationRounds lam C
    let passed (u : List (Str × Str)) (n : ℕ) :=
      ((List.range n).flatMap fun i => check (tup [V.view x tape u,unary i])).all id
    have hRoundV : V.rounds x = root+allRounds :=
      (hRound x).trans (congrArg (fun n => root+n) (hRoundsAt lam C))
    have hPos : pos < allRounds := by omega
    have hQLen : q.length = k := by
      change (tr.take k).length = k
      rw [List.length_take,Nat.min_eq_left hEnd]
    let cut := front.rounds x
    have hQTake : q.take cut = tr.take cut := by
      change (tr.take k).take cut = _
      rw [List.take_take,Nat.min_eq_left (by omega)]
    let accepted := (front.output (front.view x tape (tr.take cut))).isSome
    let completed := min (tr.length-root) allRounds
    obtain ⟨_,_,hOut⟩ := hReplay x tape tr
    rw [hRoundsAt lam C] at hOut
    change V.output (V.view x tape tr) = (if accepted && passed tr completed then some [] else none) at hOut
    have hPass : accepted = true ∧ passed tr completed = true := by
      rw [hOut] at hAccepted
      cases ha : accepted <;> simp [ha] at hAccepted ⊢
      exact hAccepted
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let location := (base x).length
    let jobs := protocolPreparationJobs lam C
    let π := protocolPrivatePermutation lam C boundary tape
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let keys := protocolCCZRecordedKeys S V lam C boundary tape tr p
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let reveals := protocolPreparationRevealRows lam C boundary tape
    let roster := preparationSelectedRosterBank v location jobs reveals copies keys
    let perm := wireList (List.ofFn π)
    let order := tup ((protocolDistillationOrderTable lam C boundary tape).map fun bit => [bit])
    let ctx := tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
    have hPub := hPublicPrep lam C
    have hGeoAt : geo x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) := hPub.2.2.2.1
    have hBaseAt : base x = unary location := hPub.2.2.2.2.1
    have hWires : location+mbqcPlanVertices plans ≤ core lam C := hPub.2.2.2.2.2 tape
    have hLimits : bounds x = tup [unary (core lam C),unary gates,unary reports] := hPub.2.2.1
    have hCut : cut ≤ tr.length := by omega
    obtain ⟨hOffset,hWholeBank⟩ := protocolCCZBank_fromAcceptedFront hFrontSpec hAuth hMsg lam C tape tr location (core lam C)
      hGeoAt hBaseAt hWires hCut hPass.1
    have hBankQ : bank (V.view x tape q) = bank (V.view x tape tr) := by
      have h₁ := protocolCCZBank_takeFront hFrontSpec hAuth hMsg lam C tape tr location (core lam C) hGeoAt hBaseAt hWires hCut hPass.1
      have hLenQ : cut ≤ q.length := by rw [hQLen]; omega
      have hPassQ : (front.output (front.view x tape (q.take cut))).isSome = true := by rw [hQTake]; exact hPass.1
      have h₂ := protocolCCZBank_takeFront hFrontSpec hAuth hMsg lam C tape q location (core lam C) hGeoAt hBaseAt hWires hLenQ hPassQ
      change bank (V.view x tape (q.take cut)) = bank (V.view x tape q) at h₂
      rw [hQTake] at h₂
      exact h₂.symm.trans h₁
    have hCtxFull : context (V.view x tape tr) = ctx := hCtx V lam C tape tr perm roster hOffset hWholeBank
    have hCtxQ : context (V.view x tape q) = ctx :=
      hCtx V lam C tape q perm roster hOffset (hBankQ.trans hWholeBank)
    have hChecks (i : ℕ) (hi : i < pos) :
        check (tup [V.view x tape q,unary i]) = check (tup [V.view x tape tr,unary i]) := by
      rw [hCheckAt V x tape q fourRounds i (hCount lam C),hCheckAt V x tape tr fourRounds i (hCount lam C)]
      by_cases hEarly : i < fourRounds
      · rw [if_pos hEarly,if_pos hEarly]
        have hAtQ : first x+i < q.length := by rw [hQLen]; change root+i < k; omega
        have hAtTr : first x+i < tr.length := by rw [hQLen] at hAtQ; omega
        rw [hFourCheckAt V x tape q i hAtQ,hFourCheckAt V x tape tr i hAtTr,hCtxQ,hCtxFull]
        change verify (tup [ctx,unary i,((tr.take k)[first x+i]'hAtQ).2.take (V.msgBound x)]) = _
        rw [List.getElem_take]
      · rw [if_neg hEarly,if_neg hEarly]
    have hFold : passed q pos = true := by
      apply List.all_eq_true.mpr
      intro digit hd
      obtain ⟨i,hi,hd⟩ := List.mem_flatMap.mp hd
      have hi' : i < pos := List.mem_range.mp hi
      rw [hChecks i hi'] at hd
      have hDone : i < completed := by dsimp only [completed]; omega
      exact List.all_eq_true.mp hPass.2 digit (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hDone,hd⟩)
    obtain ⟨_,hNext,_⟩ := hReplay x tape q
    rw [hRoundsAt lam C] at hNext
    change V.next (V.view x tape q) =
      (if q.length < cut then _ else if (front.output (front.view x tape (q.take cut))).isSome then
        if q.length = cut then _ else if root ≤ q.length ∧ q.length-root < allRounds ∧
          passed q (min (q.length-root) allRounds) = true then send (tup [V.view x tape q,unary (q.length-root)]) else [] else []) at hNext
    rw [hQTake,hQLen,if_neg (by omega),if_pos hPass.1,if_neg (by omega),show k-root = pos from rfl,
      Nat.min_eq_left hPos.le,if_pos ⟨hStart,hPos,hFold⟩] at hNext
    have hSend : V.next (V.view x tape q) = send (tup [V.view x tape q,unary pos]) := hNext
    rw [hSendAt V x tape q fourRounds pos (hCount lam C)] at hSend
    have hLen : jobs.length = tapes.length := (protocolPreparationRunTapes_length lam C boundary tape).symm
    have hKeyFit : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length :=
      (protocolCCZRecordedKeys_length S V lam C boundary tape tr p).ge
    have hFit (kind : PreparationTreeKind) : 6*kind.resourceRows v ≤ gates ∧ 3*kind.resourceRows v ≤ reports :=
      protocolFourSlots_fit lam C kind
    have hCert : ∃ cmd : SharedEvalCommand (core lam C) gates, cmd.circuit.outW.length ≤ reports ∧
        V.next (V.view x tape q) = NativeProgramEncoding.evalProgram (core lam C) gates reports cmd.circuit cmd.dataFits ∧
        cmd.PlacedOn (wireOffset location hWires) := by
      by_cases hIn : pos < fourRounds
      · rw [if_pos hIn,hFourSendAt V x tape q pos depth v (core lam C) gates reports jobs roster perm order hCtxQ hLimits] at hSend
        have hRange : pos < (fourPreparationJobIndices jobs).length*distillationRounds depth := by
          rw [fourPreparationJobIndices_length]
          exact hIn
        obtain ⟨cmd,hRead,hActual,hPlaced⟩ := hCommandAt v depth bits location (core lam C) sourceRounds gates reports pos π jobs tapes keys
          hLen hWires hKeyFit hRange (fun kind _ => hFit kind)
        exact ⟨cmd,hRead,hSend.trans hActual,hPlaced⟩
      · rw [if_neg hIn] at hSend
        have hTerminal : pos-fourRounds < (gadgetTerminalJobIndices jobs).length := by
          have h : allRounds = fourRounds+(gadgetTerminalJobIndices jobs).length := rfl
          omega
        let i : Fin (gadgetTerminalJobIndices jobs).length := ⟨pos-fourRounds,hTerminal⟩
        let job := (gadgetTerminalJobIndices jobs)[i]
        let L := preparationRosterGadgetPlacement v depth bits location (core lam C) sourceRounds π jobs tapes keys hLen hWires hKeyFit i
        obtain ⟨hLeaves,hRecord⟩ := preparationRosterGadgetPlacement_record v depth bits location (core lam C) sourceRounds π jobs tapes keys
          hLen hWires hKeyFit i
        have hSelected : 0 < L.selected.length := by rw [show L.selected.length = 4^depth from hLeaves]; positivity
        have hSlot : job < roster.length := by
          change job < (preparationSelectedRosterBank v location jobs reveals copies keys).length
          simp only [preparationSelectedRosterBank,List.length_map,List.length_range]
          exact (gadgetTerminalJobIndices_valid jobs job (List.getElem_mem i.isLt)).1
        have hRecordAt : roster[job]'hSlot = tup (preparationSelectedRunBank .cnotPair v location L.first copies keys L.selected) :=
          Option.some.inj ((List.getElem?_eq_getElem hSlot).symm.trans hRecord)
        have hGate : 2*(3*7^v) ≤ gates := Nat.mul_le_mul_right _ (by decide : 2 ≤ 195)
        change V.next (V.view x tape q) = terminalSend (tup [V.view x tape q,unary i.val]) at hSend
        rw [hTerminalAt V x tape q depth v (core lam C) gates reports jobs roster perm order i hSlot hCtxQ hLimits,hRecordAt] at hSend
        let E := gadgetTerminalEval v (gadgetTerminalFirstLeaf L hSelected)
        let cmd : SharedEvalCommand (core lam C) gates :=
          ⟨E,le_rfl,(gadgetTerminalCircuit_gateCount v _).trans_le hGate⟩
        obtain ⟨small,hSmall⟩ := gadgetTerminalEval_compact L hWires hSelected
        have hCompact : cmd.PlacedOn (wireOffset location hWires) :=
          ⟨⟨gadgetTerminalEval v small,le_rfl,(gadgetTerminalCircuit_gateCount v _).trans_le hGate⟩,hSmall⟩
        exact ⟨cmd,Nat.zero_le _,hSend.trans (hTerm L keys hSelected gates reports hGate),hCompact⟩
    obtain ⟨cmd,hRead,hActual,hPlaced⟩ := hCert
    exact ⟨cmd,hRead,by rw [hActual]; exact hFitsV.takeProgram lam C cmd.circuit cmd.dataFits, hWires,hPlaced⟩

  · intro lam C leftTape rightTape left right x cut boundary acceptL acceptR hCut hLen hPrivate hAccepted hBanks hRaw
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    let root := cut+1
    let rel := left.length-root
    let total := protocolFourAndGadgetRounds lam C
    let done := min rel total
    let pass (view : Str) := ((List.range done).flatMap (fun i => check (tup [view,unary i]))).all id
    obtain ⟨_,hNextL,hOutL⟩ := hReplay x leftTape left
    obtain ⟨_,hNextR,hOutR⟩ := hReplay x rightTape right
    rw [hRoundsAt lam C] at hNextL hOutL hNextR hOutR
    have hEarlyL : ¬ left.length < cut := Nat.not_lt_of_ge hCut
    have hEarlyR : ¬ right.length < cut := by omega
    simp only [show ¬ left.length < front.rounds x from hEarlyL,show ¬ right.length < front.rounds x from hEarlyR,
      if_false] at hNextL hNextR
    have hCutEq : (left.length = cut) = (right.length = cut) := by rw [hLen]
    have hRel : right.length-(front.rounds x+1) = rel := by rw [← hLen]
    change _ = (if acceptL then _ else []) at hNextL
    change _ = (if acceptR then _ else []) at hNextR
    change _ = (if acceptL && pass viewL then some [] else none) at hOutL
    change _ = (if acceptR && ((List.range (min (right.length-(front.rounds x+1)) total)).flatMap
      (fun i => check (tup [viewR,unary i]))).all id then some [] else none) at hOutR
    rw [hRel] at hOutR
    change _ = (if acceptR && pass viewR then some [] else none) at hOutR
    by_cases hPass : acceptL = true
    · have hPassR : acceptR = true := hAccepted.symm.trans hPass
      obtain ⟨perm,roster,hRoster,hBankL,hBankR⟩ := hBanks hPass
      let μ := protocolScale lam C.encode.length
      let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
      let v := Nat.clog 3 (μ^3)
      let jobs := protocolPreparationJobs lam C
      let order := tup ((protocolDistillationOrderTable lam C boundary leftTape).map fun bit => [bit])
      let ctx := tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster,perm,order]
      let gates := protocolFourGateSlots lam C
      let reports := protocolFourReportSlots lam C
      let four := protocolFourDistillationRounds lam C
      have hOffset : offset x = unary boundary := by
        have h := (hFrontSpec lam C leftTape).2.2.2.2.1
        change offset x = unary _ at h
        dsimp only [boundary]
        rw [h]
        simp [unary]
      obtain ⟨hRevealEq,hOrderEq⟩ := hPrivate
      have hCtxL : context viewL = ctx := hCtx V lam C leftTape left perm roster hOffset hBankL
      have hCtxR : context viewR = ctx := by
        have h := hCtx V lam C rightTape right perm roster hOffset hBankR
        rw [← hOrderEq] at h
        exact h
      have hRevealSame : reveal (tup [x,leftTape]) = reveal (tup [x,rightTape]) := by
        rw [hRevealAt,hRevealAt]
        exact hRevealEq
      have hChecks (i : ℕ) (hi : i < done) : check (tup [viewL,unary i]) = check (tup [viewR,unary i]) := by
        rw [hCheckAt V x leftTape left four i (hCount lam C),hCheckAt V x rightTape right four i (hCount lam C)]
        by_cases he : i < four
        · rw [if_pos he,if_pos he]
          have hAtL : first x+i < left.length := by
            have := Nat.min_le_left rel total
            change root+i < left.length
            dsimp only [rel] at this
            omega
          have hAtR : first x+i < right.length := by omega
          rw [hFourCheckAt V x leftTape left i hAtL,hFourCheckAt V x rightTape right i hAtR,hCtxL,hCtxR]
          have heq := hRaw (first x+i) (by change cut+1 ≤ cut+1+i; omega)
          rw [List.getD_eq_getElem _ _ hAtL,List.getD_eq_getElem _ _ hAtR] at heq
          rw [heq]
        · rw [if_neg he,if_neg he]
      have hPassed : pass viewL = pass viewR := by
        unfold pass
        rw [List.flatMap_congr (fun i hi => hChecks i (List.mem_range.mp hi))]
      have hSendSame (hLocal : rel < total) : send (tup [viewL,unary rel]) = send (tup [viewR,unary rel]) := by
        rw [hSendAt V x leftTape left four rel (hCount lam C),hSendAt V x rightTape right four rel (hCount lam C)]
        have hLimits : bounds x = tup [unary (core lam C),unary gates,unary reports] := (hPublicPrep lam C).2.2.1
        by_cases he : rel < four
        · rw [if_pos he,if_pos he]
          rw [hFourSendAt V x leftTape left rel depth v (core lam C) gates reports jobs roster perm order hCtxL hLimits,
            hFourSendAt V x rightTape right rel depth v (core lam C) gates reports jobs roster perm order hCtxR hLimits]
        · rw [if_neg he,if_neg he]
          have hTerminal : rel-four < (gadgetTerminalJobIndices jobs).length := by
            have h : total = four+(gadgetTerminalJobIndices jobs).length := rfl
            omega
          let i : Fin (gadgetTerminalJobIndices jobs).length := ⟨rel-four,hTerminal⟩
          have hSlot : (gadgetTerminalJobIndices jobs)[i] < roster.length := by
            rw [hRoster]
            exact (gadgetTerminalJobIndices_valid jobs _ (List.getElem_mem i.isLt)).1
          change terminalSend (tup [viewL,unary i.val]) = terminalSend (tup [viewR,unary i.val])
          rw [hTerminalAt V x leftTape left depth v (core lam C) gates reports jobs roster perm order i hSlot hCtxL hLimits,
            hTerminalAt V x rightTape right depth v (core lam C) gates reports jobs roster perm order i hSlot hCtxR hLimits]
      refine ⟨?_,?_⟩
      · rw [hNextL,hNextR]
        simp only [hPass,hPassR,if_true,← hLen,hRevealSame]
        change (if left.length = cut then _ else if root ≤ left.length ∧ rel < total ∧ pass viewL = true then _ else []) =
          if left.length = cut then _ else if root ≤ left.length ∧ rel < total ∧ pass viewR = true then _ else []
        rw [hPassed]
        by_cases hl : rel < total
        · rw [hSendSame hl]
        · simp [hl]
      · rw [hOutL,hOutR,hPass,hPassR,hPassed]
    · have hPassR : ¬ acceptR = true := fun h => hPass (hAccepted.trans h)
      refine ⟨?_,?_⟩
      · rw [hNextL,hNextR,if_neg hPass,if_neg hPassR]
      · have hNoL : acceptL = false := Bool.eq_false_of_not_eq_true hPass
        have hNoR : acceptR = false := Bool.eq_false_of_not_eq_true hPassR
        simp only [hOutL,hOutR,hNoL,hNoR,Bool.false_and,Bool.false_eq_true,if_false]

end QSampVerif.HNTest.NativeMeasurement
