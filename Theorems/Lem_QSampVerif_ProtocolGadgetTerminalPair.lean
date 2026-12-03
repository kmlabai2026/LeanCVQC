import Theorems.Lem_QSampVerif_ProtocolFourDistillationBase
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCallbacks

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram UnaryTupleArithmetic

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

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
      (∀ lam C (tape : Str) (tr : List (Str × Str)) (accept : ℕ → Bool),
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
        V.output view = if accepted && ((List.range completed).map accept).all id then some [] else none) ∧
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
        front.output (front.view x tape (tr.take (front.rounds x))) = none → V.output (V.view x tape tr) = none) := by
  obtain ⟨⟨front,prep,setup,offset,config,source,suffix,geo,base,sizes,reveal,bank,context,bounds,family,
    hFront,hPrep,hFrontSpec,hPrepComplete,hFits,hGeo,hBase,hSizes,hReveal,hBank,hContext,hBounds,hAuth,hPublicPrep,hRevealAt,hCtx⟩⟩ :=
    protocolFourDistillationBase hS b
  let core (lam : ℕ) (C : TargetCircuit) := (prep lam C).n
  have hPrepRounds (lam : ℕ) (C : TargetCircuit) : (prep lam C).steps.length = front.rounds (commonInput lam C) :=
    (hPublicPrep lam C).1
  have hSizesAt (lam : ℕ) (C : TargetCircuit) : sizes (commonInput lam C) =
      input (![core lam C,protocolFourGateSlots lam C,protocolFourReportSlots lam C,
        protocolFourDistillationRounds lam C] : Fin 4 → ℕ) := (hPublicPrep lam C).2.1
  obtain ⟨command,hCommand,_⟩ := fourDistillationRosterCommand_polytime
  obtain ⟨verdict,hVerdict,_⟩ := fourDistillationVerdict_polytime
  obtain ⟨verify,hVerify,_⟩ := fourDistillationReply_polytime hVerdict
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
  obtain ⟨fourSend,hFourSend,_⟩ := fourDistillationSendFromView_polytime hContext hBounds hCommand
  obtain ⟨fourCheck,hFourCheck,_⟩ := fourDistillationCheckFromView_polytime hContext hVerify hFirst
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
    hMsg,hCoin,hDecode,fun _ _ => rfl,hRevealAt,?_,?_,?_,?_,hTerminalAt,hTerm,hPrepComplete,hFitsV,hReject⟩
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
    have h := hReplay x tape tr accept
    rw [hRoundsAt lam C] at h
    exact (h hAt).2
  · intro lam C tape tr i x view r
    exact ⟨hSendAt V x tape tr r i (hCount lam C),hCheckAt V x tape tr r i (hCount lam C)⟩
  · intro lam C tape tr perm roster x μ v depth first view hOff hBank'
    exact hCtx V lam C tape tr perm roster hOff hBank'

end QSampVerif.HNTest.NativeMeasurement
