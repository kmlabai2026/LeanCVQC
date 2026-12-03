import Theorems.Lem_QSampVerif_ProtocolCCZRuntimePair
import Theorems.Lem_QSampVerif_ProtocolCCZRunFromFront

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram TrapCode TriorthogonalCCZ

attribute [local irreducible] protocolScale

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
                (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] else []) ∧ ProtocolSharedEvalFits V Pprep := by
  obtain ⟨front,W,Pprep,_,setup,offset,config,source,suffix,geometry,physicalBase,family,
      reveal,bank,context,bounds,fourSend,terminalSend,terminalCommand,send,fourCheck,check,decode,M,alphabet,
      hFront,hW,hPrep,_,hFrontSpec,hBank,hContext,hBounds,hGeo,hBase,hAuth,_,_,
      hMsg,hCoin,hDecode,_,hReveal,hGeometry,hMonitor,_,hContextAt,_,_,hPrepComplete,hFits⟩ := protocolFourAndGadgetPair hS b
  let _ := alphabet
  have hBoundsAt (lam : ℕ) (C : TargetCircuit) := (hGeometry lam C).2.2.2.1
  have hEarlier (lam : ℕ) (C : TargetCircuit) : W.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolFourAndGadgetRounds lam C := by
    rw [(hGeometry lam C).1,(hGeometry lam C).2.1]
  obtain ⟨V,P,state,hV,hP,hState,hVMsg,hVCoin,hVSize,hVBefore,hR⟩ := protocolAppendCCZRuntimePair Pprep hW hPrep M
    hBounds hContext hBoundsAt hEarlier split tracks
  have hFitsV : ProtocolSharedEvalFits V Pprep := by
    unfold ProtocolSharedEvalFits at hFits ⊢
    rw [hVMsg]
    exact hFits
  refine ⟨front,W,V,Pprep,P,suffix,setup,offset,config,source,geometry,physicalBase,bank,bounds,state,decode,check,family,M,alphabet,
    hFront,hW,hV,hPrep,hP,hState,hBounds,hBank,hGeo,hBase,hFrontSpec,hAuth,hVMsg.trans hMsg,hVCoin.trans hCoin,hDecode,
    ?_,?_,?_,?_,hPrepComplete,?_,hFitsV⟩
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
    obtain ⟨R,hJobs,hRoster,hPi,hOrder,hHorizon,hOffset,hBankAt⟩ := nativeCCZRun_fromAcceptedFront hFrontSpec hAuth
      (hVMsg.trans hMsg) lam C tape tr base core hG.2.2.2.2.1 hG.2.2.2.2.2.1
      (hG.2.2.2.2.2.2 tape) hFull hAccept
    let perm := wireList (List.ofFn (flatTrapPermutation R.π))
    let orders := tup (R.orders.map fun b => [b])
    have hOldView : W.view x tape tr = view := by
      change W.view x tape tr = V.view x tape tr
      unfold ClassicalVerifier.view
      rw [hVMsg]
    have hb : bank view = tup [perm,tup R.roster] := by
      change bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]
      rw [hBankAt,hPi,hRoster]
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
    exact ⟨R,hJobs,hHorizon,hb,hOrder,hst,hFinish,hSend⟩

end QSampVerif.HNTest.NativeMeasurement
