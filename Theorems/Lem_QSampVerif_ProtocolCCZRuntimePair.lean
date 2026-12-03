import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks
import Theorems.Lem_QSampVerif_ProtocolCCZSharedPrefix
import Theorems.Lem_QSampVerif_ProtocolCCZStaticNodeCommands

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity Turing NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

/-- Append the literal CCZ runtime to the existing preparation and gadget
pair. The send, replay and acceptance functions use the same original
private tape, clipped transcript, shared physical core and public clock. -/
theorem protocolAppendCCZRuntimePair {front : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hPrefix : front.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds handoff : Str → Str} (hBounds : PolyTimeComputable bounds) (hHandoff : PolyTimeComputable handoff)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hPrefixRounds : ∀ lam C, front.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolFourAndGadgetRounds lam C)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover) (state : Str → Str),
      V.IsPPT ∧ IsQPTProver P ∧ PolyTimeComputable state ∧ V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = front.rounds x+protocolCCZDistillationRounds lam C ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughCCZRounds lam C)) ∧
      (∀ x tape (tr : List (Str × Str)), tr.length < front.rounds x →
        V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
      (∀ x tape (tr : List (Str × Str)),
        front.output (front.view x tape (tr.take (front.rounds x))) = none →
        V.output (V.view x tape tr) = none ∧
        (front.rounds x ≤ tr.length → V.next (V.view x tape tr) = [])) ∧
      ∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let μ := protocolScale lam C.encode.length
        let v := Nat.clog 3 (μ^3)
        let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
        let ambient := (Pprep lam C).n
        let view := V.view x tape tr
        let accepted := (front.output (front.view x tape (tr.take (front.rounds x)))).isSome
        ∀ (R : NativeCCZRun v depth ambient) (perm order : Str),
          R.jobs = protocolPreparationJobs lam C → R.horizon = protocolCCZDistillationRounds lam C →
          R.context = cczClockReplayContext depth v R.jobs R.roster perm order →
          handoff (front.view x tape tr) = tup [preparationJobsCode R.jobs,unary (4^depth),unary (7^v),tup R.roster,perm,order] →
          let current := R.stateAt split tracks (front.rounds x) (front.msgBound x) tr
          state view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
          V.output view = (if accepted then current.map (fun _ => []) else none) ∧
          (tr.length < front.rounds x → V.next view = front.next (front.view x tape tr)) ∧
          ∀ (_after : front.rounds x ≤ tr.length) (hRound : tr.length-front.rounds x < R.horizon),
            V.next view = if accepted then (current.map (R.command split tracks (tr.length-front.rounds x)
              (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hRound)).getD [] else [] := by
  obtain ⟨context,hContext,hCtx⟩ := nativeCCZViewContext_polytime hHandoff
  obtain ⟨rounds,hRounds,hr⟩ := protocolCCZDistillationRounds_polytime
  let extra (x : Str) := (rounds x).length
  have hExtra : PolyTimeComputable (fun x => unary (extra x)) := unaryLength_polytime.comp hRounds
  have hExtraAt (lam : ℕ) (C : TargetCircuit) : extra (commonInput lam C) = protocolCCZDistillationRounds lam C := by
    change (rounds (commonInput lam C)).length = _
    rw [hr]
    exact List.length_replicate
  have hStart : PolyTimeComputable (fun x => unary (front.rounds x)) := hPrefix.2.2.1
  obtain ⟨state,next,finish,hState,hNext,hFinish,hAt⟩ := nativeCCZViewCallbacks_polytime split tracks hStart hExtra hContext hBounds
  obtain ⟨V,P,hV,hP,hMsg,hCoin,hRounds',hPair⟩ := protocolAppendCCZSharedPrefix Pprep hPrefix hPrep M hBounds hBoundsAt
    hPrefixRounds hNext hFinish
  refine ⟨V,P,state,hV,hP,hState,hMsg,hCoin,hRounds',?_,?_,?_⟩
  · intro x tape tr before
    rw [(hPair x tape tr).1,if_pos before]
  · intro x tape tr hReject
    refine ⟨?_,?_⟩
    · rw [(hPair x tape tr).2,hReject]
      rfl
    · intro hAfter
      rw [(hPair x tape tr).1,if_neg (Nat.not_lt.mpr hAfter),hReject]
      rfl
  intro lam C tape tr x μ v depth ambient view accepted R perm order hJobs hHorizon hRuntime hOld current
  have hView : V.view x tape tr = front.view x tape tr := by
    unfold ClassicalVerifier.view
    rw [hMsg]
  have hHandoffAt : handoff view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),tup R.roster,perm,order] := by
    change handoff (V.view x tape tr) = _
    rw [hView,hOld,hJobs]
  have hContextAt : context view = R.context := by
    have h := hCtx V lam C tape tr R.roster perm order hHandoffAt
    rw [hRuntime,hJobs]
    exact h
  have hExtra' : extra x = R.horizon := (hExtraAt lam C).trans hHorizon.symm
  have hBounds' : bounds x = tup [unary ambient,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)] := hBoundsAt lam C
  obtain ⟨hState',hFinish',hNext'⟩ := hAt R V x tape tr (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
    hExtra' hBounds' hContextAt
  rw [hMsg] at hState' hFinish' hNext'
  obtain ⟨hNextAt,hFinishAt⟩ := hPair x tape tr
  refine ⟨hState',?_,?_,?_⟩
  · rw [hFinishAt,hFinish']
  · intro before
    rw [hNextAt,if_pos before]
  · intro after hRound
    have ⟨hGates,hReports⟩ := protocolCCZStaticSlots_fit lam C
    rw [hNextAt,if_neg (Nat.not_lt.mpr after),hNext' hRound hGates hReports]

end QSampVerif.TriorthogonalCCZ
