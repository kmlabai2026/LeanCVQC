import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_ProtocolCCZSharedPrefix

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

private theorem protocolThroughTargetSizes_polytime (P : ℕ → TargetCircuit → Prover)
    {bounds : Str → Str} (hBounds : PolyTimeComputable bounds)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (P lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input (![ (P lam C).n,protocolFourGateSlots lam C,
        protocolFourReportSlots lam C,protocolThroughTargetRounds lam C] : Fin 4 → ℕ) := by
  obtain ⟨count,hCount,hc⟩ := protocolThroughTargetRounds_polytime
  refine ⟨fun w => bounds w ++ selfDelim (count w),hBounds.append (StringTransducers.selfDelim_polytime.comp hCount),?_⟩
  intro lam C
  change bounds (commonInput lam C) ++ selfDelim (count (commonInput lam C)) = _
  rw [hBoundsAt,hc]
  simp [input,tup,List.append_assoc]

/-- Append Section 11 to the accepted Section 10 pair. The shared Eval
interpreter uses the original persistent data core, and the verifier
uses the same private tape and clipped transcript as the accepted prior. -/
theorem protocolAppendTargetRuntimePair {prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hPrefix : prior.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds next : Str → Str} {finish : Str → Option Str} (hBounds : PolyTimeComputable bounds)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hPrefixRounds : ∀ lam C, prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C)
    (hNext : PolyTimeComputable next) (hFinish : PolyTimeComputable (fun w => encOpt (finish w))) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover),
      V.IsPPT ∧ IsQPTProver P ∧ V.msgBound = prior.msgBound ∧ V.coinLen = prior.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = prior.rounds x+(targetReadRounds lam C).length ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let accepted := (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome
        V.next view = (if tr.length < prior.rounds x then prior.next (prior.view x tape tr)
          else if accepted then next view else []) ∧
        V.output view = if accepted then finish view else none := by
  obtain ⟨count,hCount,hc⟩ := targetReadRoundCount_polytime
  let extra (x : Str) := (count x).length
  have hExtra : PolyTimeComputable (fun x => unary (extra x)) := unaryLength_polytime.comp hCount
  have hExtraAt (lam : ℕ) (C : TargetCircuit) : extra (commonInput lam C) = (targetReadRounds lam C).length := by
    change (count (commonInput lam C)).length = _
    rw [hc]
    exact List.length_replicate
  obtain ⟨V,hV,hMsg,hCoin,hRounds,hAt⟩ := verifierAppendSuffix_polytime hPrefix hNext hFinish hExtra
  let initial (lam : ℕ) (C : TargetCircuit) := (Pprep lam C).appendDisclosure
  have hInitial : IsQPTProver initial := Prover.appendDisclosure_qpt Pprep hPrep
  let Q (lam : ℕ) (C : TargetCircuit) := appendSharedPipeline M.toTM2ComputableAux (initial lam C)
    (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
    (protocolThroughTargetRounds lam C)
  have hQ : IsQPTProver Q := by
    exact appendSharedEvalPipeline_qpt M initial hInitial protocolFourGateSlots protocolFourReportSlots
      protocolThroughTargetRounds (protocolThroughTargetSizes_polytime Pprep hBounds hBoundsAt)
  refine ⟨V,Q,hV,hQ,hMsg,hCoin,?_,hAt⟩
  intro lam C x
  have hR : V.rounds x = prior.rounds x+(targetReadRounds lam C).length :=
    (hRounds x).trans (congrArg (prior.rounds x + ·) (hExtraAt lam C))
  refine ⟨hR,?_,rfl⟩
  let d := sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
  have hData : d.data = (initial lam C).n := rfl
  have hLen : (Q lam C).steps.length = (initial lam C).steps.length+protocolThroughTargetRounds lam C :=
    appendSharedPipeline_rounds M.toTM2ComputableAux (initial lam C) d hData (protocolThroughTargetRounds lam C)
  have hDisc : (initial lam C).steps.length = (Pprep lam C).steps.length+1 := Prover.appendDisclosure_rounds _
  rw [hLen,hDisc,protocolThroughTargetRounds,hR,hPrefixRounds]
  omega

end QSampVerif
