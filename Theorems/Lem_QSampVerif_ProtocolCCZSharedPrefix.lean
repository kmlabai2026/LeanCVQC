import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPair
import Theorems.Lem_QSampVerif_ProtocolCCZDistillationHorizon

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

def protocolThroughCCZRounds (lam : ℕ) (C : TargetCircuit) : ℕ :=
  protocolFourAndGadgetRounds lam C + protocolCCZDistillationRounds lam C

theorem protocolThroughCCZRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolThroughCCZRounds lam C) := by
  obtain ⟨four,hFour,hf⟩ := protocolFourAndGadgetRounds_polytime
  obtain ⟨ccz,hCCZ,hc⟩ := protocolCCZDistillationRounds_polytime
  refine ⟨fun w => four w ++ ccz w,hFour.append hCCZ,?_⟩
  intro lam C
  change four (commonInput lam C) ++ ccz (commonInput lam C) = _
  rw [hf,hc]
  exact (List.replicate_add _ _ true).symm

private theorem protocolThroughCCZSizes_polytime (P : ℕ → TargetCircuit → Prover)
    {bounds : Str → Str} (hBounds : PolyTimeComputable bounds)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (P lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)]) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input (![ (P lam C).n,protocolFourGateSlots lam C,
        protocolFourReportSlots lam C,protocolThroughCCZRounds lam C] : Fin 4 → ℕ) := by
  obtain ⟨count,hCount,hc⟩ := protocolThroughCCZRounds_polytime
  refine ⟨fun w => bounds w ++ selfDelim (count w),hBounds.append (StringTransducers.selfDelim_polytime.comp hCount),?_⟩
  intro lam C
  change bounds (commonInput lam C) ++ selfDelim (count (commonInput lam C)) = _
  rw [hBoundsAt,hc]
  simp [input,tup,List.append_assoc]

/-- Extend the actual preparation and gadget transcript by the public CCZ
horizon. All suffix commands execute on the same original data core and
use the same original clipped transcript and private tape. -/
theorem protocolAppendCCZSharedPrefix {front : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hFront : front.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds next : Str → Str} {finish : Str → Option Str}
    (hBounds : PolyTimeComputable bounds)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hFrontRounds : ∀ lam C, front.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolFourAndGadgetRounds lam C)
    (hNext : PolyTimeComputable next) (hFinish : PolyTimeComputable (fun w => encOpt (finish w))) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover),
      V.IsPPT ∧ IsQPTProver P ∧ V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = front.rounds x+protocolCCZDistillationRounds lam C ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughCCZRounds lam C)) ∧
      ∀ x tape tr,
        let view := V.view x tape tr
        let verdict := front.output (front.view x tape (tr.take (front.rounds x)))
        V.next view = (if tr.length < front.rounds x then front.next (front.view x tape tr)
          else if verdict.isSome then next view else []) ∧
        V.output view = if verdict.isSome then finish view else none := by
  obtain ⟨count,hCount,hc⟩ := protocolCCZDistillationRounds_polytime
  let extra (x : Str) := (count x).length
  have hExtra : PolyTimeComputable (fun x => unary (extra x)) := unaryLength_polytime.comp hCount
  have hExtraAt (lam : ℕ) (C : TargetCircuit) : extra (commonInput lam C) = protocolCCZDistillationRounds lam C := by
    change (count (commonInput lam C)).length = _
    rw [hc]
    exact List.length_replicate
  obtain ⟨V,hV,hMsg,hCoin,hRounds,hAt⟩ := verifierAppendSuffix_polytime hFront hNext hFinish hExtra
  let frontP := fun lam C => (Pprep lam C).appendDisclosure
  have hFrontP : IsQPTProver frontP := Prover.appendDisclosure_qpt Pprep hPrep
  let Q (lam : ℕ) (C : TargetCircuit) := appendSharedPipeline M.toTM2ComputableAux (frontP lam C)
    (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
    (protocolThroughCCZRounds lam C)
  have hQ : IsQPTProver Q := by
    exact appendSharedEvalPipeline_qpt M frontP hFrontP protocolFourGateSlots protocolFourReportSlots
      protocolThroughCCZRounds (protocolThroughCCZSizes_polytime Pprep hBounds hBoundsAt)
  refine ⟨V,Q,hV,hQ,hMsg,hCoin,?_,hAt⟩
  intro lam C x
  have hR : V.rounds x = front.rounds x+protocolCCZDistillationRounds lam C :=
    (hRounds x).trans (congrArg (front.rounds x + ·) (hExtraAt lam C))
  refine ⟨hR,?_,rfl⟩
  let d := sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
  have hData : d.data = (frontP lam C).n := rfl
  have hLen : (Q lam C).steps.length = (frontP lam C).steps.length+protocolThroughCCZRounds lam C :=
    appendSharedPipeline_rounds M.toTM2ComputableAux (frontP lam C) d hData (protocolThroughCCZRounds lam C)
  have hDisc : (frontP lam C).steps.length = (Pprep lam C).steps.length+1 := Prover.appendDisclosure_rounds _
  rw [hLen,hDisc,protocolThroughCCZRounds,hR,hFrontRounds]
  omega

end QSampVerif
