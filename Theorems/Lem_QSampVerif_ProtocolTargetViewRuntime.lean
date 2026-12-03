import Theorems.Lem_QSampVerif_ProtocolTargetRuntimePair
import Theorems.Lem_QSampVerif_ProtocolTargetViewCallbacks

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

/-- Assemble the native Section 11 pair from the accepted Section 10
prefix and its actual state callback. The target callbacks use the
original view and retained CCZ state, with no fresh private tape. -/
theorem protocolAppendTargetViewRuntime {prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hPrefix : prior.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds retained replay hadamard ccz terminal output : Str → Str}
    (hBounds : PolyTimeComputable bounds) (hRetained : PolyTimeComputable retained)
    (hReplay : PolyTimeComputable replay) (hHadamard : PolyTimeComputable hadamard)
    (hCCZ : PolyTimeComputable ccz) (hTerminal : PolyTimeComputable terminal) (hOutput : PolyTimeComputable output)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hPrefixRounds : ∀ lam C, prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover),
      V.IsPPT ∧ IsQPTProver P ∧ V.msgBound = prior.msgBound ∧ V.coinLen = prior.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = prior.rounds x+(targetReadRounds lam C).length ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      ∀ lam C tape tr,
        let x := commonInput lam C
        let view := V.view x tape tr
        let live := targetVerifierOption (replay (tup [view,retained view]))
        let accepted := (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome
        V.output view = (if accepted then live.bind (fun s => targetVerifierOption (output (tup [view,s]))) else none) ∧
        (tr.length < prior.rounds x → V.next view = prior.next (prior.view x tape tr)) ∧
        ∀ (i : Fin (targetReadRounds lam C).length), prior.rounds x+i.val = tr.length →
          V.next view = if accepted then (live.map fun s =>
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[i] (tup [view,s])).getD [] else [] := by
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  let live (w : Str) := targetVerifierOption (replay (tup [w,retained w]))
  have hLive : PolyTimeComputable (fun w => encOpt (live w)) :=
    targetVerifierOption_polytime.comp (hReplay.comp (hIdentity.tup2 hRetained))
  let decoded (view state : Str) := targetVerifierOption (output (tup [view,state]))
  let finish (w : Str) := (live w).bind (decoded w)
  have hFinish : PolyTimeComputable (fun w => encOpt (finish w)) :=
    targetFinishFromView_polytime hLive ⟨_,targetVerifierOption_polytime.comp hOutput,fun _ _ => rfl⟩
  obtain ⟨next,hNext,hN⟩ := targetNextFromView_polytime (start := prior.rounds) hPrefix.2.2.1 hLive hHadamard hCCZ hTerminal
  obtain ⟨V,P,hV,hP,hMsg,hCoin,hRounds,hAt⟩ := protocolAppendTargetRuntimePair Pprep hPrefix hPrep M hBounds
    hBoundsAt hPrefixRounds hNext hFinish
  refine ⟨V,P,hV,hP,hMsg,hCoin,hRounds,?_⟩
  intro lam C tape tr x view active accepted
  obtain ⟨hNextAt,hFinishAt⟩ := hAt x tape tr
  refine ⟨hFinishAt,?_,?_⟩
  · intro hBefore
    rw [hNextAt,if_pos hBefore]
  · intro i hIndex
    have hAfter : prior.rounds x ≤ tr.length := by omega
    have hIndex' : i.val = tr.length-prior.rounds x := by omega
    rw [hNextAt,if_neg (Nat.not_lt_of_ge hAfter),hN V lam C tape tr i hIndex']

end QSampVerif
