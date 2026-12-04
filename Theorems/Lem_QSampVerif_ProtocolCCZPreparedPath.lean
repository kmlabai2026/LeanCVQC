import Theorems.Lem_QSampVerif_ProtocolCCZLiteralForestTable
import Theorems.Lem_QSampVerif_ProtocolCCZPreparedNodeClock
import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalStatePath
import Theorems.Lem_QSampVerif_NativeSharedCoreTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeProgramEncoding NativeEvalProgram

private theorem evalProgram_eq_of_circuit_eq {ambient gates reports : ℕ} {E F : EvalCircuit}
    (h : E = F) (hE : E.N ≤ ambient) (hF : F.N ≤ ambient) :
    evalProgram ambient gates reports E hE = evalProgram ambient gates reports F hF := by
  subst F
  rfl

/-- The physical records and local state paths of the original
prepared nodes are the command and reply ledger of the real verifier. -/
theorem literalPreparedPath {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (boundary : Fin (R.nodes+1) → NativeCCZKeyState v)
    (nodePath : Fin R.nodes → Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports)
    (hGlue : ∀ i, nodePath i 0 = boundary i.castSucc ∧ nodePath i 154 = boundary i.succ) :
    (∀ (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
      (k : Fin cczDistillationNodeRounds),
      let i := R.literalForestNodeEquiv (j,node)
      let P := B.originalCCZBlock (hJobs.symm.trans (R.rootAt j).jobsEq)
      let s := nodePath i k.castSucc
      let r := record i k
      r.circuit = P.roundEval split tracks node (cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState) k ∧
      P.roundAdvance split tracks node (j.val*cczDistillationNodes depth) R.π R.orders B.keyDigits
        k (List.ofFn r.reply) s = some (nodePath i k.succ)) →
    let flat := (R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm record
    ∃ trace : ℕ → NativeCCZKeyState v, trace 0 = boundary 0 ∧ trace R.horizon = boundary (Fin.last R.nodes) ∧
      ∀ r : Fin R.horizon,
        R.advance split tracks r.val (List.ofFn (flat r).reply) (trace r.val) = some (trace (r.val+1)) ∧
        R.command split tracks r.val gates reports r.isLt (trace r.val) =
          evalProgram ambient gates reports (flat r).circuit (flat r).dataFits := by
  intro hLocal flat
  have hFlat (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      flat (finProdFinEquiv (i,k)) = record i k :=
    congrFun (congrFun ((R.literalNodeReplyTable _).apply_symm_apply record) i) k
  have hClock (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      let r : Fin R.horizon := finProdFinEquiv (i,k)
      R.advance split tracks r.val (List.ofFn (flat r).reply) (nodePath i k.castSucc) = some (nodePath i k.succ) ∧
      R.command split tracks r.val gates reports r.isLt (nodePath i k.castSucc) =
        evalProgram ambient gates reports (flat r).circuit (flat r).dataFits := by
    obtain ⟨⟨j,node⟩,rfl⟩ := R.literalForestNodeEquiv.surjective i
    let i := R.literalForestNodeEquiv (j,node)
    intro r
    have hAt := hLocal j node k
    have hNative := R.literalPreparedNodeRound B hJobs hRoster split tracks j node k
      (List.ofFn (record i k).reply) (nodePath i k.castSucc) B.keyDigits
    have hReply : flat r = record i k := hFlat i k
    constructor
    · rw [hReply]
      exact hNative.1.trans hAt.2
    · rw [hReply]
      exact (hNative.2 gates reports).trans (evalProgram_eq_of_circuit_eq hAt.1.symm _ _)
  obtain ⟨trace,hStart,hEnd,hState,hSteps⟩ := R.literalChronologicalStatePath split tracks (fun r => (flat r).reply)
    boundary nodePath hGlue (fun i k => (hClock i k).1)
  refine ⟨trace,hStart,hEnd,fun r => ⟨hSteps r,?_⟩⟩
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon).surjective r
  rw [hState i k]
  exact (hClock i k).2

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
