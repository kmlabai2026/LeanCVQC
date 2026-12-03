import Theorems.Lem_QSampVerif_CCZNativeLocalUseBank
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSharedReadout

set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeEvalProgram

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The read chart is determined by the incoming addresses and public
member choices available at this cut. It agrees with the complete chart
for this strict branch, even before the later choices are recorded. -/
theorem useRoundEval_agrees (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (hInputs : ∀ r, node.useInputPacket a i r = node.useInputPacket b i r)
    (hMembers : ∀ g, (cczUseControlCut g).val ≤ s.val → a node i g = b node i g) :
    P.roundEval split tracks node a (useNodeRound i s) =
      P.roundEval split tracks node b (useNodeRound i s) := by
  have hRound : cczDistillationRoundAt (useNodeRound i s) = .use i s := cczDistillationRoundAt_use i s
  rw [roundEval,roundEval,hRound]
  apply congrArg (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s))
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change P.place (node.readRole a split tracks i s r,j) = P.place (node.readRole b split tracks i s r,j)
  have hRole := cczUseReadRole_agrees split tracks (a node) (b node) i s hMembers r
  have ha (p : CCZResolvedUsePacket) : node.resolveUseAddress a i p = node.resolveUseAddress b i p := by
    cases p with
    | inl j => exact hInputs j
    | inr _ => rfl
  change P.place (node.resolveUseAddress a i (resolveUsePacket (a node) (cczUseReadRole split tracks i s r)),j) =
    P.place (node.resolveUseAddress b i (resolveUsePacket (b node) (cczUseReadRole split tracks i s r)),j)
  rw [ha,hRole]

private theorem sharedRecord_eval_eq {ambient gates reports : ℕ} (E F : EvalCircuit) (h : E = F)
    (hE : E.N ≤ ambient) (hF : F.N ≤ ambient) (e : E.circ.flatten.length ≤ gates) (f : F.circ.flatten.length ≤ gates)
    (x : Qubits reports) :
    (⟨E,hE,e,x⟩ : SharedEvalRecord ambient gates reports) = ⟨F,hF,f,x⟩ := by
  subst F
  rfl

/-- A padded original node reply applies the exact native projector to
the entire original core, with all untouched packets as spectators. -/
theorem useRoundSharedReadout {gates reports : ℕ} (node : CCZTreeNode depth)
    (actual fixed : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (hInputs : ∀ r, node.useInputPacket actual i r = node.useInputPacket fixed i r)
    (hMembers : ∀ g, (cczUseControlCut g).val ≤ s.val → actual node i g = fixed node i g)
    (raw : UseBankReports v) (hCount : (cczUseReadWord s).length*(3*7^v) ≤ reports) (ψ : QState ambient) :
    let E := P.roundEval split tracks node actual (useNodeRound i s)
    let hWidth : E.N = ambient := P.roundEval_wires split tracks node actual (useNodeRound i s)
    ∀ (hGates : E.circ.flatten.length ≤ gates),
      sharedEvalCoreStep ψ (⟨E,hWidth.le,hGates,paddedOutcome hCount ((nativeRawPacketEquiv v _).symm (raw s))⟩ :
        SharedEvalRecord ambient gates reports) =
          nativeLocalUseProjected split tracks (fixed node i) i raw s (P.useBankPlace node fixed i) ψ := by
  classical
  intro E hWidth hGates
  let place := P.useBankPlace node fixed i
  let F := nativeLocalUseEval split tracks (fixed node i) i s place
  have hEval : E = F :=
    (P.useRoundEval_agrees node actual fixed split tracks i s hInputs hMembers).trans
      (P.roundEval_use_eq_local node fixed split tracks i s)
  let n := (cczUseReadWord s).length*(3*7^v)
  let he := nativeRawPacketEquiv v (cczUseReadWord s).length
  let reply := paddedOutcome hCount (he.symm (raw s))
  have hF : F.N = ambient := rfl
  have hFWidth : F.outW.length = n := (packetCliffordEval_sizes _ _ _).2
  have hFg : F.circ.flatten.length ≤ gates := by rw [← hEval]; exact hGates
  have hRec : (⟨E,hWidth.le,hGates,reply⟩ : SharedEvalRecord ambient gates reports) =
    ⟨F,hF.le,hFg,reply⟩ := sharedRecord_eval_eq E F hEval hWidth.le hF.le hGates hFg reply
  rw [hRec]
  funext x
  trans (if evalReport F reports x = reply then runLayered F.circ ψ x else 0)
  · exact sharedEvalCoreStep_fullWidth F hFg reply ψ x
  rw [evalReport_isPadded F hFWidth hCount x]
  change (if paddedOutcome hCount (evalReport F n x) = paddedOutcome hCount (he.symm (raw s)) then
    runLayered F.circ ψ x else 0) = _
  have hRaw : evalReport F n x = he.symm (raw s) ↔ ∀ r, nativeRawPacket (evalReport F n x) r = raw s r := by
    constructor
    · intro h r
      exact congrFun ((congrArg he h).trans (he.apply_symm_apply (raw s))) r
    · intro h
      apply he.injective
      exact (funext h).trans (he.apply_symm_apply (raw s)).symm
  exact if_congr ((paddedOutcome hCount).injective.eq_iff.trans hRaw) rfl rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
