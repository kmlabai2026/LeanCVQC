import Theorems.Lem_QSampVerif_CCZNativeOriginalStaticReadout

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3750000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeEvalProgram
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem alignedSharedRecord {ambient gates reports : ℕ} (E F : EvalCircuit) (h : E = F)
    (e : E.N ≤ ambient) (f : F.N ≤ ambient) (he : E.circ.flatten.length ≤ gates) (hf : F.circ.flatten.length ≤ gates)
    (x y : Qubits reports) (hxy : x = y) :
    (⟨E,e,he,x⟩ : SharedEvalRecord ambient gates reports) = ⟨F,f,hf,y⟩ := by subst F; subst y; rfl

private theorem nativeUseLocal_eq_projectNodeUse (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) (ψ : QState ambient) :
    nativeLocalUseProjected split tracks (member node i) i (raw i) s (P.useBankPlace node member i) ψ =
      P.projectNodeUse node member split tracks raw i s ψ := by
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let F := nativeLocalUseEval split tracks (member node i) i s (P.useBankPlace node member i)
  let hE := P.roundEval_wires split tracks node member (useNodeRound i s)
  have hF : F.N = ambient := rfl
  have he : E = F := P.roundEval_use_eq_local node member split tracks i s
  have hC : (EvalCircuit.restrictWires E hE).1 = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr hE hF he)
  funext x
  let count := (cczUseReadWord s).length*(3*7^v)
  have hReport := EvalCircuit.evalReport_congr hE hF he count x
  change (if ∀ r, nativeRawPacket (evalReport F count x) r = raw i s r then
    runLayered F.circ ψ x else 0) =
    if ∀ r, nativeRawPacket (evalReport E count (hE.symm ▸ x)) r = raw i s r then
      runLayered (EvalCircuit.restrictWires E hE).1 ψ x else 0
  rw [hReport,hC]
  rfl

/-- Exact original-node padded transcript word for all 154 commands.
The two Clifford-only cuts contribute the all-false public reply. -/
def originalNodePaddedReply {reports : ℕ} (useRaw : Fin 14 → UseBankReports v)
    (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (k : Fin cczDistillationNodeRounds) : Qubits reports :=
  match cczDistillationRoundAt k with
  | .outerEncoder | .outerDecoder => 0
  | .use i s => paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (useRaw i s))
  | .syndrome => paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm syndrome)
  | .decoderH g => paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (bell g))

private def decoderReadRound (g : Fin 11) : Fin cczDistillationNodeRounds :=
  ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩

private theorem nodeRoundSchedule :
    List.finRange cczDistillationNodeRounds =
      [⟨0,by decide⟩] ++ (List.finRange 14).flatMap (fun i => (List.finRange 10).map (useNodeRound i)) ++
        [⟨141,by decide⟩,⟨142,by decide⟩] ++ (List.finRange 11).map decoderReadRound := by decide

private theorem nodeSyndromePlace_of_members (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (h : a node = b node) : P.syndromePlace node a = P.syndromePlace node b := by
  apply Function.Embedding.ext
  rintro ⟨r,t⟩
  change P.place (node.syndromePacket a r,t) = P.place (node.syndromePacket b r,t)
  change P.place (.inr (node,match syndromeSites.symm r with
    | .inl (s,i) => CCZNodeAuxPacket.useOutput (a node i) i s
    | .inr (.inl (s,c)) => CCZNodeAuxPacket.checkX s c
    | .inr (.inr (s,c)) => CCZNodeAuxPacket.checkZ s c),t) = _
  rw [h]
  rfl

private theorem nodeDecoderPlace_of_members (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (h : a node = b node) : P.outerDecoderPlace node a = P.outerDecoderPlace node b := by
  apply Function.Embedding.ext
  rintro ⟨r,t⟩
  let s := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm r
  have hr : transversalAddress s.2 s.1 = r := Equiv.apply_symm_apply _ _
  change P.place (node.decoderInputPacket a r,t) = P.place (node.decoderInputPacket b r,t)
  rw [← hr,node.decoderInputPacket_at,node.decoderInputPacket_at]
  exact congrArg (fun place : Fin 78 × Fin (3*7^v) ↪ Fin ambient => place (syndromeDataSite s.1 s.2,t))
    (P.nodeSyndromePlace_of_members node a b h)

private theorem nodeBellPlace_of_members (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (h : a node = b node) (g : Fin 11) : P.decoderBellPlace node a g = P.decoderBellPlace node b g := by
  apply Function.Embedding.ext
  rintro ⟨r,t⟩
  change P.place (.inr (node,(cczDecoderBellPacketChoice g r).selected (a node)),t) =
    P.place (.inr (node,(cczDecoderBellPacketChoice g r).selected (b node)),t)
  rw [h]

/-- The entire literal padded 154-command sequence has exactly the
physical amplitudes of the original strict placed-node branch. -/
theorem originalNodeSharedPath {gates reports : ℕ} (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth)
    (actual : Fin cczDistillationNodeRounds → CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (useRaw : Fin 14 → UseBankReports v) (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hGates : ∀ k, (P.roundEval split tracks node (actual k) k).circ.flatten.length ≤ gates)
    (hInputs : ∀ (i : Fin 14) (s : Fin 10) r,
      node.useInputPacket (actual (useNodeRound i s)) i r = node.useInputPacket fixed i r)
    (hKnown : ∀ (i : Fin 14) (s : Fin 10) g, (cczUseControlCut g).val ≤ s.val →
      actual (useNodeRound i s) node i g = fixed node i g)
    (hStatic : ∀ (k : Fin cczDistillationNodeRounds), 141 ≤ k.val → actual k node = fixed node)
    (ψ : QState ambient) :
    let record (k : Fin cczDistillationNodeRounds) : SharedEvalRecord ambient gates reports :=
      let E := P.roundEval split tracks node (actual k) k
      let hWidth : E.N = ambient := P.roundEval_wires split tracks node (actual k) k
      ⟨E,hWidth.le,hGates k,originalNodePaddedReply useRaw syndrome bell hUse hSyndrome hBell k⟩
    ((List.finRange cczDistillationNodeRounds).map record).foldl sharedEvalCoreStep ψ =
      P.projectPlacedNode node fixed split tracks useRaw syndrome bell ψ := by
  intro record
  let k0 : Fin cczDistillationNodeRounds := ⟨0,by decide⟩
  let kS : Fin cczDistillationNodeRounds := ⟨141,by decide⟩
  let kD : Fin cczDistillationNodeRounds := ⟨142,by decide⟩
  let E0 := nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)
  let ES := nativeSyndromeEval (P.syndromePlace node fixed)
  let ED := nativeOuterDecoderEval (P.outerDecoderPlace node fixed)
  have h0 : P.roundEval split tracks node (actual k0) k0 = E0 := rfl
  have hs : P.roundEval split tracks node (actual kS) kS = ES := by
    change nativeSyndromeEval (P.syndromePlace node (actual kS)) = _
    rw [P.nodeSyndromePlace_of_members node (actual kS) fixed (hStatic kS (by decide))]
  have hd : P.roundEval split tracks node (actual kD) kD = ED := by
    change nativeOuterDecoderEval (P.outerDecoderPlace node (actual kD)) = _
    rw [P.nodeDecoderPlace_of_members node (actual kD) fixed (hStatic kD (by decide))]
  have hb (g : Fin 11) : P.roundEval split tracks node (actual (decoderReadRound g)) (decoderReadRound g) =
      nativeBellReadEval (pairs := 1) (P.decoderBellPlace node fixed g) := by
    have hRound : cczDistillationRoundAt (decoderReadRound g) = .decoderH g := cczDistillationRoundAt_hadamard g
    rw [roundEval,hRound]
    change nativeBellReadEval (pairs := 1) (P.decoderBellPlace node (actual (decoderReadRound g)) g) = _
    rw [P.nodeBellPlace_of_members node (actual (decoderReadRound g)) fixed (hStatic (decoderReadRound g) (by
      change 141 ≤ 143+g.val
      omega))]
  have hRec0 (χ : QState ambient) : sharedEvalCoreStep χ (record k0) = @runLayered ambient E0.circ χ := by
    have fit : E0.circ.flatten.length ≤ gates := h0 ▸ hGates k0
    have hEq : record k0 = ⟨E0,le_rfl,fit,0⟩ := alignedSharedRecord _ _ h0 _ _ _ _ _ _ rfl
    rw [hEq]
    funext x
    have hr : evalReport E0 reports x = 0 := rfl
    exact (sharedEvalCoreStep_fullWidth E0 fit (0 : Qubits reports) χ x).trans (if_pos hr)
  have hRecD (χ : QState ambient) : sharedEvalCoreStep χ (record kD) = @runLayered ambient ED.circ χ := by
    have fit : ED.circ.flatten.length ≤ gates := hd ▸ hGates kD
    have hEq : record kD = ⟨ED,le_rfl,fit,0⟩ := alignedSharedRecord _ _ hd _ _ _ _ _ _ rfl
    rw [hEq]
    funext x
    have hr : evalReport ED reports x = 0 := rfl
    exact (sharedEvalCoreStep_fullWidth ED fit (0 : Qubits reports) χ x).trans (if_pos hr)
  have hRecS (χ : QState ambient) : sharedEvalCoreStep χ (record kS) = P.syndromeDecoderBranch node fixed syndrome χ := by
    have fit : ES.circ.flatten.length ≤ gates := hs ▸ hGates kS
    have hEq : record kS = ⟨ES,le_rfl,fit,paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm syndrome)⟩ :=
      alignedSharedRecord _ _ hs _ _ _ _ _ _ rfl
    rw [hEq]
    exact P.syndromeSharedReadout node fixed syndrome hSyndrome χ fit
  have hRecB (g : Fin 11) (χ : QState ambient) :
      sharedEvalCoreStep χ (record (decoderReadRound g)) = P.decoderCommandBranch node fixed split tracks bell g χ := by
    let E := nativeBellReadEval (pairs := 1) (P.decoderBellPlace node fixed g)
    have he : P.roundEval split tracks node (actual (decoderReadRound g)) (decoderReadRound g) = E := hb g
    have fit : E.circ.flatten.length ≤ gates := Eq.mp (congrArg (fun e : EvalCircuit => e.circ.flatten.length ≤ gates) he)
      (hGates (decoderReadRound g))
    have hRep : originalNodePaddedReply useRaw syndrome bell hUse hSyndrome hBell (decoderReadRound g) =
        paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (bell g)) := by
      unfold originalNodePaddedReply
      rw [show cczDistillationRoundAt (decoderReadRound g) = .decoderH g from cczDistillationRoundAt_hadamard g]
    have hEq : record (decoderReadRound g) = ⟨E,le_rfl,fit,_⟩ :=
      alignedSharedRecord _ _ (hb g) _ _ _ _ _ _ hRep
    rw [hEq,P.decoderCommandBranch_eq]
    exact P.decoderHSharedReadout node fixed bell g hBell χ fit
  have hRecUse (i : Fin 14) (s : Fin 10) (χ : QState ambient) :
      sharedEvalCoreStep χ (record (useNodeRound i s)) = P.projectNodeUse node fixed split tracks useRaw i s χ := by
    have he : originalNodePaddedReply useRaw syndrome bell hUse hSyndrome hBell (useNodeRound i s) =
        paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (useRaw i s)) := by
      unfold originalNodePaddedReply
      rw [show cczDistillationRoundAt (useNodeRound i s) = .use i s from cczDistillationRoundAt_use i s]
    let k := useNodeRound i s
    let E := P.roundEval split tracks node (actual k) k
    have hWidth : E.N = ambient := P.roundEval_wires split tracks node (actual k) k
    have hEq : record k =
      ⟨E,hWidth.le,hGates k,paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (useRaw i s))⟩ :=
      alignedSharedRecord E E rfl hWidth.le hWidth.le (hGates k) (hGates k) _ _ he
    change sharedEvalCoreStep χ (record k) = _
    rw [hEq]
    exact (P.useRoundSharedReadout node (actual (useNodeRound i s)) fixed split tracks i s (hInputs i s) (hKnown i s)
      (useRaw i) (hUse s) χ (hGates (useNodeRound i s))).trans (P.nativeUseLocal_eq_projectNodeUse node fixed split tracks useRaw i s χ)
  have listToFin {m : ℕ} (A : Fin m → SharedEvalRecord ambient gates reports)
      (f : Fin m → QState ambient → QState ambient)
      (he : ∀ i χ, sharedEvalCoreStep χ (A i) = f i χ) (χ : QState ambient) (j : Fin (m+1)) :
      (((List.finRange m).map A).take j.val).foldl sharedEvalCoreStep χ =
        Fin.induction χ f j := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hj : j.val < ((List.finRange m).map A).length := by simp only [List.length_map,List.length_finRange]; exact j.isLt
      have ha : ((List.finRange m).map A)[j.val] = A j := by
        rw [List.getElem_map,List.getElem_finRange]
        rfl
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ,List.take_succ_eq_append_getElem hj,List.foldl_append,ih,ha,List.foldl_cons,List.foldl_nil,
        Fin.induction_succ,he]
  have hUseFold (χ : QState ambient) :
      (((List.finRange 14).flatMap (fun i => (List.finRange 10).map (useNodeRound i))).map record).foldl sharedEvalCoreStep χ =
        P.projectNodeUseLayer node fixed split tracks useRaw χ := by
    rw [List.map_flatMap,List.foldl_flatMap]
    unfold projectNodeUseLayer
    congr 1
    funext y i
    have h := listToFin (fun s => record (useNodeRound i s)) (P.projectNodeUse node fixed split tracks useRaw i) (hRecUse i) y 10
    rw [List.take_of_length_le (by simp only [List.length_map,List.length_finRange]; decide)] at h
    exact h
  have hBFold (χ : QState ambient) :
      (((List.finRange 11).map decoderReadRound).map record).foldl sharedEvalCoreStep χ =
        P.decoderCommandPrefix node fixed split tracks bell χ 11 := by
    have h := listToFin (fun g => record (decoderReadRound g)) (P.decoderCommandBranch node fixed split tracks bell) hRecB χ 11
    rw [List.take_of_length_le (by simp only [List.length_map,List.length_finRange]; decide)] at h
    exact h
  rw [nodeRoundSchedule]
  simp only [List.map_append,List.foldl_append,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
  change (((List.finRange 11).map decoderReadRound).map record).foldl sharedEvalCoreStep
    (sharedEvalCoreStep (sharedEvalCoreStep
      ((((List.finRange 14).flatMap (fun i => (List.finRange 10).map (useNodeRound i))).map record).foldl
          sharedEvalCoreStep (sharedEvalCoreStep ψ (record k0))) (record kS)) (record kD)) = _
  simp only [hRec0,hUseFold,hRecS,hRecD,hBFold]
  rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
