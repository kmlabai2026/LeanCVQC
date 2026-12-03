import Theorems.Lem_QSampVerif_CCZNativeOriginalLayerReplay
import Theorems.Lem_QSampVerif_ProtocolCCZHonestSyndromeTail
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeFresh

set_option autoImplicit false
set_option maxRecDepth 12600
set_option maxHeartbeats 700000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection NativeCCZKeyState
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem encoderPacket_is (node : CCZTreeNode depth) (j : Fin 42) :
    cczEncoderPacket node j = .inr (node,CCZNodeAuxPacket.outer ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j).1
      ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j).2) := rfl

private theorem useInputPacket_is (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 6) :
    node.useInputPacket fixed i r =
      match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r with
      | .inl j => node.childPacket fixed i j
      | .inr j => cczEncoderPacket node (transversalAddress i j) := by
  change (match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r with
    | .inl j => node.childPacket fixed i j
    | .inr j => .inr (node,CCZNodeAuxPacket.outer j i)) = _
  -- The sum chart distinguishes previously retained magic from the encoded outer packets.
  generalize hq : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r = q
  cases q with
  | inl j => rfl
  | inr j =>
    change Sum.inr (node,CCZNodeAuxPacket.outer j i) = cczEncoderPacket node (transversalAddress i j)
    rw [encoderPacket_is]
    change Sum.inr (node,CCZNodeAuxPacket.outer j i) =
      Sum.inr (node,CCZNodeAuxPacket.outer (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2)
    rw [Equiv.symm_apply_apply]

private theorem encoderPacket_ne_relativeAux (node : CCZTreeNode depth)
    (j : Fin 42) (i : Fin 14) (p : TargetCCZAuxPacket) :
    cczEncoderPacket node j ≠ .inr (node,nodeUseAuxAddress i p) := by
  rw [encoderPacket_is]
  intro h
  have he := congrArg Prod.snd (Sum.inr.inj h)
  cases p <;> cases he

private theorem postUseFresh_ne_encoderPacket (node : CCZTreeNode depth) (j : Fin 42) (f : NodePostUseFresh) :
    cczEncoderPacket node j ≠ .inr (node,nodePostUseFreshPacket f) := by
  rw [encoderPacket_is]
  intro h
  have he := congrArg Prod.snd (Sum.inr.inj h)
  rcases f with ⟨r,c⟩ | (⟨r,c⟩ | ⟨g,b⟩) <;> cases he

private theorem interleaveSyndromeKeys_apply (data : RegisterKeys v 42)
    (checks : SyndromeRegisters (Pad (Positions v))) (j : Fin 78) :
    interleaveSyndromeKeys data checks j = match syndromeSites.symm j with
      | .inl c => data (transversalAddress c.2 c.1)
      | .inr (.inl c) => checks.2 c.1 c.2
      | .inr (.inr c) => checks.1 c.1 c.2 := by
  unfold interleaveSyndromeKeys syndromeRegisterBasis
  simp only [Equiv.symm_trans,Equiv.trans_apply,Equiv.arrowCongr_symm,Equiv.arrowCongr_apply,
    Equiv.symm_symm,Equiv.prodCongr_symm,Equiv.prodCongr_apply]
  rcases hj : syndromeSites.symm j with ⟨r,i⟩ | (⟨r,c⟩ | ⟨r,c⟩) <;>
    simp only [Function.comp_apply,hj] <;> rfl

/-- The original literal 154-round node accepts the strict native reports
on its canonical prepared pad bank and installs exactly the three
authenticated magic output pads. Only its actual node/control addresses
and incoming packets are modified. -/
theorem literalNodeReplay_honest {reports nodes : ℕ}
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 14 → Fin 3 → Bool)
    (hOrder : ∀ i g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order i g)
    (raw : Fin 14 → UseBankReports v) (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (child : Fin 14 → RegisterKeys v 3) (decoded : Fin 14 → UseDecodedRecord) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad hDigits seed (node.childPacket fixed i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad hDigits seed (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) hDigits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = fixed u)
    (hMember : ∀ i, fixed node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
    (rawEncoder rawSyndrome rawClifford : Str) (rawH : Fin 11 → Str)
    (syndrome : SyndromeRegisters (Report v)) (hRawSyndrome : 36*(3*7^v) ≤ rawSyndrome.length)
    (hSyndrome : syndromeRawPackets (fun i => rawSyndrome.getD i.val false) = syndrome)
    (decoder : Fin 11 → BellRecord v) (hRawH : ∀ g, 2*(3*7^v) ≤ (rawH g).length)
    (hReport : ∀ g, nativeBellRawPair (pairs := 1) (fun j => (rawH g).getD j.val false) 0 = decoder g)
    (final : RegisterKeys v 42) (scalar : ℂ) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let syndromeKeys := originalNodeSyndromeKeys node fixed split tracks π K child decoded
    let pad (i : Fin 14) (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw i s)))
    (∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw i) (decoded i)) →
    zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) syndrome →
    decoderFramePrefix π (originalNodeDecoderKeys K) decoder
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 = some (final,scalar) →
    ∃ (start : NativeCCZKeyState v) (B : Fin 15 → NativeCCZKeyState v) (S : Fin 14 → Fin 11 → NativeCCZKeyState v)
      (finish : NativeCCZKeyState v),
      P.roundAdvance split tracks node first π orders hDigits ⟨0,by decide⟩ rawEncoder seed = some start ∧
      B 0 = start ∧
      (∀ i, S i 0 = B i.castSucc ∧ S i 10 = B i.succ) ∧
      (∀ (i : Fin 14) (s : Fin 10), P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad i s)
        (S i s.castSucc) = some (S i s.succ)) ∧
      (∀ (i : Fin 14) (s : Fin 10) g, (cczUseControlCut g).val ≤ s.val →
        cczStateMembers first (S i s.castSucc).verifierState node i g = fixed node i g) ∧
      (∀ (i : Fin 14) (s : Fin 10) r, node.useInputPacket (cczStateMembers first (S i s.castSucc).verifierState) i r =
        node.useInputPacket fixed i r) ∧
      ((P.roundAdvance split tracks node first π orders hDigits ⟨141,by decide⟩ rawSyndrome (B 14)).bind
        (P.roundAdvance split tracks node first π orders hDigits ⟨142,by decide⟩ rawClifford)).bind
        (fun t => P.literalDecoderReplayPrefix split tracks node first π orders hDigits rawH t 11) = some finish ∧
      cczStateMembers first finish.verifierState node = fixed node ∧
      (∀ r : Fin 3, P.liveTreePad hDigits finish (node.retainedPacket fixed r) = final (firstCandidateAddress r)) ∧
      (∀ a, (∀ j, cczEncoderPacket node j ≠ a) → (∀ i w, a ≠ originalUseBankPacket node fixed i w) →
        (∀ j, node.decoderInputPacket fixed j ≠ a) → (∀ g, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) →
        P.liveTreePad hDigits finish a = P.liveTreePad hDigits seed a) ∧
      (∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
        finish.controls[a]? = seed.controls[a]?) := by
  intro K syndromeKeys pad hDecode hAccepted hDec
  obtain ⟨start,hStart,hStartCtrl,_,hEnc,hEncAway⟩ := P.roundAdvance_outerEncoder_honest split tracks node first π
    orders hDigits rawEncoder seed hValid.1 (originalNodeOuterKeys K) (fun j => hFresh _)
  have hStartValid : start.Valid ambient nodes :=
    P.roundAdvance_valid split tracks node first π orders hDigits _ _ hValid (by simpa only [hStart,Option.mem_some])
  have hStartIn (i : Fin 14) (r : Fin 6) : P.liveTreePad hDigits start (node.useInputPacket fixed i r) =
      originalNodeUseInput K child i r := by
    rw [useInputPacket_is]
    unfold originalNodeUseInput
    generalize hr : (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r = z
    cases z with
    | inl j =>
      rw [hEncAway _ (fun k h => node.childPacket_ne_fresh fixed i j _ h.symm)]
      exact hChild i j
    | inr j => exact hEnc (transversalAddress i j)
  have hStartFresh (i : Fin 14) (p : TargetCCZAuxPacket) :
      P.liveTreePad hDigits start (.inr (node,nodeUseAuxAddress i p)) =
        P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits := by
    rw [hEncAway _ (fun r => encoderPacket_ne_relativeAux node r i p)]
    exact hFresh _
  have hCtrl' : start.verifierState.controls = seed.verifierState.controls := hStartCtrl
  have hStartEarly (u : CCZTreeNode depth) (hu : (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val) :
      cczStateMembers first start.verifierState u = fixed u := by
    unfold cczStateMembers NativeCCZVerifierState.member
    rw [hCtrl']
    exact hEarlier u hu
  obtain ⟨B,S,hB,hS,hSteps,hSV,hSC,hInputs,hOut,hFixed,hOutside,hUnchanged⟩ :=
    P.literalUseLayerReplay_honest node fixed first hNode hDigits split tracks π orders order hOrder raw hCount
      (originalNodeUseInput K child) decoded start hStartValid hStartIn hStartFresh
      (fun i g => by rw [hStartCtrl,hCells]) hStartEarly hMember hDecode
  have hFrame (f : NodePostUseFresh) : P.liveTreePad hDigits (B 14) (.inr (node,nodePostUseFreshPacket f)) =
      K (nodePostUseFreshPacket f) := by
    rw [hOutside _ (fun i w => by
      rw [originalUseBankPacket_eq]
      exact (useBankPacket_ne_postUseFresh node fixed i _ f).symm),
      hEncAway _ (fun j => postUseFresh_ne_encoderPacket node j f)]
    exact hFresh _
  have hSy (j : Fin 78) : P.liveTreePad hDigits (B 14) (node.syndromePacket (cczStateMembers first (B 14).verifierState) j) =
      syndromeKeys j := by
    change P.liveTreePad hDigits (B 14) (.inr (node, match syndromeSites.symm j with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (cczStateMembers first (B 14).verifierState node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)) = _
    rw [hFixed]
    unfold syndromeKeys originalNodeSyndromeKeys
    rw [interleaveSyndromeKeys_apply]
    rcases syndromeSites.symm j with ⟨r,i⟩ | (⟨r,c⟩ | ⟨r,c⟩)
    · simp only [transversalAddress,Equiv.symm_apply_apply]
      exact hOut i r
    · exact hFrame (.inl (r,c))
    · exact hFrame (.inr (.inl (r,c)))
  have hH (g : Fin 11) (b : Fin 2) : P.liveTreePad hDigits (B 14) (.inr (node,CCZNodeAuxPacket.decoderH g b)) =
      if b = 0 then (originalNodeDecoderKeys K g).1 else (originalNodeDecoderKeys K g).2 := by
    rw [show P.liveTreePad hDigits (B 14) (.inr (node,CCZNodeAuxPacket.decoderH g b)) = K (CCZNodeAuxPacket.decoderH g b)
      from hFrame (.inr (.inr (g,b)))]
    fin_cases b <;> rfl
  have hEndValid : (B 14).Valid ambient nodes := (show S 13 10 = B 14 from (hS 13).2) ▸ hSV 13 10
  obtain ⟨finish,hFinish,hFinishCtrl,_,hKeys,hEndAway⟩ := P.literalSyndromeTail_honest split tracks node first π orders
    hDigits rawSyndrome rawClifford rawH (B 14) hEndValid.1 syndromeKeys syndrome hRawSyndrome hSyndrome hAccepted
    hSy (originalNodeDecoderKeys K) decoder hRawH hReport hH final scalar hDec
  have hFinishEq : cczStateMembers first finish.verifierState node = fixed node := by
    unfold cczStateMembers NativeCCZVerifierState.member
    rw [show finish.verifierState.controls = (B 14).verifierState.controls from hFinishCtrl]
    exact hFixed
  refine ⟨start,B,S,finish,hStart,hB,hS,hSteps,?_,fun i s => hInputs i s.castSucc,hFinish,hFinishEq,?_,?_,?_⟩
  · intro i s g hg
    have ht : ((![1,5,7] : Fin 3 → Fin 10) g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
    have he := hSC i s.castSucc g (ht.trans_le hg)
    change (((S i s.castSucc).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]?).getD []).getD 1 false =
      fixed node i g
    rw [he]
    rfl
  · intro r
    have h := hKeys (firstCandidateAddress r)
    rw [CCZTreeNode.decoderWorkingPackets_terminal,CCZTreeNode.retainedPacket,hFinishEq] at h
    exact h
  · intro a hx hUse hSyn hDec
    refine (hEndAway a ?_ hDec).trans ((hOutside a hUse).trans (hEncAway a hx))
    intro j
    change node.decoderInputPacket (cczStateMembers first (B 14).verifierState) j ≠ _
    let z := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    have hc := node.decoderInputPacket_at (cczStateMembers first (B 14).verifierState) z.2 z.1
    have hf := node.decoderInputPacket_at fixed z.2 z.1
    have hz : transversalAddress z.2 z.1 = j := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).apply_symm_apply j
    rw [hz] at hc hf
    rw [hc]
    have he : (node.syndromePacket (cczStateMembers first (B 14).verifierState)) (syndromeDataSite z.1 z.2) =
        node.syndromePacket fixed (syndromeDataSite z.1 z.2) := by
      change Sum.inr (node,(match syndromeSites.symm (syndromeDataSite z.1 z.2) with
        | .inl (r,i) => CCZNodeAuxPacket.useOutput (cczStateMembers first (B 14).verifierState node i) i r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)) = _
      change _ = Sum.inr (node,(match syndromeSites.symm (syndromeDataSite z.1 z.2) with
        | .inl (r,i) => CCZNodeAuxPacket.useOutput (fixed node i) i r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c))
      rw [hFixed]
    rw [he,← hf]
    exact hSyn j
  · intro a ha
    rw [hFinishCtrl,hUnchanged a ha,hStartCtrl]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
