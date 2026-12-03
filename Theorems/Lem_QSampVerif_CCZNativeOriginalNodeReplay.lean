import Theorems.Lem_QSampVerif_CCZNativeOriginalLayerReplay
import Theorems.Lem_QSampVerif_ProtocolCCZHonestSyndromeTail
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeFresh

set_option autoImplicit false
set_option maxRecDepth 12600
set_option maxHeartbeats 1700000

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

private theorem literalNodeStatePath (seed mid : NativeCCZKeyState v) (B : Fin 15 → NativeCCZKeyState v)
    (S : Fin 14 → Fin 11 → NativeCCZKeyState v) (D : Fin 12 → NativeCCZKeyState v)
    (hGlue : ∀ i, S i 0 = B i.castSucc ∧ S i 10 = B i.succ) :
    ∃ state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v, state 0 = seed ∧
      (∀ i g, state (useNodeRound i g).castSucc = S i g.castSucc ∧ state (useNodeRound i g).succ = S i g.succ) ∧
      state 141 = B 14 ∧ state 142 = mid ∧
      ∀ d : Fin 12, state ⟨143+d.val,by have := d.isLt; change 143+d.val < 155; omega⟩ = D d := by
  let e : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
  let state (j : Fin (cczDistillationNodeRounds+1)) :=
    if j.val = 0 then seed else if h : j.val < 141 then
      let p := e.symm ⟨j.val-1,by omega⟩
      S p.1 p.2.castSucc
    else if j.val = 141 then B 14 else if j.val = 142 then mid
    else D ⟨j.val-143,by have hj := j.isLt; change j.val < 155 at hj; omega⟩
  have hUse (i : Fin 14) (g : Fin 10) : state (useNodeRound i g).castSucc = S i g.castSucc := by
    have h : (e (i,g)).val < 140 := (e (i,g)).isLt
    have hZero : (useNodeRound i g).castSucc.val ≠ 0 := by change 1+(e (i,g)).val ≠ 0; omega
    have hSmall : (useNodeRound i g).castSucc.val < 141 := by change 1+(e (i,g)).val < 141; omega
    unfold state
    rw [if_neg hZero,dif_pos hSmall]
    have hIndex : (⟨(useNodeRound i g).castSucc.val-1,by omega⟩ : Fin 140) = e (i,g) :=
      Fin.ext (by change 1+(e (i,g)).val-1 = (e (i,g)).val; omega)
    rw [hIndex,Equiv.symm_apply_apply]
  have hAfter (i : Fin 14) (g : Fin 10) : state (useNodeRound i g).succ = S i g.succ := by
    by_cases hg : g.val+1 < 10
    · let t : Fin 10 := ⟨g.val+1,hg⟩
      have hAt : (useNodeRound i g).succ = (useNodeRound i t).castSucc := by
        apply Fin.ext
        change 1+(g.val+10*i.val)+1 = 1+(t.val+10*i.val)
        dsimp [t]
        omega
      rw [hAt,hUse]
      exact congrArg (S i) (Fin.ext rfl)
    · have hLast : g.val = 9 := by have := g.isLt; omega
      have hIndex : g.succ = 10 := Fin.ext (by change g.val+1 = 10; omega)
      have hEnd : S i g.succ = B i.succ := (congrArg (S i) hIndex).trans (hGlue i).2
      by_cases hi : i.val+1 < 14
      · let t : Fin 14 := ⟨i.val+1,hi⟩
        have hAt : (useNodeRound i g).succ = (useNodeRound t 0).castSucc := by
          apply Fin.ext
          change 1+(g.val+10*i.val)+1 = 1+(0+10*t.val)
          dsimp [t]
          omega
        rw [hAt,hUse,hEnd]
        exact (hGlue t).1.trans (congrArg B (Fin.ext rfl))
      · have hAt : (useNodeRound i g).succ = 141 := by
          apply Fin.ext
          change 1+(g.val+10*i.val)+1 = 141
          have := i.isLt
          omega
        rw [hAt,hEnd]
        change B 14 = B i.succ
        apply congrArg B
        apply Fin.ext
        change 14 = i.val+1
        have := i.isLt
        omega
  refine ⟨state,rfl,fun i g => ⟨hUse i g,hAfter i g⟩,rfl,rfl,?_⟩
  intro d
  have hVal : 143+d.val < 155 := by have := d.isLt; omega
  unfold state
  rw [if_neg (by change 143+d.val ≠ 0; omega),dif_neg (by change ¬143+d.val < 141; omega),
    if_neg (by change 143+d.val ≠ 141; omega),if_neg (by change 143+d.val ≠ 142; omega)]
  exact congrArg D (Fin.ext (by change 143+d.val-143 = d.val; omega))

private theorem literalNodeRoundCases (k : Fin cczDistillationNodeRounds) :
    k = ⟨0,by decide⟩ ∨ (∃ (i : Fin 14) (g : Fin 10), k = useNodeRound i g) ∨
      k = ⟨141,by decide⟩ ∨ k = ⟨142,by decide⟩ ∨
      ∃ g : Fin 11, k.val = 143+g.val := by
  by_cases hZero : k.val = 0
  · exact Or.inl (Fin.ext hZero)
  by_cases hUse : k.val < 141
  · let e : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
    let a : Fin 140 := ⟨k.val-1,by omega⟩
    let p := e.symm a
    refine Or.inr (Or.inl ⟨p.1,p.2,Fin.ext ?_⟩)
    change k.val = 1+(e (e.symm a)).val
    rw [e.apply_symm_apply]
    change k.val = 1+(k.val-1)
    omega
  by_cases hSyndrome : k.val = 141
  · exact Or.inr (Or.inr (Or.inl (Fin.ext hSyndrome)))
  by_cases hOuter : k.val = 142
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hOuter))))
  have hk : k.val < 154 := k.isLt
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨k.val-143,by omega⟩,?_⟩)))
  change k.val = 143+(k.val-143)
  omega

private theorem literalNodeSteps (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (advance : Fin cczDistillationNodeRounds → Str → NativeCCZKeyState v → Option (NativeCCZKeyState v))
    (rawEncoder rawSyndrome rawClifford : Str) (pad : Fin 14 → Fin 10 → Str) (rawH : Fin 11 → Str)
    (hEncoder : advance ⟨0,by decide⟩ rawEncoder (state 0) = some (state 1))
    (hUse : ∀ i g, advance (useNodeRound i g) (pad i g)
      (state (useNodeRound i g).castSucc) = some (state (useNodeRound i g).succ))
    (hSyndrome : advance ⟨141,by decide⟩ rawSyndrome (state 141) = some (state 142))
    (hClifford : advance ⟨142,by decide⟩ rawClifford (state 142) = some (state 143))
    (hDecoder : ∀ g : Fin 11,
      let k : Fin cczDistillationNodeRounds := ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩
      advance k (rawH g) (state k.castSucc) = some (state k.succ)) :
    ∀ k, let raw := match cczDistillationRoundAt k with
        | .outerEncoder => rawEncoder
        | .use i s => pad i s
        | .syndrome => rawSyndrome
        | .outerDecoder => rawClifford
        | .decoderH g => rawH g
      advance k raw (state k.castSucc) = some (state k.succ) := by
  intro k
  rcases literalNodeRoundCases k with rfl | ⟨i,g,rfl⟩ | rfl | rfl | ⟨g,hg⟩
  · exact hEncoder
  · simp only [show cczDistillationRoundAt (useNodeRound i g) = .use i g from cczDistillationRoundAt_use i g]
    exact hUse i g
  · exact hSyndrome
  · exact hClifford
  · have hk : k = ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩ := Fin.ext hg
    rw [hk]
    simp only [cczDistillationRoundAt_hadamard]
    exact hDecoder g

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
    let rawAt (k : Fin cczDistillationNodeRounds) := match cczDistillationRoundAt k with
      | .outerEncoder => rawEncoder
      | .use i s => pad i s
      | .syndrome => rawSyndrome
      | .outerDecoder => rawClifford
      | .decoderH g => rawH g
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
        finish.controls[a]? = seed.controls[a]?) ∧
      ∃ state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v,
        state 0 = seed ∧ state 154 = finish ∧
        (∀ k, P.roundAdvance split tracks node first π orders hDigits k (rawAt k) (state k.castSucc) = some (state k.succ)) ∧
        (∀ (i : Fin 14) (s : Fin 10) g, (cczUseControlCut g).val ≤ s.val →
          cczStateMembers first (state (useNodeRound i s).castSucc).verifierState node i g = fixed node i g) ∧
        (∀ (i : Fin 14) (s : Fin 10) r, node.useInputPacket
          (cczStateMembers first (state (useNodeRound i s).castSucc).verifierState) i r = node.useInputPacket fixed i r) ∧
        ∀ (k : Fin cczDistillationNodeRounds), 141 ≤ k.val →
          cczStateMembers first (state k.castSucc).verifierState node = fixed node := by
  intro K syndromeKeys pad rawAt hDecode hAccepted hDec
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
  obtain ⟨finish,hFinish,hFinishCtrl,_,hKeys,hEndAway,mid,D,hMid,hReady,hLast,hMidCtrl,hDCtrl,hDStep⟩ :=
    P.literalSyndromeTail_honest split tracks node first π orders
    hDigits rawSyndrome rawClifford rawH (B 14) hEndValid.1 syndromeKeys syndrome hRawSyndrome hSyndrome hAccepted
    hSy (originalNodeDecoderKeys K) decoder hRawH hReport hH final scalar hDec
  have hFinishEq : cczStateMembers first finish.verifierState node = fixed node := by
    unfold cczStateMembers NativeCCZVerifierState.member
    rw [show finish.verifierState.controls = (B 14).verifierState.controls from hFinishCtrl]
    exact hFixed
  have hKnown (i : Fin 14) (s : Fin 10) (g : Fin 3) (hg : (cczUseControlCut g).val ≤ s.val) :
      cczStateMembers first (S i s.castSucc).verifierState node i g = fixed node i g := by
    have ht : ((![1,5,7] : Fin 3 → Fin 10) g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
    have he := hSC i s.castSucc g (ht.trans_le hg)
    change (((S i s.castSucc).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]?).getD []).getD 1 false =
      fixed node i g
    rw [he]
    rfl
  refine ⟨start,B,S,finish,hStart,hB,hS,hSteps,hKnown,fun i s => hInputs i s.castSucc,hFinish,hFinishEq,?_,?_,?_,?_⟩
  · intro r
    have h := hKeys (firstCandidateAddress r)
    rw [CCZTreeNode.decoderWorkingPackets_terminal,CCZTreeNode.retainedPacket,hFinishEq] at h
    exact h
  · intro a hx hUse hSyn hDec
    refine (hEndAway a ?_ hDec).trans ((hOutside a hUse).trans (hEncAway a hx))
    intro j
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
  · obtain ⟨state,hStateZero,hStateUse,hStateSy,hStateCl,hStateBell⟩ := literalNodeStatePath seed mid B S D hS
    have hFinal : state 154 = finish := (hStateBell 11).trans hLast
    refine ⟨state,hStateZero,hFinal,?_,?_,?_,?_⟩
    · refine literalNodeSteps state (P.roundAdvance split tracks node first π orders hDigits)
        rawEncoder rawSyndrome rawClifford pad rawH ?_ ?_ ?_ ?_ ?_
      · have hOne : state 1 = start :=
          ((hStateUse 0 0).1.trans (hS 0).1).trans hB
        rw [hStateZero,hOne]
        exact hStart
      · intro i g
        rw [(hStateUse i g).1,(hStateUse i g).2]
        exact hSteps i g
      · rw [hStateSy,hStateCl]
        exact hMid
      · have hStateReady : state 143 = D 0 := hStateBell 0
        rw [hStateCl,hStateReady]
        exact hReady
      · intro g k
        have hPrevious : state k.castSucc = D g.castSucc := by
          exact hStateBell g.castSucc
        have hNext : state k.succ = D g.succ := by
          rw [show k.succ = ⟨143+g.succ.val,by have := g.succ.isLt; change 143+g.succ.val < 155; omega⟩ from Fin.ext (by
            change 143+g.val+1 = 143+(g.val+1); omega)]
          exact hStateBell g.succ
        rw [hPrevious,hNext]
        exact hDStep g
    · intro i g s hBefore
      rw [(hStateUse i g).1]
      exact hKnown i g s hBefore
    · intro i g r
      rw [(hStateUse i g).1]
      exact hInputs i g.castSucc r
    · intro k hk
      have hControls : (state k.castSucc).controls = (B 14).controls := by
        rcases literalNodeRoundCases k with rfl | ⟨i,g,rfl⟩ | rfl | rfl | ⟨g,hg⟩
        · contradiction
        · have hi : (useNodeRound i g).val < 141 := Nat.add_lt_add_left (finProdFinEquiv (i,g)).isLt 1
          omega
        · exact congrArg NativeCCZKeyState.controls hStateSy
        · exact (congrArg NativeCCZKeyState.controls hStateCl).trans hMidCtrl
        · rw [show k.castSucc = ⟨143+g.castSucc.val,by have := g.castSucc.isLt; change 143+g.castSucc.val < 155; omega⟩ from Fin.ext hg,
            hStateBell]
          exact hDCtrl g.castSucc
      unfold cczStateMembers NativeCCZVerifierState.member
      rw [show (state k.castSucc).verifierState.controls = (B 14).verifierState.controls from hControls]
      exact hFixed

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
