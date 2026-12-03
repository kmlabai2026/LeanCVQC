import Theorems.Lem_QSampVerif_CCZNativeOriginalUseReplay
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterReplay

set_option autoImplicit false
set_option maxRecDepth 12400
set_option maxHeartbeats 5300000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection NativeCCZKeyState
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Original packet addressed by a relative use-bank slot. -/
def originalUseBankPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)
    (p : Fin 6 ⊕ TargetCCZAuxPacket) : CCZTreePacket depth :=
  node.resolveUseAddress member i (nodeUseRelativeRole i p)

theorem originalUseBankPacket_eq (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)
    (p : Fin 6 ⊕ TargetCCZAuxPacket) :
    originalUseBankPacket node member i p = node.useBankPacket member i (targetCCZLocalBank.symm p) := by
  rcases p with r | p
  · rfl
  · cases p <;> rfl

theorem originalUseBankPacket_ne (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    {i j : Fin 14} (h : i ≠ j) (p q : Fin 6 ⊕ TargetCCZAuxPacket) :
    originalUseBankPacket node member i p ≠ originalUseBankPacket node member j q := by
  rw [originalUseBankPacket_eq,originalUseBankPacket_eq]
  intro he
  exact h (congrArg Prod.fst (node.useBankPacket_injective member (a₁ := (i,targetCCZLocalBank.symm p)) (a₂ := (j,targetCCZLocalBank.symm q)) he))

theorem originalUseBankPacket_terminal (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 3) :
    originalUseBankPacket node member i (targetCCZLocalBank (useBankWorkingRole (member node i) 10 r)) =
      .inr (node,CCZNodeAuxPacket.useOutput (member node i) i r) := by
  rw [originalUseBankPacket_eq,Equiv.symm_apply_apply]
  exact node.useWorkingBank_terminal member i r

/-- An original invocation has an exact terminal pad chart for the three
survivors and preserves all original pad and control slots outside its bank. -/
theorem literalUseReplay_terminal {reports nodes : ℕ}
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 3 → Bool)
    (hOrder : ∀ g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order g)
    (raw : UseBankReports v) (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (keys : RegisterKeys v 6) (decoded : UseDecodedRecord) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hInput : ∀ r, P.liveTreePad hDigits seed (node.useInputPacket fixed i r) = keys r)
    (hFresh : ∀ p : TargetCCZAuxPacket, P.liveTreePad hDigits seed (.inr (node,nodeUseAuxAddress i p)) =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits)
    (hCells : ∀ g : Fin 3, seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = fixed u)
    (hMember : fixed node i = orderedNativeUseMembers (useDecodedBit decoded.2.2) order)
    (hDecode : OriginalUseDecoded split tracks π i order (fun p => P.originalPacketPad (.inr (node,p)) hDigits) keys raw decoded) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let c := useDecodedBit decoded.2.2
    let pack := nodeUseOriginalPads tracks (fixed node i) i K keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let cell (g : Fin 3) := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g
    ∃ S : Fin 11 → NativeCCZKeyState v,
      S 0 = seed ∧
      (∀ s : Fin 10, P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad s) (S s.castSucc) =
        some (S s.succ)) ∧
      (∀ j, (S j).Valid ambient nodes) ∧
      (∀ j g, ((![1,5,7] : Fin 3 → Fin 10) g).val < j.val → (S j).controls[cell g]? = some [c g,fixed node i g]) ∧
      (∀ r : Fin 3, P.liveTreePad hDigits (S 10) (.inr (node,CCZNodeAuxPacket.useOutput (fixed node i) i r)) =
        nativeUseBoundaryWorkingKeys split tracks π pack decoded 10 r) ∧
      (∀ j p, (∀ w, p ≠ originalUseBankPacket node fixed i w) → P.liveTreePad hDigits (S j) p = P.liveTreePad hDigits seed p) ∧
      (∀ j a, (∀ g, a ≠ cell g) → (S j).controls[a]? = seed.controls[a]?) := by
  intro K c pack pad cell
  obtain ⟨S,hSeed,hStep,hValid,hWorking,hCtrl,hOutside,hOther⟩ := P.literalUseReplay_honest node fixed i first
    hNode hDigits split tracks π orders order hOrder raw hCount keys decoded seed hValid hInput hFresh hCells hEarlier hDecode
  have hSel : fixed node i = (fun g => xor (c g) (order g)) := hMember
  refine ⟨S,hSeed,hStep,hValid,?_,?_,hOutside,hOther⟩
  · intro j g hj
    rw [hSel]
    exact hCtrl j g hj
  · intro r
    have h := hWorking 10 r
    change P.liveTreePad hDigits (S 10)
      (originalUseBankPacket node fixed i (targetCCZLocalBank (useBankWorkingRole (fun g => xor (c g) (order g)) 10 r))) =
      targetCCZAlignedBoundaryKeys split tracks π decoded
        (originalNativeUseKeys (nodeUseOriginalPads tracks (fun g => xor (c g) (order g)) i K keys)) 10
        (useWire (Fin.ofNat 6 r.val)) at h
    rw [← hSel,originalUseBankPacket_terminal] at h
    exact h

private theorem nativeLayerCell_injective :
    Function.Injective (fun p : ℕ × Fin 14 × Fin 3 =>
      NativeCCZVerifierState.controlIndex p.1 p.2.1 p.2.2) := by
  rintro ⟨a,i,g⟩ ⟨b,j,h⟩ he
  let E : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
  change 42*a+(E (i,g)).val = 42*b+(E (j,h)).val at he
  have hi := (E (i,g)).isLt
  have hj := (E (j,h)).isLt
  have hab : a = b := by omega
  subst b
  exact congrArg (Prod.mk a) (E.injective (Fin.ext (Nat.add_left_cancel he)))

/-- All fourteen original invocations replay in order, producing exactly
the working pads and selections used by the subsequent syndrome. -/
theorem literalUseLayerReplay_honest {reports nodes : ℕ}
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 14 → Fin 3 → Bool)
    (hOrder : ∀ i g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order i g)
    (raw : Fin 14 → UseBankReports v) (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (keys : Fin 14 → RegisterKeys v 6) (decoded : Fin 14 → UseDecodedRecord) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hInput : ∀ i r, P.liveTreePad hDigits seed (node.useInputPacket fixed i r) = keys i r)
    (hFresh : ∀ i (p : TargetCCZAuxPacket), P.liveTreePad hDigits seed (.inr (node,nodeUseAuxAddress i p)) =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = fixed u)
    (hMember : ∀ i, fixed node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
    (hDecode : ∀ i, OriginalUseDecoded split tracks π i (order i) (fun p => P.originalPacketPad (.inr (node,p)) hDigits)
      (keys i) (raw i) (decoded i)) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let pad (i : Fin 14) (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw i s)))
    let cell (i : Fin 14) (g : Fin 3) := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g
    let out (i : Fin 14) (r : Fin 3) := nativeUseBoundaryWorkingKeys split tracks π
      (nodeUseOriginalPads tracks (fixed node i) i K (keys i)) (decoded i) 10 r
    ∃ (B : Fin 15 → NativeCCZKeyState v) (S : Fin 14 → Fin 11 → NativeCCZKeyState v),
      B 0 = seed ∧
      (∀ i, S i 0 = B i.castSucc ∧ S i 10 = B i.succ) ∧
      (∀ (i : Fin 14) (s : Fin 10), P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad i s)
        (S i s.castSucc) = some (S i s.succ)) ∧
      (∀ i s, (S i s).Valid ambient nodes) ∧
      (∀ (i : Fin 14) (s : Fin 11) g, ((![1,5,7] : Fin 3 → Fin 10) g).val < s.val →
        (S i s).controls[cell i g]? = some [useDecodedBit (decoded i).2.2 g,fixed node i g]) ∧
      (∀ (i : Fin 14) (s : Fin 11) r, node.useInputPacket (cczStateMembers first (S i s).verifierState) i r =
        node.useInputPacket fixed i r) ∧
      (∀ i r, P.liveTreePad hDigits (B 14) (.inr (node,CCZNodeAuxPacket.useOutput (fixed node i) i r)) = out i r) ∧
      cczStateMembers first (B 14).verifierState node = fixed node ∧
      (∀ p, (∀ i w, p ≠ originalUseBankPacket node fixed i w) → P.liveTreePad hDigits (B 14) p = P.liveTreePad hDigits seed p) ∧
      (∀ a, (∀ i g, a ≠ cell i g) → (B 14).controls[a]? = seed.controls[a]?) := by
  intro K pad cell out
  let set (j : Fin 15) (p : CCZTreePacket depth) :=
    ∀ (i : Fin 14), i.val < j.val → ∀ w, p ≠ originalUseBankPacket node fixed i w
  let aside (j : Fin 15) (a : ℕ) := ∀ (i : Fin 14), i.val < j.val → ∀ g, a ≠ cell i g
  let completed (q : NativeCCZKeyState v) (i : Fin 14) := ∀ g : Fin 3,
    q.controls[cell i g]? = some [useDecodedBit (decoded i).2.2 g,fixed node i g]
  let Good (j : Fin 15) (q : NativeCCZKeyState v) :=
    q.Valid ambient nodes ∧ (∀ p, set j p → P.liveTreePad hDigits q p = P.liveTreePad hDigits seed p) ∧
      (∀ a, aside j a → q.controls[a]? = seed.controls[a]?) ∧
      ∀ i : Fin 14, i.val < j.val → completed q i ∧
        ∀ r, P.liveTreePad hDigits q (.inr (node,CCZNodeAuxPacket.useOutput (fixed node i) i r)) = out i r
  let inactive (i : Fin 14) (q : NativeCCZKeyState v) :=
    ∀ a, (∀ g, a ≠ cell i g) → q.controls[a]? = seed.controls[a]?
  have earlier_of_unchanged (q : NativeCCZKeyState v)
      (hKeep : ∀ a, (∀ k g, a ≠ cell k g) → q.controls[a]? = seed.controls[a]?)
      (u : CCZTreeNode depth) (hu : (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val) :
      cczStateMembers first q.verifierState u = fixed u := by
    rw [← hEarlier u hu]
    funext k g
    let ix := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal u).val) k g
    have hx (i : Fin 14) (b : Fin 3) : ix ≠ cell i b := by
      intro he
      have h := congrArg Prod.fst (nativeLayerCell_injective (a₁ := (first+(cczTreeNodeOrdinal u).val,k,g))
        (a₂ := (first+(cczTreeNodeOrdinal node).val,i,b)) he)
      change first+(cczTreeNodeOrdinal u).val = first+(cczTreeNodeOrdinal node).val at h
      omega
    change ((q.controls[ix]?).getD []).getD 1 false = ((seed.controls[ix]?).getD []).getD 1 false
    rw [hKeep ix hx]
  have use (i : Fin 14) (q : NativeCCZKeyState v) (hq : Good i.castSucc q) :
      ∃ S : Fin 11 → NativeCCZKeyState v,
        S 0 = q ∧ Good i.succ (S 10) ∧
        (∀ s : Fin 10, P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad i s) (S s.castSucc) =
          some (S s.succ)) ∧
        (∀ s, (S s).Valid ambient nodes) ∧
        (∀ (s : Fin 11) g, ((![1,5,7] : Fin 3 → Fin 10) g).val < s.val →
          (S s).controls[cell i g]? = some [useDecodedBit (decoded i).2.2 g,fixed node i g]) ∧
        ∀ (s : Fin 11) r, node.useInputPacket (cczStateMembers first (S s).verifierState) i r =
          node.useInputPacket fixed i r := by
    have fresh (p : Fin 6 ⊕ TargetCCZAuxPacket) : set i.castSucc (originalUseBankPacket node fixed i p) := by
      intro k hk w
      exact originalUseBankPacket_ne node fixed (Fin.ne_of_val_ne (Nat.ne_of_gt hk)) p w
    have cells (i j : Fin 14) (hi : i ≠ j) (g b : Fin 3) : cell i g ≠ cell j b := by
      intro he
      exact hi (congrArg (fun t : ℕ × Fin 14 × Fin 3 => t.2.1)
        (nativeLayerCell_injective (a₁ := (first+(cczTreeNodeOrdinal node).val,i,g))
          (a₂ := (first+(cczTreeNodeOrdinal node).val,j,b)) he))
    have hFreshCell (g : Fin 3) : aside i.castSucc (cell i g) := fun k hk b =>
      cells i k (Fin.ne_of_val_ne (Nat.ne_of_gt hk)) g b
    have hEarlierQ := earlier_of_unchanged q (fun a ha => hq.2.2.1 a (fun k _ g => ha k g))
    obtain ⟨S,h0,hSteps,hSV,hSC,hResult,hAway,hOther⟩ := P.literalUseReplay_terminal node fixed i first hNode hDigits
      split tracks π orders (order i) (hOrder i) (raw i) hCount (keys i) (decoded i) q hq.1
      (fun r => (hq.2.1 _ (fresh (.inl r))).trans (hInput i r))
      (fun p => (hq.2.1 _ (fresh (.inr p))).trans (hFresh i p))
      (fun g => (hq.2.2.1 _ (hFreshCell g)).trans (hCells i g)) hEarlierQ (hMember i) (hDecode i)
    refine ⟨S,h0,?_,hSteps,hSV,hSC,?_⟩
    · refine ⟨hSV 10,?_,?_,?_⟩
      · intro p hp
        exact (hAway 10 p (hp i (Nat.lt_succ_self i.val))).trans
          (hq.2.1 p (fun k hk => hp k (hk.trans (Nat.lt_succ_self i.val))))
      · intro a ha
        exact (hOther 10 a (ha i (Nat.lt_succ_self i.val))).trans
          (hq.2.2.1 a (fun k hk => ha k (hk.trans (Nat.lt_succ_self i.val))))
      · intro j hj
        by_cases he : j = i
        · subst j
          exact ⟨fun g => hSC 10 g (by fin_cases g <;> decide),hResult⟩
        · have hBefore : j.val < i.val := by have := Fin.val_ne_iff.mpr he; change j.val < i.val+1 at hj; omega
          have hPrev := hq.2.2.2 j hBefore
          refine ⟨fun g => (hOther 10 _ (cells j i he g)).trans (hPrev.1 g),fun r => ?_⟩
          refine (hAway 10 _ ?_).trans (hPrev.2 r)
          intro w
          rw [← originalUseBankPacket_terminal node fixed j r]
          exact originalUseBankPacket_ne node fixed he _ w
    · intro s
      have hSEarlier := earlier_of_unchanged (S s) (fun a ha => (hOther s a (ha i)).trans
        (hq.2.2.1 a (fun k _ g => ha k g)))
      exact DFunLike.congr_fun (node.useInputPacket_agrees (cczStateMembers first (S s).verifierState) fixed i hSEarlier)
  let step (q : Option (NativeCCZKeyState v)) (i : Fin 14) :=
    q.bind (fun seed =>
      (List.ofFn (fun s : Fin 10 => s)).foldl (fun q s => q.bind
        (P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad i s))) (some seed))
  let values (j : Fin 15) : Option (NativeCCZKeyState v) := Fin.induction (some seed) (fun i q => step q i) j
  have evaluate (i : Fin 14) (q : NativeCCZKeyState v) (S : Fin 11 → NativeCCZKeyState v)
      (h0 : S 0 = q) (hs : ∀ s : Fin 10, P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad i s)
        (S s.castSucc) = some (S s.succ)) :
      step (some q) i = some (S 10) := by
    let rounds := List.ofFn (fun s : Fin 10 => s)
    let run (q : Option (NativeCCZKeyState v)) (s : Fin 10) := q.bind
        (P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad i s))
    have go (j : Fin 11) : (rounds.take j.val).foldl run (some q) = some (S j) := by
      induction j using Fin.induction with
      | zero => exact congrArg some h0.symm
      | succ j ih =>
        have hj : j.val < rounds.length := by simpa only [rounds,List.length_ofFn] using j.isLt
        have ht : rounds[j.val] = j := Fin.ext (by simp only [rounds,List.getElem_ofFn])
        simp only [Fin.val_castSucc] at ih
        rw [Fin.val_succ,List.take_succ_eq_append_getElem hj,List.foldl_append,ih,ht,List.foldl_cons,List.foldl_nil]
        exact hs j
    have h := go 10
    rw [List.take_of_length_le (by simp [rounds])] at h
    exact h
  have good (j : Fin 15) : ∃ q, values j = some q ∧ Good j q := by
    induction j using Fin.induction with
    | zero =>
      refine ⟨seed,rfl,hValid,fun _ _ => rfl,fun _ _ => rfl,?_⟩
      intro i hi
      exact (Nat.not_lt_zero _ hi).elim
    | succ i ih =>
      obtain ⟨q,hQ,hq⟩ := ih
      obtain ⟨S,h0,hG,hS,_,_,_⟩ := use i q hq
      exact ⟨S 10,(show values i.succ = step (values i.castSucc) i from Fin.induction_succ _ _ i).trans
        ((congrArg (step · i) hQ).trans (evaluate i q S h0 hS)),hG⟩
  let B (j : Fin 15) := (good j).choose
  have hValue (j : Fin 15) : values j = some (B j) := (good j).choose_spec.1
  have hGood (j : Fin 15) : Good j (B j) := (good j).choose_spec.2
  have hOne (i : Fin 14) := use i (B i.castSucc) (hGood i.castSucc)
  choose S h0 hDone hStep hSV hSC hInputs using hOne
  refine ⟨B,S,(Option.some.inj (hValue 0)).symm,?_,hStep,hSV,hSC,hInputs,?_,?_,?_,?_⟩
  · intro i
    refine ⟨h0 i,?_⟩
    apply Option.some.inj
    exact (evaluate i (B i.castSucc) (S i) (h0 i) (hStep i)).symm.trans
      ((congrArg (step · i) (hValue i.castSucc).symm).trans
        ((show values i.succ = step (values i.castSucc) i from Fin.induction_succ _ _ i).symm.trans (hValue i.succ)))
  · intro i r
    exact ((hGood 14).2.2.2 i i.isLt).2 r
  · funext i g
    have h := ((hGood 14).2.2.2 i i.isLt).1 g
    change (((B 14).controls[cell i g]?).getD []).getD 1 false = _
    rw [h]
    rfl
  · exact fun p hp => (hGood 14).2.1 p (fun i _ => hp i)
  · exact fun a ha => (hGood 14).2.2.1 a (fun i _ => ha i)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
