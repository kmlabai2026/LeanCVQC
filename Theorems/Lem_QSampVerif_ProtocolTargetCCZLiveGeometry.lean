import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootPackets
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedGeometry
import Theorems.Lem_QSampVerif_ProtocolLivePreparedRoster
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAdvance

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000

namespace QSampVerif

open QAlgorithms.Complexity TriorthogonalCCZ TrapCode

private theorem targetCCZRootJob_after {v depth : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth) (r : Fin 3) (j : Fin (3*7^v)) :
    before.length+cczEvaluationJobs.length ≤
      (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j)).1.val := by
  change before.length+cczEvaluationJobs.length ≤
    (cczGlobalAuxJob before after (cczTreeRoot hDepth)
      (cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.retained (member (cczTreeRoot hDepth)) r))).val
  rw [cczGlobalAuxJob_val,cczNodeRosterBase]
  omega

/-- The retained magic triple of the active CCZ tree is physically
separate from each earlier logical data packet and from the new jobs. -/
noncomputable def targetCCZPreparedIncoming {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) :
    Fin 6 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after) := by
  let magic := ((cczRetainedPacket (cczTreeRoot hDepth) member).prodMap (Function.Embedding.refl _)).trans
    (⟨cczTreePreparedAddress v depth before after,cczTreePreparedAddress_injective v depth before after⟩ :
      CCZTreePacket depth × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after))
  let data := (operands.prodMap (Function.Embedding.refl _)).trans live.place
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let entry (p : (Fin 3 ⊕ Fin 3) × Fin (3*7^v)) :=
    match p.1 with
    | .inl r => magic (r,p.2)
    | .inr r => data (r,p.2)
  have hInj : Function.Injective entry := by
    rintro ⟨r,j⟩ ⟨s,k⟩ h
    cases r with
    | inl r =>
      cases s with
      | inl s =>
        have he := magic.injective h
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst he))
          (congrArg (fun q : Fin 3 × Fin (3*7^v) => q.2) he)
      | inr s =>
        have hm := targetCCZRootJob_after (v := v) (before := before) (after := after) hDepth member r j
        have hd := live.earlier (operands s) k
        have he := congrArg (fun q : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => q.1.val) h
        change (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j)).1.val =
          (live.place (operands s,k)).1.val at he
        omega
    | inr r =>
      cases s with
      | inl s =>
        have hm := targetCCZRootJob_after (v := v) (before := before) (after := after) hDepth member s k
        have hd := live.earlier (operands r) j
        have he := congrArg (fun q : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => q.1.val) h
        change (live.place (operands r,j)).1.val =
          (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member s,k)).1.val at he
        omega
      | inr s =>
        have he := data.injective h
        exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst he))
          (congrArg (fun q : Fin 3 × Fin (3*7^v) => q.2) he)
  exact (E.symm.toEmbedding.prodMap (Function.Embedding.refl _)).trans ⟨entry,hInj⟩

theorem targetCCZPreparedIncoming_magic {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (r : Fin 3) (j : Fin (3*7^v)) :
    targetCCZPreparedIncoming hDepth member live operands ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inl r),j) =
      cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j) := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (Sum.inl r)) with
    | .inl k => cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member k,j)
    | .inr k => live.place (operands k,j)) = _
  rw [Equiv.symm_apply_apply]

theorem targetCCZPreparedIncoming_data {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (r : Fin 3) (j : Fin (3*7^v)) :
    targetCCZPreparedIncoming hDepth member live operands ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r),j) =
      live.place (operands r,j) := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (Sum.inr r)) with
    | .inl k => cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member k,j)
    | .inr k => live.place (operands k,j)) = _
  rw [Equiv.symm_apply_apply]

theorem targetCCZPreparedIncoming_separate {v depth logical : ℕ} {before after : List PreparationTreeKind}
    (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (q : Fin 6 × Fin (3*7^v)) (p : TargetCCZAuxPacket) :
    (targetCCZPreparedIncoming hDepth member live operands q).1.val ≠ before.length+p.jobOffset := by
  rcases q with ⟨r,j⟩
  obtain ⟨s,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective r
  cases s with
  | inl s =>
    rw [targetCCZPreparedIncoming_magic]
    have hMagic := targetCCZRootJob_after (v := v) (before := before) (after := after) hDepth member s j
    have hFresh : p.jobOffset < cczEvaluationJobs.length := (List.getElem?_eq_some_iff.mp p.rosterKind).choose
    omega
  | inr s =>
    rw [targetCCZPreparedIncoming_data]
    have hData := live.earlier (operands s) j
    omega


/-- The current data packet chart and the original retained magic chart
give the exact combined geometry required by native target CCZ replay. -/
theorem targetCCZLiveGeometry_exists {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (live : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (first : ℕ) (state : NativeCCZKeyState v)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) (dataKeys : Fin logical → Pad (Positions v)) :
    let globalPlace := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let magic := targetCCZRootPlacement P hDepth first state
    let magicKey := state.live magic (targetCCZRootOrigin P hDepth first state hDigits)
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    let inRows (r : Fin 6) := match E.symm r with
      | .inl r => targetLivePacket (fun j => magic (r,j)) (magicKey r)
      | .inr r => targetLivePacket (fun j => globalPlace (live.place (operands r,j))) (dataKeys (operands r))
    ∃ (R : TargetCCZAuxiliaryBank v before.length depth P.roster) (G : TargetCCZInjectionGeometry R inRows ambient),
       (∀ r j, G.place (.inl (E (.inl r)),j) = magic (r,j)) ∧
       (∀ r j, G.place (.inl (E (.inr r)),j) = globalPlace (live.place (operands r,j))) ∧
       ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j) := by
  intro globalPlace magic magicKey E inRows
  let member := cczStateMembers (depth := depth) first state.verifierState
  let addr := targetCCZPreparedIncoming hDepth member live operands
  let keys (r : Fin 6) := Sum.elim magicKey (dataKeys ∘ operands) (E.symm r)
  have hAt (r : Fin 6) : targetLivePacket (fun j => globalPlace (addr (r,j))) (keys r) = inRows r := by
    obtain ⟨q,rfl⟩ := E.surjective r
    cases q with
    | inl q =>
      change targetLivePacket (fun j => globalPlace (addr (E (.inl q),j))) (Sum.elim magicKey (dataKeys ∘ operands) (E.symm (E (.inl q)))) =
        (match E.symm (E (.inl q)) with
          | .inl r => targetLivePacket (fun j => magic (r,j)) (magicKey r)
          | .inr r => targetLivePacket (fun j => globalPlace (live.place (operands r,j))) (dataKeys (operands r)))
      rw [Equiv.symm_apply_apply]
      apply congrArg (fun f => targetLivePacket f (magicKey q))
      funext j
      change globalPlace (targetCCZPreparedIncoming hDepth member live operands (E (.inl q),j)) = _
      rw [targetCCZPreparedIncoming_magic]
      rfl
    | inr q =>
      change targetLivePacket (fun j => globalPlace (addr (E (.inr q),j))) (Sum.elim magicKey (dataKeys ∘ operands) (E.symm (E (.inr q)))) =
        (match E.symm (E (.inr q)) with
          | .inl r => targetLivePacket (fun j => magic (r,j)) (magicKey r)
          | .inr r => targetLivePacket (fun j => globalPlace (live.place (operands r,j))) (dataKeys (operands r)))
      rw [Equiv.symm_apply_apply]
      apply congrArg (fun f => targetLivePacket f (dataKeys (operands q)))
      funext j
      change globalPlace (targetCCZPreparedIncoming hDepth member live operands (E (.inr q),j)) = _
      rw [targetCCZPreparedIncoming_data]
  obtain ⟨R,G,hi,hFresh⟩ := P.targetInjectionGeometry_exists hDigits addr
    (targetCCZPreparedIncoming_separate hDepth member live operands) keys
  let fixed : TargetCCZInjectionGeometry R inRows ambient :=
    { place := G.place
      initialKey := G.initialKey
      recordAt := fun p => by
        rw [← funext hAt]
        exact G.recordAt p }
  refine ⟨R,fixed,?_,?_,hFresh⟩
  · intro r j
    change G.place (.inl (E (.inl r)),j) = _
    rw [hi,targetCCZPreparedIncoming_magic]
    rfl
  · intro r j
    change G.place (.inl (E (.inr r)),j) = _
    rw [hi,targetCCZPreparedIncoming_data]

end QSampVerif
