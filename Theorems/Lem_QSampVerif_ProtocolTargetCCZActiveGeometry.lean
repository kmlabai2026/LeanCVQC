import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestOrdered
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLiveGeometry

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- The logical member-ordering chart keeps the actual incoming magic and
working packets at the same original physical coordinates. -/
theorem targetCCZOrderedWorkingPlace_initial {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (chosen order : Fin 3 → Bool) :
    nativeLocalWorkingPlace chosen 0 (orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)) = G.incomingPlace := by
  trans nativeLocalWorkingPlace chosen 0 (targetCCZLocalBankPlace G.place)
  · apply Function.Embedding.ext
    rintro ⟨r,j⟩
    change targetCCZLocalBankPlace G.place (nativeUseMemberPerm order (useBankPacketIndex (useBankWorkingRole chosen 0 r)),j) = _
    rw [nativeUseMemberPerm_packet]
    fin_cases r <;> rfl
  · exact targetCCZLocalWorkingPlace_initial G chosen

/-- The same logical chart retains the three actual survivors selected by
its masked physical member bits in the verifier's original order. -/
theorem targetCCZOrderedWorkingPlace_survivor {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (chosen order : Fin 3 → Bool) :
    nativeLocalWorkingPlace chosen (Fin.last 10) (orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)) =
      targetCCZSurvivorPlacement G (orderedNativeUseMembers chosen order) := by
  trans nativeLocalWorkingPlace (orderedNativeUseMembers chosen order) (Fin.last 10) (targetCCZLocalBankPlace G.place)
  · apply Function.Embedding.ext
    rintro ⟨r,j⟩
    change targetCCZLocalBankPlace G.place (nativeUseMemberPerm order
      (useBankPacketIndex (useBankWorkingRole chosen 10 r)),j) = _
    exact congrArg (fun a => targetCCZLocalBankPlace G.place (a,j)) (nativeUseMemberPerm_working_final chosen order r)
  · exact targetCCZLocalWorkingPlace_survivor G (orderedNativeUseMembers chosen order)

/-- Every unselected live logical data packet lies outside the entire
original CCZ bank. The magic triple and the new auxiliary rows belong
strictly after the previous live-table boundary. -/
theorem targetCCZBank_away_fromLive {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (member : CCZPublicMembers depth) (L : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operand : Fin 3 ↪ Fin logical) {R : TargetCCZAuxiliaryBank v before.length depth P.roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) :
    let jobs := cczGlobalJobs depth before after
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ r j, G.place (.inl (E (.inl r)),j) = global
        (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j))) →
    (∀ r j, G.place (.inl (E (.inr r)),j) = global (L.place (operand r,j))) →
    (∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j)) →
    ∀ (u : Fin logical), u ∉ Set.range operand → ∀ j,
      global (L.place (u,j)) ∉ Set.range G.place := by
  intro jobs global E hMagic hData hFresh u hu j
  rintro ⟨⟨p,k⟩,he⟩
  rcases p with p | p
  · obtain ⟨r,rfl⟩ := E.surjective p
    rcases r with r | r
    · rw [hMagic] at he
      have h := congrArg (fun a : PreparedRosterAddress v depth jobs => a.1.val) (global.injective he)
      have hb := targetCCZRootJob_after (v := v) (before := before) (after := after) hDepth member r k
      have hEarlier := L.earlier u j
      omega
    · rw [hData] at he
      exact hu ⟨r,congrArg Prod.fst (L.place.injective (global.injective he))⟩
  · rw [hFresh] at he
    change global (targetCCZFreshPreparedAddress v depth before after p k) = _ at he
    have h := congrArg (fun a : PreparedRosterAddress v depth jobs => a.1.val) (global.injective he)
    have hb : before.length+p.jobOffset = (L.place (u,j)).1.val := h
    have hEarlier := L.earlier u j
    omega

/-- Every wire outside the original physical bank remains outside its
logical member-ordering chart, as that is an internal permutation. -/
theorem targetCCZOrderedBank_range {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (order : Fin 3 → Bool) :
    Set.range (orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)) = Set.range G.place := by
  let e := ((nativeUseMemberPerm order).trans (useBankPacketIndex.symm.trans targetCCZLocalBank)).prodCongr (Equiv.refl (Fin (3*7^v)))
  change Set.range (G.place ∘ e) = Set.range G.place
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨e.symm a,congrArg G.place (e.apply_symm_apply a)⟩

/-- The original target bank is entirely before the next gate's roster
boundary, including the retained Section 10 magic packets. -/
theorem targetCCZBank_beforeNext {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (member : CCZPublicMembers depth) (L : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operand : Fin 3 ↪ Fin logical) {R : TargetCCZAuxiliaryBank v before.length depth P.roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) :
    let jobs := cczGlobalJobs depth before after
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    let cut := before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length
    (∀ r j, G.place (.inl (E (.inl r)),j) = global
        (cczTreePreparedAddress v depth before after ((cczTreeRoot hDepth).retainedPacket member r,j))) →
    (∀ r j, G.place (.inl (E (.inr r)),j) = global (L.place (operand r,j))) →
    (∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j)) →
    ∀ p, ∃ a : PreparedRosterAddress v depth jobs, a.1.val < cut ∧ global a = G.place p := by
  intro jobs global E cut hMagic hData hFresh p
  have hEval : cczEvaluationJobs.length ≤ (gatePreparationJobs (cczDistillationNodes depth) true).length := by
    rw [gatePreparationJobs,List.length_append]
    exact Nat.le_add_right ..
  rcases p with ⟨q,j⟩
  rcases q with q | q
  · obtain ⟨r,rfl⟩ := E.surjective q
    rcases r with r | r
    · let root := cczTreeRoot hDepth
      let packet := cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.retained (member root) r)
      refine ⟨cczTreePreparedAddress v depth before after (root.retainedPacket member r,j),?_,(hMagic r j).symm⟩
      change (cczGlobalAuxJob before after root packet).val < cut
      have hj := (cczTreeAuxGateJob root packet).isLt
      change cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal root).val+packet.job.val <
        (gatePreparationJobs (cczDistillationNodes depth) true).length at hj
      rw [cczGlobalAuxJob_val]
      unfold cut cczNodeRosterBase at *
      omega
    · exact ⟨L.place (operand r,j),(L.earlier (operand r) j).trans_le (Nat.le_add_right ..),(hData r j).symm⟩
  · refine ⟨targetCCZFreshPreparedAddress v depth before after q j,?_,(hFresh q j).symm⟩
    change before.length+q.jobOffset < cut
    exact Nat.add_lt_add_left ((List.getElem?_eq_some_iff.mp q.rosterKind).choose.trans_le hEval) _

end QSampVerif
