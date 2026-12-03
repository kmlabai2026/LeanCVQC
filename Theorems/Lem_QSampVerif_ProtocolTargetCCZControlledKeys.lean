import Theorems.Lem_QSampVerif_ProtocolTargetCCZAdaptiveKeys
import Theorems.Lem_QSampVerif_ProtocolTargetCCZKeyTrajectory
import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

private theorem controlledEndpoint_left (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : Fin 8) :
    controlledEndpointEquiv split tracks (.inl (j,false)) =
      match split j with
      | .inl k => if (tracks k).1 then .inr (.inr (tracks k).2) else .inl (tracks k).2
      | .inr k => .inr (.inl ((true,tracks k),1)) := by
  obtain ⟨p,rfl⟩ := split.symm.surjective j
  cases p with
  | inl k =>
    rw [Equiv.apply_symm_apply]
    change ((match split (split.symm (.inl k)) with
      | .inl i => let (b,t) := tracks i; if b then .inr (.inr t) else .inl t
      | .inr i => .inr (.inl ((true,tracks i),1))) : OrderedControlledEndpoint) = _
    rw [Equiv.apply_symm_apply]
  | inr k =>
    rw [Equiv.apply_symm_apply]
    change ((match split (split.symm (.inr k)) with
      | .inl i => let (b,t) := tracks i; if b then .inr (.inr t) else .inl t
      | .inr i => .inr (.inl ((true,tracks i),1))) : OrderedControlledEndpoint) = _
    rw [Equiv.apply_symm_apply]

private theorem controlledEndpoint_right (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (j : Fin 8) :
    controlledEndpointEquiv split tracks (.inl (j,true)) =
      match split j with
      | .inl k => .inr (.inl ((true,tracks k),0))
      | .inr k => .inr (.inl ((false,tracks k),0)) := rfl

private theorem controlledUseRole_rawIndex (g : Fin 3) (j : Fin 8) (b : Bool) :
    finCongr (cczControlledReads g) (bellReadAddressPair j (finTwoEquiv.symm b)) =
      cczUseControlledRoleIndex g (j,b) := by
  fin_cases g <;> cases b <;> apply Fin.ext <;> rfl

/-- The sixteen keys consumed by a controlled target cut are the exact
working pads and original selected-member auxiliaries of the strict decoder. -/
theorem targetCCZControlledReadKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (g : Fin 3) (selected : Fin 3 → Bool) (equations : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected key
    let working := nativeUseBoundaryWorkingKeys split tracks π original equations stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let read := P.readKeys s ∘ finCongr (cczControlledReads g)
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    targetCCZNativeWorkingKeys G fallback s selected stage.castSucc = working →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = key (.inr p)) →
    ((fun j => read (bellReadAddressPair j 0)),(fun j => read (bellReadAddressPair j 1))) =
      nativeUseGroupMeasuredPads split tracks π equations (originalNativeUseKeys original) (originalNativeUseAux original)
        (.controlled g) := by
  intro stage original working P read hKnown hWorking hFresh
  have hRole (j : Fin 8) (b : Bool) : read (bellReadAddressPair j (finTwoEquiv.symm b)) =
      match controlledEndpointEquiv split tracks (.inl (j,b)) with
      | .inl r => working (nativeUseControlledWorkingSite g r)
      | .inr (.inl e) => key (.inr (.gadget g ((selected g,e.1),e.2)))
      | .inr (.inr r) => key (.inr (.lower g r)) := by
    change P.readKeys s (finCongr (cczControlledReads g) (bellReadAddressPair j (finTwoEquiv.symm b))) = _
    rw [controlledUseRole_rawIndex]
    unfold P
    rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown,targetCCZBankKey_read,
      nativeLocalUseRole_controlled]
    rcases controlledEndpointEquiv split tracks (.inl (j,b)) with r | (e | r)
    · exact congrFun hWorking (nativeUseControlledWorkingSite g r)
    · exact hFresh (.gadget g ((selected g,e.1),e.2)) le_rfl
    · exact hFresh (.lower g r) le_rfl
  let pre := nativeUsePreGroupKeys split tracks π equations (originalNativeUseKeys original) (.controlled g)
  have hData (r : Fin 2) : working (nativeUseControlledWorkingSite g r) =
      pre (useWire (![![0,1],![0,2],![1,2]] g r)) := by
    fin_cases g <;> fin_cases r <;> rfl
  change (_,_) = nativeControlledReadKeys split tracks ((originalNativeUseAux original).2 g) pre
    (![0,0,1] g) (![1,2,2] g)
  rw [show originalNativeUseAux original = _ from targetCCZOriginalUsePads_aux tracks selected key]
  apply Prod.ext
  · funext j
    change read (bellReadAddressPair j 0) = _
    rw [show read (bellReadAddressPair j 0) = _ from hRole j false,controlledEndpoint_left]
    cases hs : split j with
    | inl k =>
      simp only [nativeControlledReadKeys,hs]
      cases hb : (tracks k).1
      · simp only [Bool.false_eq_true,if_false,hData]
        have he (r : Fin 2) : (![![0,1],![0,2],![1,2]] g r : Fin 6) = ![![0,0,1] g,![1,2,2] g] r := by
          fin_cases g <;> fin_cases r <;> rfl
        rw [he]
      · simp only [if_true]
    | inr k => simp only [nativeControlledReadKeys,hs]
  · funext j
    change read (bellReadAddressPair j 1) = _
    rw [show read (bellReadAddressPair j 1) = _ from hRole j true,controlledEndpoint_right]
    cases hs : split j <;> simp only [nativeControlledReadKeys,hs]

end QSampVerif
