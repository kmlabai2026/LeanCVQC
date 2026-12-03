import Theorems.Lem_QSampVerif_ProtocolTargetCCZControlledKeys

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

private theorem targetCCZControlledWorkingCount (g : Fin 3) :
    nativeUseWorkingCount (cczUseControlCut g).succ = nativeUseWorkingCount (cczUseControlCut g).castSucc := by
  fin_cases g <;> rfl

private def targetCCZControlledOutAddress (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (g : Fin 3) :
    Fin 5 ↪ Fin 6 ⊕ TargetCCZAuxPacket :=
  ((finCongr ((cczControlledWrites g).trans (cczUseWriteRoleCount_eq tracks 0 (cczUseControlCut g)).symm)).toEmbedding).trans
      (targetCCZWriteAddress tracks selected (cczUseControlCut g))

private theorem targetCCZControlledOutAddress_output (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (g : Fin 3) (j : Fin 4) :
    targetCCZControlledOutAddress tracks selected g j.castSucc =
      .inr (.gadget g ((selected g,false,tracks j),1)) := by
  exact congrArg (Sum.map id TargetCCZAuxPacket.fromUseAddress)
    (cczUseControlledUpdate_output tracks (fun _ => selected) 0 g j)

private def targetCCZControlledCorrectionPacket (selected : Fin 3 → Bool) (g : Fin 3) : Fin 6 ⊕ TargetCCZAuxPacket :=
  ![.inl 2,.inr (.hadamard 2 1),.inr (.gadget 1 ((selected 1,false,false,0),1))] g

private theorem targetCCZControlledOutAddress_correction (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (g : Fin 3) :
    targetCCZControlledOutAddress tracks selected g (Fin.last 4) = targetCCZControlledCorrectionPacket selected g := by
  have h := congrArg (Sum.map id TargetCCZAuxPacket.fromUseAddress)
    (cczUseControlledUpdate_correction tracks (fun _ => selected) 0 g)
  exact h.trans (by fin_cases g <;> rfl)

private def targetCCZControlledCorrectionSite (g : Fin 3) : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc) :=
  ⟨(cczUseCorrectionWire g).val,by fin_cases g <;> decide⟩

private theorem targetCCZControlledCorrectionPacket_working (selected : Fin 3 → Bool) (g : Fin 3) :
    targetCCZControlledCorrectionPacket selected g =
      targetCCZLocalBank (useBankWorkingRole selected (cczUseControlCut g).castSucc (targetCCZControlledCorrectionSite g)) := by
  fin_cases g <;> rfl

/-- The current pads for the four controlled-CNOT output endpoints come
from the original selected member. The fifth row is the existing working
pad on the disjoint packet receiving the next virtual correction. -/
theorem targetCCZControlledWriteKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (g : Fin 3) (selected : Fin 3 → Bool) (decoded : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected key
    let pre := nativeUsePreGroupKeys split tracks π decoded (originalNativeUseKeys original) (.controlled g)
    let working := nativeUseBoundaryWorkingKeys split tracks π original decoded stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let write := P.writeKeys s ∘ finCongr (cczControlledWrites g)
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    targetCCZNativeWorkingKeys G fallback s selected stage.castSucc = working →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = key (.inr p)) →
    (∀ j : Fin 4, write j.castSucc = pre (useControlledEndpoint g j)) ∧
      write 4 = pre (useWire (cczUseCorrectionWire g)) := by
  intro stage original pre working P write hKnown hWorking hFresh
  have hAt (j : Fin 5) : write j = targetCCZBankKey G fallback s (targetCCZControlledOutAddress tracks selected g j) := by
    unfold write P
    rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown]
    exact targetCCZBankKey_write G fallback split tracks selected stage s (finCongr (cczControlledWrites g) j)
  constructor
  · intro j
    rw [hAt,targetCCZControlledOutAddress_output]
    have hEq : key (.inr (.gadget g ((selected g,false,tracks j),1))) =
        originalNativeUseKeys original (useControlledEndpoint g j) :=
      (congrFun (targetCCZOriginalUsePads_keys tracks selected key) (useControlledEndpoint g j)).symm
    rw [hFresh (.gadget g ((selected g,false,tracks j),1)) le_rfl,hEq]
    fin_cases g <;> rfl
  · rw [hAt]
    have hr := targetCCZControlledOutAddress_correction tracks selected g
    change targetCCZBankKey G fallback s (targetCCZControlledOutAddress tracks selected g (Fin.last 4)) = _
    rw [hr,targetCCZControlledCorrectionPacket_working]
    change targetCCZNativeWorkingKeys G fallback s selected stage.castSucc (targetCCZControlledCorrectionSite g) = _
    rw [hWorking]
    fin_cases g <;> rfl

/-- The aligned analytic boundary of a controlled cut absorbs exactly
the four output frames and the designated fifth-row Pauli correction. -/
theorem targetCCZAlignedAfterKeys_controlled {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (g : Fin 3) (p : NativeUseKeys v) :
    let c := useDecodedBit decoded.2.2 g
    let bits := nativeCCZPauliCorrection g c
    let after := useControlledCNOTKeys split tracks π g (![0,0,1] g) (![1,2,2] g) c (decoded.2.1 g) p
    targetCCZAlignedAfterKeys split tracks π decoded (cczUseControlCut g) p =
      usePauliKeys π (cczUseCorrectionWire g) bits.1 bits.2 after := by
  have hGroup : nativeUseLayerGroup (cczUseControlCut g) = .controlled g := by fin_cases g <;> rfl
  unfold targetCCZAlignedAfterKeys
  rw [hGroup]
  fin_cases g <;>
    simp (config := {decide := true}) [nativeUseAfterReportKeys,nativeCCZPauliCorrection,cczUseControlCut,cczUseCorrectionWire]

private theorem targetCCZControlled_workingAfter (selected : Fin 3 → Bool) (g : Fin 3)
    (r : Fin (nativeUseWorkingCount (cczUseControlCut g).succ)) :
    let s := cczUseControlCut g
    let old := Fin.cast (targetCCZControlledWorkingCount g) r
    useBankWorkingRole selected s.succ r =
      if r.val = ((![0,0,1] : Fin 3 → Fin 6) g).val then .inr (.inr (.inl (g,((selected g,false,false,0),1))))
      else if r.val = ((![1,2,2] : Fin 3 → Fin 6) g).val then .inr (.inr (.inl (g,((selected g,false,false,1),1))))
      else useBankWorkingRole selected s.castSucc old := by
  fin_cases g <;> fin_cases r <;> rfl

private theorem targetCCZControlled_workingAway (selected : Fin 3 → Bool) (g : Fin 3)
    (r : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc)) (e : Distillation.GadgetEndpoint 2) :
    targetCCZLocalBank (useBankWorkingRole selected (cczUseControlCut g).castSucc r) ≠ .inr (.gadget g e) := by
  fin_cases g <;> fin_cases r <;> intro h <;> cases h

/-- Installing the exact five decoded masks on the literal controlled
feedback rows gives the next analytic working-key table on its new
physical packet chart, including the off-operand virtual correction. -/
theorem targetCCZControlledPostWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (selected : Fin 3 → Bool) (g : Fin 3) (s next : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (key : NativeUseKeys v) (decoded : UseDecodedRecord) :
    let stage := cczUseControlCut g
    let P := targetCCZPlacedUse G fallback split tracks selected stage
    let row := finCongr (cczControlledWrites g)
    let c := useDecodedBit decoded.2.2 g
    let labels := decoded.2.1 g
    let layers := splitLayerLabels split labels
    let frame := gadgetOutputFrames cnotFrameUpdate c (layerReports tracks layers.1) (layerReports tracks layers.2)
    let ready := updateOutputKeys tracks π (fun j => key (useControlledEndpoint g j)) frame
    let bits := nativeCCZPauliCorrection g c
    let correction := absorbLogicalFrame π (key (useWire (cczUseCorrectionWire g))) bits.1 bits.2
    let patch (r : Fin (cczUseWriteRoleCount stage)) :=
      if h : (row.symm r).val < 4 then ready ⟨(row.symm r).val,h⟩ else correction
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      key (useWire (Fin.ofNat 6 r.val))) →
    P.applyPatch s (some patch) = some next →
    ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
      targetCCZAlignedAfterKeys split tracks π decoded stage key (useWire (Fin.ofNat 6 r.val)) := by
  intro stage P row c labels layers frame ready bits correction patch hBefore hStep r
  let A : Fin 6 := ![0,0,1] g
  let B : Fin 6 := ![1,2,2] g
  let D := cczUseCorrectionWire g
  let w := Fin.ofNat 6 r.val
  let post := useControlledCNOTKeys split tracks π g A B c labels key
  have hAt := targetCCZBankKey_applyPatch G fallback split tracks selected stage s next hLen patch hStep
  have hWrite (j : Fin 5) : targetCCZBankKey G fallback next (targetCCZControlledOutAddress tracks selected g j) = patch (row j) :=
    hAt.1 (row j)
  have hOutput (t : Fin 2) : targetCCZBankKey G fallback next (.inr (.gadget g ((selected g,false,false,t),1))) =
      trackKeys tracks ready false t := by
    let j := tracks.symm (false,t)
    have hj : tracks j = (false,t) := tracks.apply_symm_apply _
    have h := hWrite j.castSucc
    rw [targetCCZControlledOutAddress_output,hj] at h
    simpa only [patch,Equiv.symm_apply_apply,Fin.val_castSucc,dif_pos j.isLt,Fin.eta,trackKeys,j] using h
  have hFix : targetCCZBankKey G fallback next (targetCCZControlledCorrectionPacket selected g) = correction := by
    have h := hWrite (Fin.last 4)
    rw [targetCCZControlledOutAddress_correction] at h
    simpa only [patch,Equiv.symm_apply_apply,Fin.val_last,lt_irrefl,dif_neg,not_false_eq_true] using h
  have hLe : nativeUseWorkingCount stage.succ ≤ 6 := by fin_cases g <;> decide
  have hW : w.val = r.val := Nat.mod_eq_of_lt (r.isLt.trans_le hLe)
  have hDA : useWire A ≠ useWire D := by fin_cases g <;> decide
  have hDB : useWire B ≠ useWire D := by fin_cases g <;> decide
  have hAB : A ≠ B := by fin_cases g <;> decide
  have hPair := useControlledCNOTKeys_live split tracks π g A B hAB c labels key
  let old := Fin.cast (targetCCZControlledWorkingCount g) r
  let p := targetCCZLocalBank (useBankWorkingRole selected stage.castSucc old)
  have hRole := targetCCZControlled_workingAfter selected g r
  change targetCCZBankKey G fallback next (targetCCZLocalBank (useBankWorkingRole selected stage.succ r)) =
    targetCCZAlignedAfterKeys split tracks π decoded stage key (useWire w)
  rw [hRole,targetCCZAlignedAfterKeys_controlled]
  change _ = usePauliKeys π D bits.1 bits.2 post (useWire w)
  by_cases ha : r.val = A.val
  · have hw : w = A := Fin.ext (hW.trans ha)
    rw [if_pos ha,hw,usePauliKeys_away π _ _ _ _ _ hDA]
    exact (hOutput 0).trans (congrArg Prod.fst hPair).symm
  by_cases hb : r.val = B.val
  · have hw : w = B := Fin.ext (hW.trans hb)
    rw [if_neg ha,if_pos hb,hw,usePauliKeys_away π _ _ _ _ _ hDB]
    exact (hOutput 1).trans (congrArg Prod.snd hPair).symm
  rw [if_neg ha,if_neg hb]
  have hA : useWire w ≠ useWire A := fun he => ha (hW.symm.trans (congrArg Fin.val (Sum.inl.inj he)))
  have hB : useWire w ≠ useWire B := fun he => hb (hW.symm.trans (congrArg Fin.val (Sum.inl.inj he)))
  have hOff : post (useWire w) = key (useWire w) :=
    useControlledCNOTKeys_away split tracks π g A B c labels key _ hA hB (by intro _ h; cases h)
  by_cases hd : w = D
  · have he : old = targetCCZControlledCorrectionSite g := Fin.ext (hW.symm.trans (congrArg Fin.val hd))
    change targetCCZBankKey G fallback next p = _
    have hp : p = targetCCZControlledCorrectionPacket selected g := by
      unfold p
      rw [he]
      exact (targetCCZControlledCorrectionPacket_working selected g).symm
    rw [hp,hFix,hd,usePauliKeys_at,← hd,hOff,hd]
  · have hD : useWire w ≠ useWire D := fun he => hd (Sum.inl.inj he)
    rw [usePauliKeys_away π _ _ _ _ _ hD,hOff]
    change targetCCZBankKey G fallback next p = _
    have hAway (j : Fin (cczUseWriteRoleCount stage)) :
        (((finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
          (targetCCZWriteAddress tracks selected stage)) j) ≠ p := by
      obtain ⟨j,rfl⟩ := row.surjective j
      change targetCCZControlledOutAddress tracks selected g j ≠ p
      by_cases hj : j.val < 4
      · let t : Fin 4 := ⟨j.val,hj⟩
        rw [show j = t.castSucc from Fin.ext rfl,targetCCZControlledOutAddress_output]
        exact (targetCCZControlled_workingAway selected g old _).symm
      · rw [show j = Fin.last 4 from Fin.ext (by have := j.isLt; change j.val = 4; omega),
          targetCCZControlledOutAddress_correction,targetCCZControlledCorrectionPacket_working]
        intro he
        apply hd
        have hq := useBankWorkingRole_injective selected stage.castSucc (targetCCZLocalBank.injective he)
        exact Fin.ext (hW.trans (congrArg Fin.val hq.symm))
    have hKeep := hAt.2 p (fun ⟨j,hj⟩ => hAway j hj)
    exact hKeep.trans (hBefore old)

end QSampVerif
