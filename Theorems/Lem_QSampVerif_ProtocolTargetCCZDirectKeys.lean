import Theorems.Lem_QSampVerif_ProtocolTargetCCZHadamardKeys

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

def targetCCZDirectSite (g : Fin 3) : Fin (nativeUseWorkingCount ((![1,5,7] : Fin 3 → Fin 10) g).castSucc) :=
  ⟨(![5,4,3] : Fin 3 → ℕ) g,by fin_cases g <;> decide⟩

theorem targetCCZDirectRead_working (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 3) :
    let stage : Fin 10 := ![1,5,7] g
    targetCCZReadAddress split tracks selected stage ⟨0,cczDirectReads g⟩ =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc (targetCCZDirectSite g)) := by
  intro stage
  let site := targetCCZDirectSite g
  let i := site.castLE (show nativeUseWorkingCount stage.castSucc ≤ 6 from by fin_cases g <;> decide)
  have hRole : cczUseReadRole split tracks 0 stage ⟨0,cczDirectReads g⟩ = useActiveAddress 0 stage i := by
    fin_cases g <;> rfl
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks 0 stage _)) =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc site)
  rw [hRole,useWorkingRole_eq_active,targetCCZLocalBank_apply]
  congr 1

private theorem targetCCZDirectRead_firstTarget (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) :
    targetCCZReadAddress split tracks selected 1 (1 : Fin 2) =
      targetCCZLocalBank (useBankWorkingRole selected (1 : Fin 10).castSucc (2 : Fin 6)) := rfl

private theorem targetCCZDirectPrelude_read {v ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v 2 0 ambient roster) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    P.readKeys (P.prelude 1 s) 0 = (cnotPadUpdate (P.readKeys s 0) (P.readKeys s 1)).1 := by
  have hAt : P.readKeys (P.prelude 1 s) 0 =
      runAddressedCnotKeys id (cczUsePreludeKeyWord 1) (P.readKeys s) (0 : Fin 2) :=
    s.writePads_live P.read P.readOrigin _ hLen 0
  exact hAt.trans (cczUsePrelude_one_measuredKey (P.readKeys s)).1

/-- Each direct target read consumes the same current pad as the ideal
grouped strict decoder, including its first physical CNOT prelude. -/
theorem targetCCZDirectReadKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) (g : Fin 3)
    (selected : Fin 3 → Bool) (decoded : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage : Fin 10 := ![1,5,7] g
    let original := targetCCZOriginalUsePads tracks selected key
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.prelude stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc),
      targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
        targetCCZAlignedBoundaryKeys split tracks π decoded (originalNativeUseKeys original) stage.castSucc
          (useWire (Fin.ofNat 6 r.val))) →
    P.readKeys prepared a =
      nativeUseGroupMeasuredPads split tracks π decoded (originalNativeUseKeys original) (originalNativeUseAux original) (.direct g) := by
  intro stage original P prepared a hKnown hWorking
  let p := originalNativeUseKeys original
  let working (i : Fin 6) := targetCCZAlignedBoundaryKeys split tracks π decoded p stage.castSucc (useWire i)
  have hLeft : P.readKeys s a = working (Fin.natAdd 3 g.rev) := by
    unfold P
    rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown,targetCCZBankKey_read,
      targetCCZLocalBank_readRole]
    rw [show targetCCZReadAddress split tracks selected stage a = _ from targetCCZDirectRead_working split tracks selected g]
    change targetCCZNativeWorkingKeys G fallback s selected stage.castSucc (targetCCZDirectSite g) = _
    rw [hWorking]
    have hi : Fin.ofNat 6 (targetCCZDirectSite g).val = Fin.natAdd 3 g.rev := by fin_cases g <;> rfl
    rw [hi]
  fin_cases g
  · let P₁ := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) 1
    let t : Fin (cczUseReadRoleCount 1) := ⟨1,by decide⟩
    have hRight : P₁.readKeys s t = working 2 := by
      unfold P₁
      rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected 1 hKnown,targetCCZBankKey_read,
        targetCCZLocalBank_readRole]
      change targetCCZBankKey G fallback s (targetCCZReadAddress split tracks selected 1 (1 : Fin 2)) = _
      rw [targetCCZDirectRead_firstTarget]
      exact hWorking (2 : Fin 6)
    trans (cnotPadUpdate (P₁.readKeys s (0 : Fin 2)) (P₁.readKeys s t)).1
    · exact targetCCZDirectPrelude_read P₁ s hLen
    · rw [show P₁.readKeys s (0 : Fin 2) = working 5 from hLeft,hRight]
      change (cnotPadUpdate (working 5) (working 2)).1 =
        useCNOTKeys 5 2 (by decide) (targetCCZAlignedBoundaryKeys split tracks π decoded p stage.castSucc) (useWire 5)
      rw [useCNOTKeys_left]
  · exact hLeft
  · exact hLeft

end QSampVerif
