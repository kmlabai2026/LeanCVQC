import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreludeWorking

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- A grouped direct read accepted by the ideal strict decoder is accepted
by the original target callback, which stores precisely its control bits
and carries the expected keys on the shortened working chart. -/
theorem targetCCZDirectStep_alignedGroup {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) (hControls : 3 ≤ s.controls.length) :
    let stage : Fin 10 := ![1,5,7] g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    let c := useDecodedBit decoded.2.2 g
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (NativeUseGroup.direct g).verifierAccepts v π (useBankRawRecord raw) decoded
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.direct g)) →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      next.controls[g.val]? = some [c,xor c (order g)] ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary c hKnown hBefore hCheck
  let P := targetCCZPlacedUse G fallback split tracks selected stage
  let prepared := if g = 0 then P.prelude stage s else s
  let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
  let basis : MeasurementBasis := if g = 0 then .x else .z
  let pre := nativeUsePreludeKeys stage (boundary stage.castSucc)
  have hP := targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown
  have hMeasured := targetCCZDirectReadKeys_eq G fallback split tracks π s hSize g selected decoded source hKnown hBefore
  rw [hP] at hMeasured
  have hStrict : basis.decode v π
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.direct g)) ((useBankRawRecord raw).2.2 g) = some c :=
    hCheck
  have hLabel : basis.decode v π (P.readKeys prepared a) ((useBankRawRecord raw).2.2 g) = some c := by
    rw [show P.readKeys prepared a = _ from hMeasured]
    exact hStrict
  have hPre (r : Fin (nativeUseWorkingCount stage.castSucc)) :
      targetCCZNativeWorkingKeys G fallback prepared selected stage.castSucc r =
        pre (useWire (Fin.ofNat 6 r.val)) := by
    by_cases hg : g = 0
    · subst g
      have hk (j : Fin 6) : targetCCZNativeWorkingKeys G fallback s selected 1 j = boundary stage.castSucc (useWire j) := by
        have h := hBefore j
        have he : Fin.ofNat 6 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rwa [he] at h
      have h := targetCCZWorkingPrelude_one G fallback split tracks selected s hSize (boundary stage.castSucc) hk r
      have he : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      rw [he]
      exact h
    · have hs : stage ≠ 0 ∧ stage ≠ 1 := by
        fin_cases g <;> first | exact (hg rfl).elim | decide
      simpa only [prepared,pre,nativeUsePreludeKeys,hg,hs.1,hs.2,if_false] using hBefore r
  let next := prepared.writeControl g.val [c,xor c (order g)]
  refine ⟨next,?_,?_,?_⟩
  · have hRun := targetCCZNativeAdvance_direct_padded G fallback split tracks π order s raw hCount g
    dsimp only at hRun
    rw [hP] at hRun
    change targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      (basis.decode v π (P.readKeys prepared a) ((useBankRawRecord raw).2.2 g)).map
        (fun z => prepared.writeControl g.val [z,xor z (order g)]) at hRun
    rw [hLabel] at hRun
    exact hRun
  · have hp : prepared.controls = s.controls := by unfold prepared; split <;> rfl
    have hFit : g.val < prepared.controls.length := by rw [hp]; exact g.isLt.trans_le hControls
    exact List.getElem?_set_self hFit
  · intro r
    have hResult := targetCCZDirectPostWorkingKeys G fallback selected g prepared [c,xor c (order g)] pre hPre r
    have hAligned := targetCCZAlignedBoundaryKeys_succ split tracks π decoded key stage
    have hAfter : targetCCZAlignedAfterKeys split tracks π decoded stage pre = pre := by fin_cases g <;> rfl
    change _ = targetCCZAlignedBoundaryKeys split tracks π decoded key stage.succ _
    rw [hAligned]
    exact hResult.trans (congrFun hAfter _).symm

/-- Specialize the strict local transition to a completely decoded original record. -/
theorem targetCCZDirectStep_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) (hControls : 3 ≤ s.controls.length) :
    let stage : Fin 10 := ![1,5,7] g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    let c := useDecodedBit decoded.2.2 g
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      next.controls[g.val]? = some [c,xor c (order g)] ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary c hKnown hBefore hDecode
  exact targetCCZDirectStep_alignedGroup G fallback split tracks π order selected source raw decoded hCount g s hSize hControls
    hKnown hBefore ((decodeNativeUse_eq_some_iff_groups split tracks π aux key (useBankRawRecord raw) decoded).mp hDecode (.direct g))

end QSampVerif
