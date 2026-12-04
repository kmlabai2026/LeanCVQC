import Theorems.Lem_QSampVerif_ProtocolTargetCCZControlledPostKeys

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

/-- An accepted controlled raw group installs the analytic next working
keys on the actual target packets with the earlier private control and
its corresponding masked resource choice. -/
theorem targetCCZControlledStep_alignedGroup {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    s.verifierState.privateControl 0 0 g = useDecodedBit decoded.2.2 g →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    (NativeUseGroup.controlled g).verifierAccepts v π (useBankRawRecord raw) decoded
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.controlled g)) →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hDecoded hBefore hFresh hStrict
  let P := targetCCZPlacedUse G fallback split tracks selected stage
  let row := finCongr (cczControlledWrites g)
  let read : RegisterKeys v 16 := P.readKeys s ∘ finCongr (cczControlledReads g)
  let write : RegisterKeys v 5 := P.writeKeys s ∘ row
  let c := useDecodedBit decoded.2.2 g
  let labels := decoded.2.1 g
  let layers := splitLayerLabels split labels
  let frame := gadgetOutputFrames cnotFrameUpdate c (layerReports tracks layers.1) (layerReports tracks layers.2)
  let pre := nativeUsePreGroupKeys split tracks π decoded key (.controlled g)
  have hPre : boundary stage.castSucc = pre := by fin_cases g <;> rfl
  have hPrep : nativeUsePreludeKeys stage (boundary stage.castSucc) = pre := by fin_cases g <;> rfl
  have hWorking : targetCCZNativeWorkingKeys G fallback s selected stage.castSucc =
      nativeUseBoundaryWorkingKeys split tracks π original decoded stage.castSucc := by
    funext r
    refine (hBefore r).trans ?_
    fin_cases g <;> rfl
  have hP := targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown
  have hMeasured := targetCCZControlledReadKeys_eq G fallback split tracks π s g selected decoded source hKnown hWorking hFresh
  rw [hP] at hMeasured
  have hWritten := targetCCZControlledWriteKeys_eq G fallback split tracks π s g selected decoded source hKnown hWorking hFresh
  rw [hP] at hWritten
  have hOutput (j : Fin 4) : write j.castSucc = pre (useControlledEndpoint g j) := hWritten.1 j
  have hCorrection : write 4 = pre (useWire (cczUseCorrectionWire g)) := hWritten.2
  have hLabels : decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0)) (fun j => read (bellReadAddressPair j 1))
      ((useBankRawRecord raw).2.1 g) = some labels := by
    exact (congrArg (fun p : (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v)) =>
      decodeBellPairs v 8 π p.1 p.2 ((useBankRawRecord raw).2.1 g)) hMeasured).trans hStrict
  let ready := updateOutputKeys tracks π (fun j => pre (useControlledEndpoint g j)) frame
  let bits := nativeCCZPauliCorrection g c
  let correction := absorbLogicalFrame π (pre (useWire (cczUseCorrectionWire g))) bits.1 bits.2
  let patch (r : Fin (cczUseWriteRoleCount stage)) :=
    if h : (row.symm r).val < 4 then ready ⟨(row.symm r).val,h⟩ else correction
  let next := s.writePads (packetKeyAddress P.write (by positivity)) patch
  have hPatch : P.applyPatch s (some patch) = some next := rfl
  refine ⟨next,?_,?_⟩
  · have hRun := targetCCZNativeAdvance_controlled_padded G fallback split tracks π order s raw hCount g
    dsimp only at hRun
    rw [hP] at hRun
    change targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch s ((decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0))
        (fun j => read (bellReadAddressPair j 1)) ((useBankRawRecord raw).2.1 g)).map fun z =>
          let i := layerReports tracks (splitLayerLabels split z).1
          let o := layerReports tracks (splitLayerLabels split z).2
          let output := updateOutputKeys tracks π (fun j : Fin 4 => write j.castSucc)
            (gadgetOutputFrames cnotFrameUpdate (s.verifierState.privateControl 0 0 g) i o)
          let corr := nativeCCZPauliCorrection g (s.verifierState.privateControl 0 0 g)
          fun r => if h : (row.symm r).val < 4 then output ⟨(row.symm r).val,h⟩
            else absorbLogicalFrame π (write 4) corr.1 corr.2) at hRun
    rw [hLabels,hDecoded,funext hOutput,hCorrection] at hRun
    exact hRun.trans hPatch
  · intro r
    have hReady (r : Fin (nativeUseWorkingCount stage.castSucc)) :
        targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r = pre (useWire (Fin.ofNat 6 r.val)) :=
      (hBefore r).trans (congrFun hPre _)
    have hResult := targetCCZControlledPostWorkingKeys G fallback split tracks π selected g s next hSize pre decoded hReady hPatch r
    have hAligned := targetCCZAlignedBoundaryKeys_succ split tracks π decoded key stage
    change _ = targetCCZAlignedBoundaryKeys split tracks π decoded key stage.succ _
    rw [hAligned]
    exact hResult.trans (congrFun (congrArg (targetCCZAlignedAfterKeys split tracks π decoded stage) hPrep.symm) _)

/-- Specialize the strict local transition to a completely decoded original record. -/
theorem targetCCZControlledStep_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    s.verifierState.privateControl 0 0 g = useDecodedBit decoded.2.2 g →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hDecoded hBefore hFresh hDecode
  exact targetCCZControlledStep_alignedGroup G fallback split tracks π order selected source raw decoded hCount g s hSize
    hKnown hDecoded hBefore hFresh ((decodeNativeUse_eq_some_iff_groups split tracks π aux key (useBankRawRecord raw) decoded).mp hDecode (.controlled g))

end QSampVerif
