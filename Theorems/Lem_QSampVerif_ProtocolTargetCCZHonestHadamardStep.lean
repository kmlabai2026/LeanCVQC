import Theorems.Lem_QSampVerif_ProtocolTargetCCZHadamardPostKeys
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreludeWorking

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- A grouped strict H report accepted on the chosen original pads
passes the actual target callback and produces the next working keys. -/
theorem targetCCZHadamardStep_alignedGroup {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 4) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseOpenHadamard g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    (NativeUseGroup.hadamard g).verifierAccepts v π (useBankRawRecord raw) decoded
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.hadamard g)) →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hBefore hFresh hStrict
  let P := targetCCZPlacedUse G fallback split tracks selected stage
  let prepared := if g = 0 then P.prelude stage s else s
  let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
  let b : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
  let out : Fin (cczUseWriteRoleCount stage) := ⟨0,by fin_cases g <;> decide⟩
  let pre := nativeUsePreludeKeys stage (boundary stage.castSucc)
  have hP := targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown
  have hMeasured := targetCCZHadamardReadKeys_eq G fallback split tracks π s hSize g selected decoded source
    hKnown hBefore (hFresh (.hadamard g 0) le_rfl)
  rw [hP] at hMeasured
  change decodeBell v π _ _ ((useBankRawRecord raw).1 g) = some (decoded.1 g) at hStrict
  have hLabel : decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b) ((useBankRawRecord raw).1 g) =
      some (decoded.1 g) := by
    exact (congrArg (fun pads : Pad (Positions v) × Pad (Positions v) =>
      decodeBell v π pads.1 pads.2 ((useBankRawRecord raw).1 g)) hMeasured).trans hStrict
  have hPreparedSize : prepared.pads.length = ambient := by
    unfold prepared
    split
    · exact (NativeCCZKeyState.writePads_length s _ _).trans hSize
    · exact hSize
  have hPre (r : Fin (nativeUseWorkingCount stage.castSucc)) :
      targetCCZNativeWorkingKeys G fallback prepared selected stage.castSucc r =
        pre (useWire (Fin.ofNat 6 r.val)) := by
    by_cases hg : g = 0
    · subst g
      have hk (j : Fin 6) : targetCCZNativeWorkingKeys G fallback s selected 0 j = boundary stage.castSucc (useWire j) := by
        have h := hBefore j
        have he : Fin.ofNat 6 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rwa [he] at h
      have h := targetCCZWorkingPrelude_zero G fallback split tracks selected s hSize (boundary stage.castSucc) hk r
      have he : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      rw [he]
      exact h
    · have hs : stage ≠ 0 ∧ stage ≠ 1 := by
        fin_cases g <;> first | exact (hg rfl).elim | decide
      simpa only [prepared,pre,nativeUsePreludeKeys,hg,hs.1,hs.2,if_false] using hBefore r
  have hRecipient : P.writeKeys prepared out = pre (useHadamardEndpoint g) := by
    rw [show P.writeKeys prepared out = _ from targetCCZBankKey_write G fallback split tracks selected stage prepared out]
    have hAddress := targetCCZHadamardPatchAddress tracks selected g out
    change targetCCZWriteAddress tracks selected stage (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm out) =
      .inr (.hadamard g 1) at hAddress
    rw [hAddress]
    have hKeep : targetCCZBankKey G fallback prepared (.inr (.hadamard g 1)) =
        targetCCZBankKey G fallback s (.inr (.hadamard g 1)) := by
      by_cases hg : g = 0
      · subst g
        exact targetCCZPrelude_zero_recipient G fallback split tracks selected s hSize
      · simp only [prepared,hg,if_false]
    rw [hKeep,hFresh (.hadamard g 1) le_rfl]
    have hNew := congrFun (targetCCZOriginalUsePads_keys tracks selected source) (useHadamardEndpoint g)
    change key (useHadamardEndpoint g) = source (.inr (.hadamard g 1)) at hNew
    rw [← hNew]
    fin_cases g <;> rfl
  let update : RegisterKeys v (cczUseWriteRoleCount stage) := fun _ =>
    absorbLogicalFrame π (pre (useHadamardEndpoint g)) (decoded.1 g).1 (decoded.1 g).2
  let next := prepared.writePads (packetKeyAddress P.write (by positivity)) update
  have hPatch : P.applyPatch prepared (some update) = some next := rfl
  refine ⟨next,?_,?_⟩
  · have hRun := targetCCZNativeAdvance_hadamard_padded G fallback split tracks π order s raw hCount g
    dsimp only at hRun
    rw [hP] at hRun
    change targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch prepared ((decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b)
        ((useBankRawRecord raw).1 g)).map fun z _ => absorbLogicalFrame π (P.writeKeys prepared out) z.1 z.2) at hRun
    rw [hLabel,hRecipient] at hRun
    exact hRun.trans hPatch
  · intro r
    have hResult := targetCCZHadamardPostWorkingKeys G fallback split tracks π selected g prepared next hPreparedSize
      pre (decoded.1 g) hPre hPatch r
    have hAligned := targetCCZAlignedBoundaryKeys_succ split tracks π decoded key stage
    have hAfter : targetCCZAlignedAfterKeys split tracks π decoded stage pre =
        useHKeys π (![5,1,1,2] g) g (decoded.1 g) pre := by fin_cases g <;> rfl
    change _ = targetCCZAlignedBoundaryKeys split tracks π decoded key stage.succ _
    rw [hAligned]
    exact hResult.trans (congrFun hAfter _).symm

/-- Specialize the strict local transition to a completely decoded original record. -/
theorem targetCCZHadamardStep_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 4) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseOpenHadamard g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hBefore hFresh hDecode
  exact targetCCZHadamardStep_alignedGroup G fallback split tracks π order selected source raw decoded hCount g s hSize
    hKnown hBefore hFresh ((decodeNativeUse_eq_some_iff_groups split tracks π aux key (useBankRawRecord raw) decoded).mp hDecode (.hadamard g))

end QSampVerif
