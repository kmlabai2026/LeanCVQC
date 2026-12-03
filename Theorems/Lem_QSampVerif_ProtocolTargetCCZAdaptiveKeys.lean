import Theorems.Lem_QSampVerif_ProtocolTargetCCZFutureKeys
import Theorems.Lem_QSampVerif_ProtocolTargetCCZMemberPersistence
import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestCuts

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity TrapCode TriorthogonalCCZ HonestSourceEval

/-- Every field of a typed target cut depends only on member bits already
available at that cut, including the accepted roster origins of its pads. -/
theorem targetCCZPlacedUse_agrees {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (early late : Fin 3 → Bool) (cut : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ cut.val → early g = late g) :
    targetCCZPlacedUse G fallback split tracks early cut = targetCCZPlacedUse G fallback split tracks late cut := by
  have hRead (r : Fin (cczUseReadRoleCount cut)) := cczUseReadRole_agrees split tracks
    (fun _ => early) (fun _ => late) 0 cut hKnown r
  have hWrite (r : Fin (cczUseUpdateChoices tracks 0 cut).length) := cczUseUpdateRole_agrees tracks
    (fun _ => early) (fun _ => late) 0 cut hKnown r
  unfold targetCCZPlacedUse
  congr 1
  · exact targetCCZReadPlacement_agrees G.place split tracks early late cut hKnown
  · have he : targetCCZWriteAddress tracks early cut = targetCCZWriteAddress tracks late cut := by
      apply Function.Embedding.ext
      intro r
      exact congrArg (Sum.map id TargetCCZAuxPacket.fromUseAddress) (hWrite r)
    unfold targetCCZWritePlacement
    rw [he]
  · funext r
    rw [targetCCZOrigin_resolved,targetCCZOrigin_resolved,hRead r]
  · funext r
    rw [targetCCZOrigin_resolved,targetCCZOrigin_resolved,hWrite]

/-- After a passing direct cut, the literal grouped reply has installed
both its private control and the masked public member at the right cell. -/
theorem targetCCZDirectControl_onPadded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s next : NativeCCZKeyState v) (hControls : 3 ≤ s.controls.length)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) (g : Fin 3) :
    let stage : Fin 10 := ![1,5,7] g
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next →
      ∃ decoded : Bool,
        next.controls[g.val]? = some [decoded,xor decoded (order g)] ∧
        next.verifierState.privateControl 0 0 g = decoded ∧
        next.verifierState.member 0 0 g = xor decoded (order g) := by
  intro stage reply h
  let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
  let prepared := if g = 0 then P.prelude stage s else s
  rw [targetCCZNativeAdvance_direct_padded G fallback split tracks π order s raw hCount g] at h
  obtain ⟨d,_,hNext⟩ := Option.map_eq_some_iff.mp h
  change prepared.writeControl g.val [d,xor d (order g)] = next at hNext
  have hPrepared : prepared.controls = s.controls := by
    unfold prepared
    split <;> rfl
  have hFits : g.val < prepared.controls.length := by rw [hPrepared]; exact g.isLt.trans_le hControls
  subst next
  exact ⟨d,List.getElem?_set_self hFits,targetCCZWriteControl_read prepared (by rwa [hPrepared]) g d (order g)⟩

end QSampVerif
