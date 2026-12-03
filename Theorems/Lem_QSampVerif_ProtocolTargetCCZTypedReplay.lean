import Theorems.Lem_QSampVerif_ProtocolTargetCCZReplayRequest
import Theorems.Lem_QSampVerif_ProtocolCCZUseStageReplay

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ TrapCode

/-- The six current inputs and this target invocation's original fresh
packets share one disjoint physical placement. Record order is part of
the placement contract. -/
structure TargetCCZInjectionGeometry {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (incoming : Fin 6 → Str) (ambient : ℕ) where
  place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient
  initialKey : Fin 6 ⊕ TargetCCZAuxPacket → Str
  recordAt (p : Fin 6 ⊕ TargetCCZAuxPacket) : Sum.elim incoming R.packet p =
    tup [wireList (List.ofFn fun j => place (p,j)),initialKey p]

private theorem targetCCZUsePacketRecord_cases {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (member : Fin 3 → Bool) (incoming : Fin 6 → Str)
    (p : CCZUsePacketChoice) : targetCCZUsePacketRecord R member incoming p =
      Sum.elim incoming R.packet
        (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) p)) := by
  cases p <;> rfl

/-- The exact physical native check context for one chronological target
injection cut. The arity transport keeps the declared wire order. -/
def targetCCZPlacedUse {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool) (s : Fin 10) :
    NativeCCZPlacedUse v (cczUseReadRoleCount s) (cczUseWriteRoleCount s) ambient roster :=
  let h := cczUseWriteRoleCount_eq tracks 0 s
  ⟨targetCCZReadPlacement split tracks member s G.place,
    (((finCongr h.symm).toEmbedding).prodMap (Function.Embedding.refl _)).trans (targetCCZWritePlacement tracks member s G.place),
    fun r => targetCCZUseKeyOrigin R fallback member (cczUseReadRole split tracks 0 s r),
    fun r => targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 s)[Fin.cast h.symm r]⟩

private theorem targetCCZPlacedUse_code {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool) (s : Fin 10) :
    (targetCCZPlacedUse G fallback split tracks member s).code =
      cczPlacedKeyContext (targetCCZReadPlacement split tracks member s G.place)
        (fun r => targetCCZUseKeyOrigin R fallback member (cczUseReadRole split tracks 0 s r))
        (targetCCZWritePlacement tracks member s G.place)
        (fun r => targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 s)[r]) := by
  let write := targetCCZWritePlacement tracks member s G.place
  let origin (r : Fin (cczUseUpdateChoices tracks 0 s).length) :=
    (targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 s)[r]).code
  let row (r : Fin (cczUseUpdateChoices tracks 0 s).length) := wireList (List.ofFn fun j => write (r,j))
  let h := cczUseWriteRoleCount_eq tracks 0 s
  have hRow : (List.ofFn fun r : Fin (cczUseWriteRoleCount s) => row (Fin.cast h.symm r)) = List.ofFn row :=
    (List.ofFn_congr h row).symm
  have hKey : (List.ofFn fun r : Fin (cczUseWriteRoleCount s) => origin (Fin.cast h.symm r)) = List.ofFn origin :=
    (List.ofFn_congr h origin).symm
  change tup [_,_,tup (List.ofFn fun r => row (Fin.cast h.symm r)),tup (List.ofFn fun r => origin (Fin.cast h.symm r))] =
    tup [_,_,tup (List.ofFn row),tup (List.ofFn origin)]
  rw [hRow,hKey]
  rfl

/-- The ten target cuts use the same typed, prelude-aware feedback
transition as the native distillation tree. Out-of-range cuts reject. -/
noncomputable def targetCCZNativeAdvance {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (r : ℕ) (raw : Str) (state : NativeCCZKeyState v) : Option (NativeCCZKeyState v) :=
  if h : r < 10 then
    let s : Fin 10 := ⟨r,h⟩
    let g := targetCCZControlOrdinal s
    let member := state.verifierState.member 0 0
    nativeCCZUseAdvance split tracks π state raw (state.verifierState.privateControl 0 0 g) (order g) g.val s
      (targetCCZPlacedUse G fallback split tracks member s)
  else none

/-- Exact Section 11 feedback machine on a chronological clipped reply.
It applies the shared ten-stage authenticated transition to the actual
physical read and write roles of this target invocation. -/
theorem targetCCZTypedReplayMachine_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
        (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
        (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
        (r : ℕ) (raw : Str) (state : NativeCCZKeyState v),
        42 ≤ state.controls.length → (∀ entry ∈ state.controls, entry.length ≤ 2) → state.pads.length = ambient →
        let context := targetCCZReplayRequestContext (tup [unary (3*7^v),unary (4^height),unary base,tup roster])
          (tup (List.ofFn incoming)) (tup (List.ofFn fun g => (fallback g).code)) (unary (7^v))
          (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
        f (tup [verifierReplayRecord context r raw,state.verifierState.code]) =
          encOpt ((targetCCZNativeAdvance G fallback split tracks π order r raw state).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨request,hRequest,hR⟩ := targetCCZReplyRequest_polytime split tracks
  obtain ⟨machine,hMachine,hM⟩ := nativeCCZUseStageReplay_polytime split tracks
  obtain ⟨f,hf,hF⟩ := targetCCZReplayRequest_polytime hRequest hMachine
  refine ⟨f,hf,?_⟩
  intro v base height ambient roster R incoming G fallback π order r raw state hCount hDigits hFit context
  rw [show f (tup [verifierReplayRecord context r raw,state.verifierState.code]) = _ from hF _ _ _ _ _ _ r raw _]
  by_cases hr : r < 10
  · rw [if_pos hr]
    let s : Fin 10 := ⟨r,hr⟩
    let g := targetCCZControlOrdinal s
    let member := state.verifierState.member 0 0
    let read := targetCCZReadPlacement split tracks member s G.place
    let write := targetCCZWritePlacement tracks member s G.place
    let P := targetCCZPlacedUse G fallback split tracks member s
    have hRead (t : Fin (cczUseReadRoleCount s)) : targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s t) =
        tup [wireList (List.ofFn fun j => read (t,j)),G.initialKey (targetCCZReadAddress split tracks member s t)] := by
      rw [targetCCZUsePacketRecord_cases]
      exact G.recordAt _
    have hWrite (t : Fin (cczUseUpdateChoices tracks 0 s).length) : targetCCZUsePacketRecord R member incoming (cczUseUpdateChoices tracks 0 s)[t] =
        tup [wireList (List.ofFn fun j => write (t,j)),G.initialKey (targetCCZWriteAddress tracks member s t)] := by
      rw [targetCCZUsePacketRecord_cases]
      exact G.recordAt _
    have hRequest' := hR s R state.verifierState incoming fallback π raw order read write
      (fun t => G.initialKey (targetCCZReadAddress split tracks member s t))
      (fun t => G.initialKey (targetCCZWriteAddress tracks member s t)) hCount hDigits hRead hWrite
    change request (tup [unary s.val,tup [tup [unary (3*7^v),unary (4^height),unary base,tup roster],
      tup (List.ofFn incoming),tup (List.ofFn fun t => (fallback t).code),unary (7^v),
      wireList (List.ofFn (flatTrapPermutation π)),raw,tup (List.ofFn fun t => [order t]),state.verifierState.code]]) = _ at hRequest'
    rw [hRequest']
    change machine (tup [unary s.val,tup [tup [unary (3*7^v),tup roster,_,_,unary g.val],state.verifierState.code]]) = _
    rw [← targetCCZPlacedUse_code G fallback split tracks member s]
    change machine (tup [unary s.val,tup [P.payload (cczUseReplyContext π raw (state.verifierState.privateControl 0 0 g) (order g)) g.val,
      state.verifierState.code]]) = _
    rw [hM s P π state raw _ _ _ hFit (by have := g.isLt; omega)]
    unfold targetCCZNativeAdvance
    rw [dif_pos hr]
  · rw [if_neg hr]
    simp [targetCCZNativeAdvance,hr,encOpt]

end QSampVerif
