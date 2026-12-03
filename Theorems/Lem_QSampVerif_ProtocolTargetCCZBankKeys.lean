import Theorems.Lem_QSampVerif_ProtocolTargetCCZLocalBank
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAuthenticatedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAdvance

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ

private abbrev TargetCCZBankPacket := Fin 6 ⊕ TargetCCZAuxPacket

/-- The typed pad on one original operand or auxiliary packet of a target
CCZ. Its current physical slot takes precedence over its accepted roster key. -/
noncomputable def targetCCZBankKey {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (p : TargetCCZBankPacket) : Pad (Positions v) :=
  let o := Sum.elim fallback R.keyOrigin p
  (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none).getD
    (nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row)

private theorem targetCCZOrigin_resolved {v base height : ℕ} {roster : List Str}
    (R : TargetCCZAuxiliaryBank v base height roster) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (member : Fin 3 → Bool) (r : CCZUsePacketChoice) :
    targetCCZUseKeyOrigin R fallback member r = Sum.elim fallback R.keyOrigin
      (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) r)) := by
  cases r <;> rfl

/-- The literal read context uses the current chart of just this injection,
including the same adaptive resource selection as its native circuit. -/
theorem targetCCZBankKey_read {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s : NativeCCZKeyState v) (r : Fin (cczUseReadRoleCount stage)) :
    (targetCCZPlacedUse G fallback split tracks member stage).readKeys s r =
      targetCCZBankKey G fallback s (targetCCZLocalBank (nativeLocalUseRole split tracks member 0 stage r)) := by
  rw [targetCCZLocalBank_readRole]
  let key (o : NativeRosterKeyOrigin v roster) := nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  let p := targetCCZReadAddress split tracks member stage r
  let slot := (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none)
  change slot.getD (key (targetCCZUseKeyOrigin R fallback member (cczUseReadRole split tracks 0 stage r))) =
    slot.getD (key (Sum.elim fallback R.keyOrigin p))
  rw [targetCCZOrigin_resolved]
  rfl

/-- Every write recipient uses its original row and its exact current pad
on the same chart as the measured packets. -/
theorem targetCCZBankKey_write {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s : NativeCCZKeyState v) (r : Fin (cczUseWriteRoleCount stage)) :
    (targetCCZPlacedUse G fallback split tracks member stage).writeKeys s r =
      targetCCZBankKey G fallback s (targetCCZWriteAddress tracks member stage
        (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r)) := by
  let key (o : NativeRosterKeyOrigin v roster) := nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  let row := Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r
  let p := targetCCZWriteAddress tracks member stage row
  let slot := (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none)
  change slot.getD (key (targetCCZUseKeyOrigin R fallback member (cczUseUpdateChoices tracks 0 stage)[row])) =
    slot.getD (key (Sum.elim fallback R.keyOrigin p))
  rw [targetCCZOrigin_resolved]
  rfl

private theorem targetCCZBankKey_writePads {v base height ambient rows : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (select : Fin rows ↪ TargetCCZBankPacket) (keys : RegisterKeys v rows) :
    let place := (select.prodMap (Function.Embedding.refl _)).trans G.place
    let next := s.writePads (packetKeyAddress place (by positivity)) keys
    (∀ r, targetCCZBankKey G fallback next (select r) = keys r) ∧
    (∀ p ∉ Set.range select, targetCCZBankKey G fallback next p = targetCCZBankKey G fallback s p) := by
  intro place next
  let origin (p : TargetCCZBankPacket) := Sum.elim fallback R.keyOrigin p
  constructor
  · intro r
    exact s.writePads_live place (origin ∘ select) keys hLen r
  · intro p hp
    let one : Fin 1 ↪ TargetCCZBankPacket := ⟨fun _ => p,fun _ _ _ => Subsingleton.elim _ _⟩
    let read := (one.prodMap (Function.Embedding.refl _)).trans G.place
    have hAway (r : Fin rows) : packetKeyAddress place (by positivity) r ≠
        packetKeyAddress read (by positivity) 0 := by
      intro h
      have he : G.place (select r,⟨0,by positivity⟩) = G.place (p,⟨0,by positivity⟩) := Fin.ext h
      exact hp ⟨r,congrArg Prod.fst (G.place.injective he)⟩
    exact s.writePads_live_away read (origin ∘ one) place keys hLen 0 hAway

/-- A successful atomic native CCZ patch replaces the selected physical pads
and leaves every other original bank packet's current key intact. -/
theorem targetCCZBankKey_applyPatch {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s next : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (keys : RegisterKeys v (cczUseWriteRoleCount stage))
    (hStep : (targetCCZPlacedUse G fallback split tracks member stage).applyPatch s (some keys) = some next) :
    let select := (finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
      (targetCCZWriteAddress tracks member stage)
    (∀ r, targetCCZBankKey G fallback next (select r) = keys r) ∧
    (∀ p ∉ Set.range select, targetCCZBankKey G fallback next p = targetCCZBankKey G fallback s p) := by
  intro select
  exact (Option.some.inj hStep) ▸ targetCCZBankKey_writePads G fallback s hLen select keys

/-- The two grouped native CNOT preludes update the same original rows
before strict decoding, using precisely their chronological read keys. -/
theorem targetCCZBankKey_prelude {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool)
    (stage : Fin 10) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    let P := targetCCZPlacedUse G fallback split tracks member stage
    let select := targetCCZReadAddress split tracks member stage
    let keys := runAddressedCnotKeys id (cczUsePreludeKeyWord stage) (targetCCZBankKey G fallback s ∘ select)
    (∀ r, targetCCZBankKey G fallback (P.prelude stage s) (select r) = keys r) ∧
    (∀ p ∉ Set.range select, targetCCZBankKey G fallback (P.prelude stage s) p = targetCCZBankKey G fallback s p) := by
  intro P select keys
  have he : P.readKeys s = targetCCZBankKey G fallback s ∘ select := by
    funext r
    exact (targetCCZBankKey_read G fallback split tracks member stage s r).trans
      (congrArg (targetCCZBankKey G fallback s) (targetCCZLocalBank_readRole split tracks member stage r))
  unfold NativeCCZPlacedUse.prelude
  rw [he]
  exact targetCCZBankKey_writePads G fallback s hLen select keys

/-- The honest chart starts with the six incoming keys and the original
key of every other packet from the accepted preparation roster. -/
theorem targetCCZBankKey_initial {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v 6) (p : TargetCCZBankPacket) :
    targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) p =
      Sum.elim keys (fun q => let o := R.keyOrigin q
        nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row) p := by
  let input : Fin 6 ↪ TargetCCZBankPacket := ⟨Sum.inl,Sum.inl_injective⟩
  let initial := NativeCCZKeyState.initial (v := v) ambient 1
  have hLen : initial.pads.length = ambient := List.length_replicate
  have h := targetCCZBankKey_writePads G fallback initial hLen input keys
  cases p with
  | inl r => exact h.1 r
  | inr q =>
    change targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) (.inr q) = _
    have hAway : Sum.inr q ∉ Set.range input := by rintro ⟨r,he⟩; contradiction
    rw [show targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) (.inr q) =
      targetCCZBankKey G fallback initial (.inr q) from h.2 (.inr q) hAway]
    have hx := (G.place (Sum.inr q,(⟨0,by positivity⟩ : Fin (3*7^v)))).isLt
    simp only [targetCCZBankKey,initial,NativeCCZKeyState.initial,List.getElem?_replicate,if_pos hx,
      Option.getD_some,Option.getD_none,Sum.elim_inr]

/-- The final logical table installs precisely the current bank keys of
the original three surviving wire packets in their ordered output slots. -/
theorem targetCCZBankKey_survivor {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (r : Fin 3) :
    let member := s.verifierState.member 0 0
    s.live (targetCCZSurvivorPlacement G member)
      (fun r => targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)) r =
        targetCCZBankKey G fallback s (targetCCZSurvivorAddress member r) := by
  intro member
  let key (o : NativeRosterKeyOrigin v roster) := nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  let p := targetCCZSurvivorAddress member r
  let slot := (s.pads[(G.place (p,⟨0,by positivity⟩)).val]?.getD none)
  change slot.getD (key (targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r))) =
    slot.getD (key (Sum.elim fallback R.keyOrigin p))
  rw [targetCCZOrigin_resolved,targetCCZSurvivorChoice_eq]
  rfl

end QSampVerif
