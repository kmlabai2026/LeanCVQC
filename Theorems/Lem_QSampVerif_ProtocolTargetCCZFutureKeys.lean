import Theorems.Lem_QSampVerif_ProtocolTargetCCZBankKeys

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ

/-- The first cut which may consume or update each original auxiliary
packet is determined by its own preparation job. -/
def TargetCCZAuxPacket.openCut : TargetCCZAuxPacket → Fin 10
  | .hadamard g _ => cczUseOpenHadamard g
  | .gadget g _ => cczUseControlCut g
  | .lower g _ => cczUseControlCut g

private theorem targetCCZResolved_opened {r : CCZResolvedUsePacket} {s : Fin 10} {p : TargetCCZAuxPacket}
    (h : CCZUseOpened 0 s r) (he : Sum.map id TargetCCZAuxPacket.fromUseAddress r = .inr p) :
    p.openCut.val ≤ s.val := by
  cases h with
  | incoming j => cases he
  | hadamard g e hg =>
    have ep : TargetCCZAuxPacket.fromUseAddress (TargetCCZAuxPacket.hadamard g e).toUseAddress = p :=
      Sum.inr.inj he
    rw [TargetCCZAuxPacket.fromUseAddress_toUseAddress] at ep
    subst p
    exact hg
  | gadget g e hg =>
    have ep : TargetCCZAuxPacket.gadget g e = p := Sum.inr.inj he
    subst p
    exact hg
  | lower g e hg =>
    have ep : TargetCCZAuxPacket.lower g e = p := Sum.inr.inj he
    subst p
    exact hg

/-- Every successful literal CCZ feedback cut leaves the original current
pad of each later unopened auxiliary packet intact. -/
theorem targetCCZBankKey_future {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (cut : Fin 10) (raw : Str) (s q : NativeCCZKeyState v) (hSize : s.pads.length = ambient)
    (p : TargetCCZAuxPacket) (hFuture : cut.val < p.openCut.val)
    (hStep : targetCCZNativeAdvance G fallback split tracks π order cut.val raw s = some q) :
    targetCCZBankKey G fallback q (.inr p) = targetCCZBankKey G fallback s (.inr p) := by
  let member := s.verifierState.member 0 0
  let P := targetCCZPlacedUse G fallback split tracks member cut
  let first : Fin (3*7^v) := ⟨0,by positivity⟩
  let addr := G.place (.inr p,first)
  have hRead (r : Fin (cczUseReadRoleCount cut)) : packetKeyAddress P.read (by positivity) r ≠ addr.val := by
    intro he
    have hEq : G.place (targetCCZReadAddress split tracks member cut r,first) = G.place (.inr p,first) :=
      Fin.ext he
    exact Nat.not_le_of_gt hFuture (targetCCZResolved_opened
      (cczUseReadRole_opened split tracks (fun _ => member) 0 cut r) (congrArg Prod.fst (G.place.injective hEq)))
  have hWrite (r : Fin (cczUseWriteRoleCount cut)) : packetKeyAddress P.write (by positivity) r ≠ addr.val := by
    intro he
    let k := Fin.cast (cczUseWriteRoleCount_eq tracks 0 cut).symm r
    have hEq : G.place (targetCCZWriteAddress tracks member cut k,first) = G.place (.inr p,first) := Fin.ext he
    exact Nat.not_le_of_gt hFuture (targetCCZResolved_opened
      (cczUseUpdateRole_opened tracks (fun _ => member) 0 cut k) (congrArg Prod.fst (G.place.injective hEq)))
  unfold targetCCZNativeAdvance at hStep
  rw [dif_pos cut.isLt] at hStep
  have hKeep := nativeCCZUseAdvance_pad_away split tracks π cut P s q raw _ _ _ addr.val hSize addr.isLt hRead hWrite hStep
  unfold targetCCZBankKey
  change (q.pads[addr.val]?.getD none).getD _ = (s.pads[addr.val]?.getD none).getD _
  rw [hKeep]

/-- Before a resource's opening cut, every accepted prefix still sees
its original roster pad, even when earlier members were chosen adaptively. -/
theorem targetCCZReplay_futureKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (raw : ℕ → Str) (keys : RegisterKeys v 6) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (raw r))
    ∀ (k : ℕ) (s : NativeCCZKeyState v), (List.range k).foldl advance (some seed) = some s →
      s.Valid ambient 1 ∧ ∀ p : TargetCCZAuxPacket, k ≤ p.openCut.val →
        targetCCZBankKey G fallback s (.inr p) = targetCCZBankKey G fallback seed (.inr p) := by
  intro seed advance k
  induction k with
  | zero =>
    intro s h
    change some seed = some s at h
    rw [← Option.some.inj h]
    exact ⟨NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys, fun _ _ => rfl⟩
  | succ k ih =>
    intro s h
    rw [List.range_succ,List.foldl_append] at h
    cases hBefore : (List.range k).foldl advance (some seed) with
    | none => rw [hBefore] at h; contradiction
    | some q =>
      rw [hBefore] at h
      change targetCCZNativeAdvance G fallback split tracks π order k (raw k) q = some s at h
      have hValid := ih q hBefore
      refine ⟨targetCCZNativeAdvance_valid G fallback split tracks π order k (raw k) hValid.1 (by simp [h]),?_⟩
      intro p hLater
      have hFuture : k < p.openCut.val := hLater
      exact (targetCCZBankKey_future G fallback split tracks π order ⟨k,hFuture.trans p.openCut.isLt⟩
        (raw k) q s hValid.1.1 p hFuture h).trans (hValid.2 p hFuture.le)

end QSampVerif
