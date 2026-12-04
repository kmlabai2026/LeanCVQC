import Theorems.Lem_QSampVerif_ProtocolTargetCCZDecodedTransitions
import Theorems.Lem_QSampVerif_ProtocolTargetCCZClippedReplay
import Theorems.Lem_QSampVerif_CCZNativeUseMemberOrder

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private theorem foldlOptionEmpty {S : Type} (advance : S → ℕ → Option S) (j : List ℕ) :
    j.foldl (fun s k => s.bind (fun t => advance t k)) none = none := by
  induction j with
  | nil => rfl
  | cons k j ih => exact ih

private theorem allNativeCCZPrefixes {S : Type} (advance : S → ℕ → Option S) (seed : S) {total : ℕ} (final : S)
    (hFinal : (List.range total).foldl (fun s k => s.bind (fun t => advance t k)) (some seed) = some final) :
    ∀ k ≤ total, ∃ current, (List.range k).foldl (fun s j => s.bind (fun t => advance t j)) (some seed) = some current := by
  intro k hk
  cases h : (List.range k).foldl (fun s j => s.bind (fun t => advance t j)) (some seed) with
  | some current => exact ⟨current,rfl⟩
  | none =>
    have he : List.range k ++ (List.range total).drop k = List.range total := by
      have hTake : (List.range total).take k = List.range k := by rw [List.take_range,Nat.min_eq_left hk]
      exact hTake ▸ List.take_append_drop k (List.range total)
    rw [← he,List.foldl_append,h,foldlOptionEmpty] at hFinal
    contradiction

/-- A successful actual target CCZ replay has a strict native decoded
refinement. Its physical members are the bits stored by its original
direct reads, so the decoded refinement uses exactly those original
fresh packet keys throughout the ten cuts. -/
theorem targetCCZReplay_nativeDecode_of_complete_working {v base depth ambient reports : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base depth roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) (final : NativeCCZKeyState v) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (k : ℕ) := if hk : k < 10 then pad ⟨k,hk⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (k : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order k (reply k))
    (List.range 10).foldl advance (some seed) = some final →
    ∃ b : UseDecodedRecord,
      let selected := orderedNativeUseMembers (useDecodedBit b.2.2) order
      let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
      decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original) (useBankRawRecord raw) = some b ∧
        final.verifierState.member 0 0 = selected ∧ targetCCZNativeWorkingKeys G fallback final selected 10 =
          nativeUseBoundaryWorkingKeys split tracks π original b 10 := by
  intro seed pad reply advance hFinal
  let current (k : ℕ) := (List.range k).foldl advance (some seed)
  have hAll (k : Fin 11) : ∃ s, current k.val = some s :=
    allNativeCCZPrefixes (fun s k => targetCCZNativeAdvance G fallback split tracks π order k (reply k) s)
      seed final hFinal k.val (Nat.le_of_lt_succ k.isLt)
  choose S hAt using hAll
  have hStep (j : Fin 10) : targetCCZNativeAdvance G fallback split tracks π order j.val (pad j) (S j.castSucc) = some (S j.succ) := by
    have h := hAt j.succ
    change (List.range (j.val+1)).foldl advance (some seed) = _ at h
    rw [List.range_succ,List.foldl_append] at h
    change advance (current j.val) j.val = _ at h
    rw [show current j.val = some (S j.castSucc) from hAt j.castSucc] at h
    change targetCCZNativeAdvance G fallback split tracks π order j.val (reply j.val) (S j.castSucc) = _ at h
    rwa [show reply j.val = pad j from dif_pos j.isLt] at h
  have hFuture (j : Fin 11) := targetCCZReplay_futureKeys G fallback split tracks π order reply keys j.val (S j) (hAt j)
  have hControls (j : Fin 11) : 3 ≤ (S j).controls.length := by simp [(hFuture j).1.2.1]
  obtain ⟨b,hBell,hControlled,hDirect⟩ := targetCCZDecodedRecord_of_transitions G fallback split tracks π order raw hCount S hControls hStep
  let bit := useDecodedBit b.2.2
  let selected := orderedNativeUseMembers bit order
  let direct (g : Fin 3) : Fin 10 := ![1,5,7] g
  have hCell (j : Fin 11) (g : Fin 3) (hj : (direct g).val < j.val) :
      (S j).controls[g.val]? = some [bit g,selected g] := by
    have hPreserve := targetCCZNativeCompleted_control_agrees G fallback split tracks π order seed reply
      (direct g).succ.val j.val g (Nat.lt_succ_self _) hj (S (direct g).succ) (S j) (hAt (direct g).succ) (hAt j)
    exact hPreserve.symm.trans (hDirect g).2
  have hStored (j : Fin 11) (g : Fin 3) (hj : (direct g).val < j.val) :
      (S j).verifierState.privateControl 0 0 g = bit g ∧ (S j).verifierState.member 0 0 g = selected g := by
    have hi : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
    unfold NativeCCZVerifierState.privateControl NativeCCZVerifierState.member
    rw [hi]
    change (((S j).controls[g.val]?).getD []).getD 0 false = bit g ∧
      (((S j).controls[g.val]?).getD []).getD 1 false = selected g
    rw [hCell j g hj]
    exact ⟨rfl,rfl⟩
  have hEarlier (g : Fin 3) : (direct g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
  have hKnown (s : Fin 10) (g : Fin 3) (h : (cczUseControlCut g).val ≤ s.val) :
      (S s.castSucc).verifierState.member 0 0 g = selected g := (hStored s.castSucc g ((hEarlier g).trans_le h)).2
  let source := targetCCZBankKey G fallback seed
  let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
  let key := originalNativeUseKeys original
  let aux := originalNativeUseAux original
  let boundary := targetCCZAlignedBoundaryKeys split tracks π b key
  let works (j : Fin 11) := ∀ r : Fin (nativeUseWorkingCount j),
    targetCCZNativeWorkingKeys G fallback (S j) selected j r = boundary j (useWire (Fin.ofNat 6 r.val))
  let checked (g : NativeUseGroup) := g.verifierAccepts v π (useBankRawRecord raw) b
    (nativeUseGroupMeasuredPads split tracks π b key aux g)
  have hSeed : S (0 : Fin 11) = seed := by
    have h := hAt (0 : Fin 11)
    exact (Option.some.inj h).symm
  have hStart : works 0 := by
    intro r
    change targetCCZNativeWorkingKeys G fallback (S 0) selected 0 r = boundary 0 (useWire (Fin.ofNat 6 r.val))
    rw [hSeed,targetCCZNativeWorkingKeys_initial G fallback keys selected]
    have he : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    change keys r = key (useWire (Fin.ofNat 6 r.val))
    rw [he]
    exact (targetCCZSelectedOriginalPads_incoming G fallback tracks selected keys r).symm
  have hHadamard (g : Fin 4) (before : works (cczUseOpenHadamard g).castSucc) :
      checked (.hadamard g) ∧ works (cczUseOpenHadamard g).succ := by
    let stage := cczUseOpenHadamard g
    let s := S stage.castSucc
    have hf := hFuture stage.castSucc
    have hFresh (p : TargetCCZAuxPacket) (hp : stage.val ≤ p.openCut.val) :
        targetCCZBankKey G fallback s (.inr p) = source (.inr p) := hf.2 p hp
    have measured := targetCCZHadamardReadKeys_eq G fallback split tracks π s hf.1.1 g selected b source
      (hKnown stage) before (hFresh (.hadamard g 0) le_rfl)
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let ready := if g = 0 then P.prelude stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
    let e : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
    have hCheck : checked (.hadamard g) := by
      have h := hBell g
      change decodeBell v π (P.readKeys ready a) (P.readKeys ready e) ((useBankRawRecord raw).1 g) = some (b.1 g) at h
      exact (congrArg (fun p : Pad (Positions v) × Pad (Positions v) =>
        decodeBell v π p.1 p.2 ((useBankRawRecord raw).1 g)) measured).symm.trans h
    obtain ⟨next,hMove,hNext⟩ := targetCCZHadamardStep_alignedGroup G fallback split tracks π order selected source raw b hCount g s
      hf.1.1 (hKnown stage) before hFresh hCheck
    have hNextState := Option.some.inj (hMove.symm.trans (hStep stage))
    exact ⟨hCheck,fun r => hNextState ▸ hNext r⟩
  have hDirectStep (g : Fin 3) (before : works (direct g).castSucc) :
      checked (.direct g) ∧ works (direct g).succ := by
    let stage := direct g
    let s := S stage.castSucc
    have hf := hFuture stage.castSucc
    have measured := targetCCZDirectReadKeys_eq G fallback split tracks π s hf.1.1 g selected b source (hKnown stage) before
    have hCheck : checked (.direct g) := by
      have he := (hDirect g).1
      change (if g = 0 then MeasurementBasis.x else .z).decode v π _ ((useBankRawRecord raw).2.2 g) = some (bit g) at he
      rw [measured] at he
      exact he
    obtain ⟨next,hMove,_,hNext⟩ := targetCCZDirectStep_alignedGroup G fallback split tracks π order selected source raw b hCount g s
      hf.1.1 (hControls stage.castSucc) (hKnown stage) before hCheck
    have hNextState := Option.some.inj (hMove.symm.trans (hStep stage))
    exact ⟨hCheck,fun r => hNextState ▸ hNext r⟩
  have hControlledStep (g : Fin 3) (before : works (cczUseControlCut g).castSucc) :
      checked (.controlled g) ∧ works (cczUseControlCut g).succ := by
    let stage := cczUseControlCut g
    let s := S stage.castSucc
    have hf := hFuture stage.castSucc
    have hFresh (p : TargetCCZAuxPacket) (hp : stage.val ≤ p.openCut.val) :
        targetCCZBankKey G fallback s (.inr p) = source (.inr p) := hf.2 p hp
    have hWorking : targetCCZNativeWorkingKeys G fallback s selected stage.castSucc =
        nativeUseBoundaryWorkingKeys split tracks π original b stage.castSucc := by
      funext r
      refine (before r).trans ?_
      fin_cases g <;> rfl
    have measured := targetCCZControlledReadKeys_eq G fallback split tracks π s g selected b source (hKnown stage) hWorking hFresh
    have hCheck : checked (.controlled g) := by
      have h := hControlled g
      exact (congrArg (fun p : (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v)) =>
        decodeBellPairs v 8 π p.1 p.2 ((useBankRawRecord raw).2.1 g)) measured).symm.trans h
    obtain ⟨next,hMove,hNext⟩ := targetCCZControlledStep_alignedGroup G fallback split tracks π order selected source raw b hCount g s
      hf.1.1 (hKnown stage) (hStored stage.castSucc g (hEarlier g)).1 before hFresh hCheck
    have hNextState := Option.some.inj (hMove.symm.trans (hStep stage))
    exact ⟨hCheck,fun r => hNextState ▸ hNext r⟩
  obtain ⟨h0,k1⟩ := hHadamard 0 hStart
  obtain ⟨d0,k2⟩ := hDirectStep 0 k1
  obtain ⟨h1,k3⟩ := hHadamard 1 k2
  obtain ⟨c0,k4⟩ := hControlledStep 0 k3
  obtain ⟨h2,k5⟩ := hHadamard 2 k4
  obtain ⟨d1,k6⟩ := hDirectStep 1 k5
  obtain ⟨c1,k7⟩ := hControlledStep 1 k6
  obtain ⟨d2,k8⟩ := hDirectStep 2 k7
  obtain ⟨c2,k9⟩ := hControlledStep 2 k8
  obtain ⟨h3,k10⟩ := hHadamard 3 k9
  have he : S (Fin.last 10) = final := Option.some.inj ((hAt (Fin.last 10)).symm.trans hFinal)
  refine ⟨b,(decodeNativeUse_eq_some_iff_groups split tracks π aux key (useBankRawRecord raw) b).mpr ?_,?_,?_⟩
  · intro g
    change checked g
    cases g with
    | hadamard g => fin_cases g <;> assumption
    | controlled g => fin_cases g <;> assumption
    | direct g => fin_cases g <;> assumption
  · rw [← he]
    funext g
    exact (hStored (Fin.last 10) g (direct g).isLt).2
  · rw [← he]
    funext r
    exact k10 r

theorem targetCCZReplay_nativeDecode_of_complete {v base depth ambient reports : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base depth roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) (final : NativeCCZKeyState v) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (k : ℕ) := if hk : k < 10 then pad ⟨k,hk⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (k : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order k (reply k))
    (List.range 10).foldl advance (some seed) = some final →
    ∃ b : UseDecodedRecord,
      let selected := orderedNativeUseMembers (useDecodedBit b.2.2) order
      let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
      decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original) (useBankRawRecord raw) = some b ∧
        final.verifierState.member 0 0 = selected := by
  intro seed pad reply advance h
  obtain ⟨b,hDecoded,hMember,_⟩ :=
    targetCCZReplay_nativeDecode_of_complete_working G fallback split tracks π order keys raw hCount final h
  exact ⟨b,hDecoded,hMember⟩

/-- The same reverse decoder applies to the original complete clipped
prover replies, whose unused bits stay in the ciphertext operator. -/
theorem targetCCZReplay_nativeDecode_of_clipped_working {v base depth ambient reports : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base depth roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (actual : ℕ → Str)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) (final : NativeCCZKeyState v) :
    (List.range 10).foldl (fun s k => s.bind (targetCCZNativeAdvance G fallback split tracks π order k (actual k)))
      (some (targetCCZInitialKeyState G.incomingPlace keys)) = some final →
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (actual s).length) ∧ ∃ b : UseDecodedRecord,
      let selected := orderedNativeUseMembers (useDecodedBit b.2.2) order
      let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
      decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord (targetCCZClippedBankReports v (fun s => actual s))) = some b ∧
      final.verifierState.member 0 0 = selected ∧ targetCCZNativeWorkingKeys G fallback final selected 10 =
        nativeUseBoundaryWorkingKeys split tracks π original b 10 := by
  intro hFinal
  let seed := targetCCZInitialKeyState G.incomingPlace keys
  let step (s : NativeCCZKeyState v) (k : ℕ) := targetCCZNativeAdvance G fallback split tracks π order k (actual k) s
  let replay (k : ℕ) := (List.range k).foldl (fun s j => s.bind (fun t => step t j)) (some seed)
  have hWidth (j : Fin 10) : (cczUseReadWord j).length*(3*7^v) ≤ (actual j).length := by
    obtain ⟨s,hBefore⟩ := allNativeCCZPrefixes step seed final hFinal j.val j.isLt.le
    obtain ⟨t,hAfter⟩ := allNativeCCZPrefixes step seed final hFinal (j.val+1) j.isLt
    change (List.range (j.val+1)).foldl (fun s k => s.bind (fun t => step t k)) (some seed) = _ at hAfter
    rw [List.range_succ,List.foldl_append] at hAfter
    change Option.bind (replay j.val) (fun s => step s j.val) = _ at hAfter
    rw [show replay j.val = some s from hBefore,Option.bind_some] at hAfter
    change targetCCZNativeAdvance G fallback split tracks π order j.val (actual j.val) s = _ at hAfter
    rw [targetCCZNativeAdvance,dif_pos j.isLt] at hAfter
    have hKnown : nativeCCZUseFeedbackPackets j = (cczUseReadWord j).length := by fin_cases j <;> rfl
    rw [← hKnown]
    exact nativeCCZUseAdvance_width_of_some split tracks π s _ _ _ j _ (actual j.val) t hAfter
  refine ⟨hWidth,?_⟩
  let raw := targetCCZClippedBankReports v (fun s => actual s)
  let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
  let reply (k : ℕ) := if hk : k < 10 then pad ⟨k,hk⟩ else []
  have hAt (k : ℕ) (hk : k < 10) (s : NativeCCZKeyState v) :
      targetCCZNativeAdvance G fallback split tracks π order k (actual k) s =
        targetCCZNativeAdvance G fallback split tracks π order k (reply k) s := by
    simp only [reply,targetCCZNativeAdvance,dif_pos hk]
    exact nativeCCZUseAdvance_prefix_congr _ _ _ _ _ _ _ _ _ _ _
      (targetCCZClippedBankReports_prefix v reports (fun s => actual s) ⟨k,hk⟩ (hWidth ⟨k,hk⟩) (hCount ⟨k,hk⟩))
  have hFold (js : List ℕ) (hAll : ∀ k ∈ js, k < 10) (s : Option (NativeCCZKeyState v)) :
      js.foldl (fun rest k => rest.bind (targetCCZNativeAdvance G fallback split tracks π order k (actual k))) s =
        js.foldl (fun rest k => rest.bind (targetCCZNativeAdvance G fallback split tracks π order k (reply k))) s := by
    induction js generalizing s with
    | nil => rfl
    | cons k js ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (fun j hj => hAll j (List.mem_cons_of_mem _ hj))]
      cases s with
      | none => rfl
      | some s => rw [Option.bind_some,Option.bind_some,hAt k (hAll k (List.mem_cons_self ..))]
  rw [hFold _ (fun j hj => List.mem_range.mp hj)] at hFinal
  exact targetCCZReplay_nativeDecode_of_complete_working G fallback split tracks π order keys raw hCount final hFinal

theorem targetCCZReplay_nativeDecode_of_clipped {v base depth ambient reports : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base depth roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (actual : ℕ → Str)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports) (final : NativeCCZKeyState v) :
    (List.range 10).foldl (fun s k => s.bind (targetCCZNativeAdvance G fallback split tracks π order k (actual k)))
      (some (targetCCZInitialKeyState G.incomingPlace keys)) = some final →
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (actual s).length) ∧ ∃ b : UseDecodedRecord,
      let selected := orderedNativeUseMembers (useDecodedBit b.2.2) order
      let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
      decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord (targetCCZClippedBankReports v (fun s => actual s))) = some b ∧ final.verifierState.member 0 0 = selected := by
  intro h
  obtain ⟨hw,b,hd,hm,_⟩ := targetCCZReplay_nativeDecode_of_clipped_working G fallback split tracks π order keys actual hCount final h
  exact ⟨hw,b,hd,hm⟩

end QSampVerif
