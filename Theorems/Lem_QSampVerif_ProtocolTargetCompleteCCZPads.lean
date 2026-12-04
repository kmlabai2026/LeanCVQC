import Theorems.Lem_QSampVerif_ProtocolTargetPadAcceptance
import Theorems.Lem_QSampVerif_ProtocolTargetCCZOriginalPads
import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices
import Theorems.Lem_QSampVerif_CCZNativeUseMemberOrder

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open QAlgorithms.Complexity
open scoped Classical

private abbrev TargetPadPair (v : ℕ) := Report v × Report v

/-- Original auxiliary packet index of one prepared target CCZ bank. -/
def targetCCZAuxPacketEquiv : TargetCCZAuxPacket ≃
    (Fin 4 × Fin 2) ⊕ ((Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2)) where
  toFun
    | .hadamard g r => .inl (g,r)
    | .gadget g r => .inr (.inl (g,r))
    | .lower g r => .inr (.inr (g,r))
  invFun
    | .inl (g,r) => .hadamard g r
    | .inr (.inl (g,r)) => .gadget g r
    | .inr (.inr (g,r)) => .lower g r
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨g,r⟩ | (⟨g,r⟩ | ⟨g,r⟩) <;> rfl

instance : Fintype TargetCCZAuxPacket := Fintype.ofEquiv _ targetCCZAuxPacketEquiv.symm

/-- One entry for each original fresh packet, including both gadget members.
The retained Section 10 magic keys precede the fresh auxiliary jobs. -/
abbrev TargetCCZPhysicalFreshPads (v : ℕ) :=
  (Fin 3 → Report v × Report v) × (TargetCCZAuxPacket → Report v × Report v)

/-- The pads of the member that was not opened, at all of its original
packet endpoints. -/
abbrev TargetCCZInactivePads (v : ℕ) := Fin 3 → GadgetMemberEndpoint 2 → Report v × Report v

private abbrev FreshSlot := {j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots}

private theorem fresh_inl_iff (i : Fin 6) : (Sum.inl i : UsePadSlot) ∉ Set.range targetCCZIncomingPadSlots ↔ i.val < 3 := by
  constructor
  · intro h
    by_contra hn
    apply h
    refine ⟨⟨i.val-3,by have hi := i.isLt; omega⟩,?_⟩
    apply congrArg Sum.inl
    apply Fin.ext
    change 3+(i.val-3) = i.val
    omega
  · intro h ⟨j,hj⟩
    have e := congrArg Fin.val (Sum.inl.inj hj)
    change 3+j.val = i.val at e
    omega

private def freshMagicSlot (j : Fin 3) : FreshSlot :=
  ⟨.inl (j.castAdd 3),(fresh_inl_iff _).2 j.isLt⟩

private def freshHadamardSlot (g : Fin 4) : FreshSlot :=
  ⟨.inr (.inl g),fun ⟨j,h⟩ => by
    change (Sum.inl (Fin.natAdd 3 j) : UsePadSlot) = Sum.inr (Sum.inl g) at h
    cases h⟩

private def freshGadgetSlot (g : Fin 3) (j : Fin 4) : FreshSlot :=
  ⟨.inr (.inr (g,j)),fun ⟨r,h⟩ => by
    change (Sum.inl (Fin.natAdd 3 r) : UsePadSlot) = Sum.inr (Sum.inr (g,j)) at h
    cases h⟩

private def takeTargetCCZFreshPads {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (bank : TargetCCZPhysicalFreshPads v) : targetCCZFreshPads v :=
  (fun ⟨j,h⟩ => match j with
     | .inl r => bank.1 ⟨r.val,(fresh_inl_iff r).1 h⟩
     | .inr (.inl g) => bank.2 (.hadamard g 1)
     | .inr (.inr (g,k)) => bank.2 (.gadget g ((selected g,false,tracks k),1)),
    fun g => bank.2 (.hadamard g 0),
    fun g => {
      lowerInput := fun r => bank.2 (.lower g r)
      firstLeft := fun j => bank.2 (.gadget g ((selected g,true,tracks j),0))
      firstRight := fun j => bank.2 (.gadget g ((selected g,true,tracks j),1))
      secondLeft := fun j => bank.2 (.gadget g ((selected g,false,tracks j),0)) })

private def takeTargetCCZInactivePads {v : ℕ} (selected : Fin 3 → Bool) (bank : TargetCCZPhysicalFreshPads v) :
    TargetCCZInactivePads v := fun g ((track,port),endpoint) =>
      bank.2 (.gadget g ((!(selected g),track,port),endpoint))

private def restoreTargetCCZFreshPads {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (p : targetCCZFreshPads v × TargetCCZInactivePads v) : TargetCCZPhysicalFreshPads v :=
  (fun j => p.1.1 (freshMagicSlot j), fun packet => match packet with
    | .hadamard g r => if r = 0 then p.1.2.1 g else p.1.1 (freshHadamardSlot g)
    | .lower g r => (p.1.2.2 g).lowerInput r
    | .gadget g ((m,track,port),endpoint) =>
      if m = selected g then
        let j := tracks.symm port
        if track then
          if endpoint = 0 then (p.1.2.2 g).firstLeft j else (p.1.2.2 g).firstRight j
        else
          if endpoint = 0 then (p.1.2.2 g).secondLeft j else p.1.1 (freshGadgetSlot g j)
      else p.2 g ((track,port),endpoint))

/-- Split exactly the original fresh prep keys into the chosen invocation
and the unopened member. This is a bijection for each fixed decoded
choice and fixed private order, hence does not condition the key law. -/
noncomputable def targetCCZPhysicalFreshPadEquiv (v : ℕ) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) : TargetCCZPhysicalFreshPads v ≃ targetCCZFreshPads v × TargetCCZInactivePads v where
  toFun bank := (takeTargetCCZFreshPads tracks selected bank,takeTargetCCZInactivePads selected bank)
  invFun := restoreTargetCCZFreshPads tracks selected
  left_inv bank := by
    refine Prod.ext ?_ ?_
    · rfl
    funext p
    rcases p with ⟨g,r⟩ | ⟨g,⟨⟨b,track,port⟩,endpoint⟩⟩ | ⟨g,r⟩
    · fin_cases r <;> rfl
    · by_cases hb : b = selected g
      · cases track <;> fin_cases endpoint <;> simp [takeTargetCCZFreshPads,restoreTargetCCZFreshPads,hb,freshGadgetSlot]
      · have hb' : (!(selected g)) = b := by cases b <;> cases h : selected g <;> simp_all
        simp [restoreTargetCCZFreshPads,takeTargetCCZInactivePads,hb,hb']
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · funext q
        rcases q with ⟨r | (g | ⟨g,j⟩),hq⟩
        · let r' : Fin 3 := ⟨r.val,(fresh_inl_iff r).1 hq⟩
          have h : freshMagicSlot r' = ⟨Sum.inl r,hq⟩ := by apply Subtype.ext; apply congrArg Sum.inl; exact Fin.ext rfl
          change p.1.1 (freshMagicSlot r') = _
          rw [h]
        · rfl
        · simp [takeTargetCCZFreshPads,restoreTargetCCZFreshPads,freshGadgetSlot]
      · apply Prod.ext
        · rfl
        · funext g
          apply ControlledUseAuxiliaryPads.ext
          · rfl
          · funext j
            simp [takeTargetCCZFreshPads,restoreTargetCCZFreshPads]
          · funext j
            simp [takeTargetCCZFreshPads,restoreTargetCCZFreshPads]
          · funext j
            simp [takeTargetCCZFreshPads,restoreTargetCCZFreshPads]
    · funext g e
      rcases e with ⟨⟨track,port⟩,endpoint⟩
      simp [takeTargetCCZInactivePads,restoreTargetCCZFreshPads]

/-- A literal CCZ gate reindexes all original prepared keys together.
The unopened member is carried unchanged into the spectator tape. -/
noncomputable def targetCCZCompletePadCut {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord) :
    TargetGatePadCut (Fin n → Report v × Report v) where
  Fresh := TargetCCZPhysicalFreshPads v
  Spent := (targetCCZPadCut select split tracks π b).Spent × TargetCCZInactivePads v
  freshFintype := inferInstance
  spentFintype := by
    letI : Fintype (TargetCCZInactivePads v) := Pi.instFintype
    exact @instFintypeProd _ _ (targetCCZPadCut select split tracks π b).spentFintype inferInstance
  reindex := ((Equiv.refl _).prodCongr (targetCCZPhysicalFreshPadEquiv v tracks
      (orderedNativeUseMembers (useDecodedBit b.2.2) order))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((targetCCZPadCut select split tracks π b).reindex.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

/-- Read all fresh keys from their original physical bank positions. -/
def targetCCZPhysicalFreshPads {v : ℕ}
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) : TargetCCZPhysicalFreshPads v :=
  (fun j => (padComponents _).symm (key (.inl (j.castAdd 3))),
    fun p => (padComponents _).symm (key (.inr p)))

private theorem takeTargetCCZFreshPads_original {v : ℕ} (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let p := targetCCZOriginalUsePads tracks selected key
    takeTargetCCZFreshPads tracks selected (targetCCZPhysicalFreshPads key) = ((fun j => p.1 j.val),p.2) := by
  intro p
  apply Prod.ext
  · funext j
    rcases j with ⟨r | (g | ⟨g,k⟩),h⟩
    · have hr : (⟨r.val,(fresh_inl_iff r).1 h⟩ : Fin 3).castAdd 3 = r := Fin.ext rfl
      exact congrArg (fun i => (padComponents _).symm (key (.inl i))) hr
    · rfl
    · rfl
  · rfl

private theorem targetCCZOriginalUsePads_data {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → TargetPadPair v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (select j))) :
    ∀ j, (targetCCZOriginalUsePads tracks selected key).1 (targetCCZIncomingPadSlots j) = old (select j) := by
  intro j
  change (padComponents _).symm (key (.inl (Fin.natAdd 3 j))) = _
  rw [hKey,Equiv.symm_apply_apply]

/-- The occupied part of the complete reindexing is exactly the cut of
the original decoded resource member and the previous live data. -/
theorem targetCCZCompletePadCut_original {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → TargetPadPair v) :
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) key
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    (next.1,next.2.1) = (targetCCZPadCut select split tracks π b).reindex (old,(fun j => p.1 j.val),p.2) := by
  intro p next
  change (targetCCZPadCut select split tracks π b).reindex
    (old,takeTargetCCZFreshPads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order)
      (targetCCZPhysicalFreshPads key)) = _
  rw [takeTargetCCZFreshPads_original]

/-- The complete bijection carries the keys of the actual surviving
three working packets to their original logical wire positions. -/
theorem targetCCZCompletePadCut_live {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → TargetPadPair v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (select j))) :
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) key
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    padComponents _ ∘ next.1 = LivePreparedRoster.replaceKeys select (padComponents _ ∘ old)
      (nativeUseBoundaryWorkingKeys split tracks π p b 10) := by
  intro p next
  have h := congrArg Prod.fst (targetCCZCompletePadCut_original select split tracks π order b key old)
  dsimp only at h
  rw [show next.1 = _ from h]
  have hData : ∀ j, p.1 (targetCCZIncomingPadSlots j) = old (select j) :=
    targetCCZOriginalUsePads_data select tracks _ key old hKey
  change (padComponents _ ∘ (targetCCZOriginalPadEquiv v select split tracks π b
    (old,(fun j => p.1 j.val),p.2)).1) = _
  rw [targetCCZOriginalPadEquiv_live v select split tracks π b old p hData]
  congr 1
  unfold nativeUseBoundaryWorkingKeys
  rw [nativeUseBoundaryKeys_last]
  funext j
  apply congrArg (fun r : Fin 6 => useKeyTrajectory split tracks π b.1 b.2.1 b.2.2 (originalNativeUseKeys p) (useWire r))
  apply Fin.ext
  change j.val = j.val % 6
  rw [Nat.mod_eq_of_lt (by have hj := j.isLt; omega)]

/-- At a fixed CCZ report and decoded branch, the actual clipped reports
pass exactly the ten shifted tests supplied by the complete key tape. -/
theorem targetCCZCompletePadCut_accept {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (old : Fin n → TargetPadPair v)
    (hKey : ∀ j, key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (select j)))
    (cap : ℕ) (width : Fin 10 → ℕ) (raw : ∀ s, Qubits (width s)) :
    let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) key
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p)
      (targetCCZNativeRawTape v cap width raw) = some b ↔
      ∀ s : Fin 10, let g := nativeUseLayerGroup s
        targetCCZGroupNativeSelector v g cap (raw s) + (next.2.1.1 s).1 ∈ nativeUseGroupAcceptSet v π b g := by
  intro p next
  have h := congrArg Prod.snd (targetCCZCompletePadCut_original select split tracks π order b key old)
  dsimp only at h
  rw [show next.2.1 = _ from h]
  exact targetCCZPadCut_accept select split tracks π b old p
    (targetCCZOriginalUsePads_data select tracks _ key old hKey) cap width raw

/-- Read the private keys from the original typed store and roster rows.
At each of the ten arbitrary-prover read cuts the corresponding tape
entry is the physical measured pad of the literal invocation. -/
theorem targetCCZCompletePadCut_measured {v n base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (select : Fin 3 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (keys : RegisterKeys v 6) (old : Fin n → TargetPadPair v)
    (hKey : ∀ j, keys (Fin.natAdd 3 j) = padComponents _ (old (select j))) (s : Fin 10) :
    let key := targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    let p := targetCCZSelectedOriginalPads G fallback tracks (orderedNativeUseMembers (useDecodedBit b.2.2) order) keys
    let next := (targetCCZCompletePadCut select split tracks π order b).reindex (old,targetCCZPhysicalFreshPads key)
    let g := nativeUseLayerGroup s
    next.2.1.1 s = g.physicalWordPad v
      (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g) := by
  intro key p next g
  have h := congrArg Prod.snd (targetCCZCompletePadCut_original select split tracks π order b key old)
  dsimp only at h
  rw [show next.2.1 = _ from h]
  apply targetCCZPadCut_measured
  apply targetCCZOriginalUsePads_data
  intro j
  exact (targetCCZBankKey_initial G fallback keys (.inl (Fin.natAdd 3 j))).trans (hKey j)

end QSampVerif
