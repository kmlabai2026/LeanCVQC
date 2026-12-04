import Theorems.Lem_QSampVerif_ProtocolTargetCCZOpenedPads
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauliChronology

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix Kronecker

private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The local CCZ tape gives the measured words, the new live pads in
the original operand positions, and both original retired groups. -/
theorem targetCCZSelectedGateKeys_cut {v n : ℕ} (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (old : Fin n → PadPair v) (fresh : TargetCCZPhysicalFreshPads v) :
    let selected := orderedNativeUseMembers (useDecodedBit b.2.2) order
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
    let p := targetCCZOriginalUsePads tracks selected key
    let next := (targetCCZCompletePadCut operand split tracks π order b).reindex (old,fresh)
    let localTape := targetCCZLocalPadTableEquiv split tracks π b p
    let outside := fun r : OutsideSelection operand => padComponents _ (old r.val)
    next.1 = (padComponents _).symm ∘ (selectedRegister operand (Pad (Positions v))).symm
      (padComponents _ ∘ localTape.1,outside) ∧
    next.2.1 = localTape.2 ∧
    next.2.2 = fun g (r : GadgetMemberEndpoint 2) => fresh.2 (.gadget g ((!(selected g),r.1),r.2)) := by
  intro selected key p next localTape outside
  have hFresh := targetCCZSelectedGateKeys_fresh operand (padComponents _ ∘ old) fresh
  have hKey (i : Fin 3) : key (.inl (Fin.natAdd 3 i)) = padComponents _ (old (operand i)) :=
    targetCCZSelectedGateKeys_old operand (padComponents _ ∘ old) fresh i
  have hOriginal := targetCCZCompletePadCut_original operand split tracks π order b key old
  have hData (i : Fin 3) : p.1 (targetCCZIncomingPadSlots i) = old (operand i) := by
    change (padComponents _).symm (key (.inl (Fin.natAdd 3 i))) = _
    rw [hKey i]
    exact (padComponents _).symm_apply_apply _
  have hLive := targetCCZCompletePadCut_live operand split tracks π order b key old hKey
  change padComponents _ ∘ ((targetCCZCompletePadCut operand split tracks π order b).reindex
    (old,targetCCZPhysicalFreshPads key)).1 = _ at hLive
  rw [hFresh] at hLive
  have hLocal : nativeUseBoundaryWorkingKeys split tracks π p b 10 = padComponents _ ∘ localTape.1 := by
    funext j
    change useKeyTrajectory split tracks π b.1 b.2.1 b.2.2 (originalNativeUseKeys p)
      (useWire (Fin.ofNat 6 j.val)) = padComponents _ (localTape.1 j)
    have hj : Fin.ofNat 6 j.val = j.castAdd 3 := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (j.isLt.trans (by decide))
    rw [hj]
    exact (useKeyTables_live split tracks π b.1 b.2.1 b.2.2 p.1 j).symm
  refine ⟨?_,?_,?_⟩
  · change padComponents _ ∘ next.1 = _ at hLive
    rw [hLocal] at hLive
    funext j
    apply (padComponents (Positions v)).injective
    change padComponents _ (next.1 j) =
      padComponents _ ((padComponents _).symm
        ((selectedRegister operand (Pad (Positions v))).symm (padComponents _ ∘ localTape.1,outside) j))
    rw [Equiv.apply_symm_apply]
    have hj := congrFun hLive j
    by_cases hjUsed : j ∈ Set.range operand
    · obtain ⟨r,rfl⟩ := hjUsed
      rw [selectedRegister_symm_used]
      rwa [LivePreparedRoster.replaceKeys_written] at hj
    · rw [show (selectedRegister operand (Pad (Positions v))).symm
        (padComponents _ ∘ localTape.1,outside) j = outside ⟨j,hjUsed⟩ from
        selectedRegister_symm_unused operand _ _ ⟨j,hjUsed⟩]
      have hAbsent : ¬∃ r, operand r = j := hjUsed
      rwa [LivePreparedRoster.replaceKeys,dif_neg hAbsent] at hj
  · have hSpent := congrArg Prod.snd hOriginal
    change ((targetCCZCompletePadCut operand split tracks π order b).reindex
      (old,targetCCZPhysicalFreshPads key)).2.1 = _ at hSpent
    rw [hFresh] at hSpent
    change next.2.1 = _ at hSpent
    rw [hSpent]
    change (targetCCZMeasuredPadTableEquiv v
      (targetCCZOriginalPadEquiv v operand split tracks π b (old,(fun j => p.1 j.val),p.2)).2.1,
      (targetCCZOriginalPadEquiv v operand split tracks π b (old,(fun j => p.1 j.val),p.2)).2.2) = localTape.2
    rw [targetCCZOriginalPadEquiv_spent v operand split tracks π b old p hData]
    rfl
  · funext g r
    rcases r with ⟨⟨track,port⟩,endpoint⟩
    rfl

end QSampVerif
