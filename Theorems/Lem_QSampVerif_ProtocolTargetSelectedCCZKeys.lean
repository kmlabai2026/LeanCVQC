import Theorems.Lem_QSampVerif_ProtocolTargetCCZClippedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZOpenedPads

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ

/-- The incoming selected magic packets and untouched auxiliaries of
the actual typed CCZ request, together with the prior live data,
reconstruct the original complete fresh-key coordinate exactly. -/
theorem targetCCZBankKey_selectedGateKeys {v n base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v 6) (operand : Fin 3 ↪ Fin n) (old : RegisterKeys v n)
    (fresh : TargetCCZPhysicalFreshPads v)
    (hMagic : ∀ r : Fin 3, keys (r.castAdd 3) = padComponents _ (fresh.1 r))
    (hData : ∀ r : Fin 3, keys (Fin.natAdd 3 r) = old (operand r))
    (hAux : ∀ p : TargetCCZAuxPacket, let origin := R.keyOrigin p
      nativePreparedPacketKeys origin.kind v origin.bank origin.first origin.height origin.row = padComponents _ (fresh.2 p)) :
    targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) =
      targetCCZSelectedGateKeys operand old fresh := by
  funext p
  rw [targetCCZBankKey_initial]
  cases p with
  | inr p => exact hAux p
  | inl r =>
    obtain ⟨r,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective r
    cases r with
    | inl r =>
      change keys (r.castAdd 3) = Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (r.castAdd 3)
      rw [Fin.append_left]
      exact hMagic r
    | inr r =>
      change keys (Fin.natAdd 3 r) = Fin.append (padComponents _ ∘ fresh.1) (old ∘ operand) (Fin.natAdd 3 r)
      rw [Fin.append_right]
      exact hData r

/-- On a CCZ gate fed by its original tape entry, the selected decoder
and the survivors use exactly the pad cut that defines the clear path. -/
theorem targetCCZSelectedOriginalPads_eq_gate {v n base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (decoded : UseDecodedRecord) (keys : RegisterKeys v 6) (operand : Fin 3 ↪ Fin n)
    (old : Fin n → Report v × Report v) (fresh : TargetCCZPhysicalFreshPads v)
    (hKey : targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) =
      targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh) :
    let member := orderedNativeUseMembers (useDecodedBit decoded.2.2) order
    let b := targetCCZSelectedOriginalPads G fallback tracks member keys
    b = targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh) ∧
    (padComponents _ ∘ ((targetCCZCompletePadCut operand split tracks π order decoded).reindex (old,fresh)).1) =
      LivePreparedRoster.replaceKeys operand (padComponents _ ∘ old) (nativeUseBoundaryWorkingKeys split tracks π b decoded 10) := by
  intro member b
  have hB : b = targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh) := by
    change targetCCZOriginalUsePads tracks member (targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)) = _
    rw [hKey]
  refine ⟨hB,?_⟩
  let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
  have hFresh : targetCCZPhysicalFreshPads key = fresh := targetCCZSelectedGateKeys_fresh operand (padComponents _ ∘ old) fresh
  have hOld (j : Fin 3) : key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (operand j)) :=
    targetCCZSelectedGateKeys_old operand (padComponents _ ∘ old) fresh j
  have hNext := targetCCZCompletePadCut_live operand split tracks π order decoded key old hOld
  dsimp only at hNext
  rw [hFresh] at hNext
  rw [hB]
  exact hNext

end QSampVerif
