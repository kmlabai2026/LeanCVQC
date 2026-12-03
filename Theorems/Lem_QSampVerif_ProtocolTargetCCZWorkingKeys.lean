import Theorems.Lem_QSampVerif_ProtocolTargetCCZOriginalPads
import Theorems.Lem_QSampVerif_CCZNativeLocalWorkingChart

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- Restrict the current physical pads to the data packets still active at
one chronological boundary, in their original working register order. -/
noncomputable def targetCCZNativeWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) (selected : Fin 3 → Bool) (stage : Fin 11) :
    RegisterKeys v (nativeUseWorkingCount stage) :=
  targetCCZBankKey G fallback s ∘ targetCCZLocalBank ∘ useBankWorkingRole selected stage

/-- The initial native working chart uses the exact six prepared inputs. -/
theorem targetCCZLocalWorkingPlace_initial {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (selected : Fin 3 → Bool) :
    nativeLocalWorkingPlace selected 0 (targetCCZLocalBankPlace G.place) = G.incomingPlace := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change G.place (targetCCZLocalBank (useBankPacketIndex.symm (useBankPacketIndex (useBankWorkingRole selected 0 r))),j) = _
  rw [Equiv.symm_apply_apply]
  fin_cases r <;> rfl

/-- The completed physical working chart uses the actual three survivor
packets in exactly the order in which the target verifier installs them. -/
theorem targetCCZLocalWorkingPlace_survivor {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (selected : Fin 3 → Bool) :
    nativeLocalWorkingPlace selected (Fin.last 10) (targetCCZLocalBankPlace G.place) =
      targetCCZSurvivorPlacement G selected := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change G.place (targetCCZLocalBank (useBankPacketIndex.symm (useBankPacketIndex
    (useBankWorkingRole selected (Fin.last 10) r))),j) = _
  rw [Equiv.symm_apply_apply]
  fin_cases r <;> rfl

theorem targetCCZNativeWorkingKeys_initial {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v 6) (selected : Fin 3 → Bool) :
    targetCCZNativeWorkingKeys G fallback (targetCCZInitialKeyState G.incomingPlace keys) selected 0 = keys := by
  funext r
  have he : targetCCZLocalBank (useBankWorkingRole selected 0 r) = .inl r := by fin_cases r <;> rfl
  change targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    (targetCCZLocalBank (useBankWorkingRole selected 0 r)) = _
  rw [he]
  exact targetCCZBankKey_initial G fallback keys (.inl r)

theorem targetCCZNativeWorkingKeys_survivor {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (s : NativeCCZKeyState v) :
    let selected := s.verifierState.member 0 0
    targetCCZNativeWorkingKeys G fallback s selected (Fin.last 10) =
      s.live (targetCCZSurvivorPlacement G selected)
        (fun r => targetCCZUseKeyOrigin R fallback selected (targetCCZSurvivorChoice r)) := by
  intro selected
  funext r
  have he : targetCCZLocalBank (useBankWorkingRole selected (Fin.last 10) r) =
      targetCCZSurvivorAddress selected r := by fin_cases r <;> rfl
  change targetCCZBankKey G fallback s (targetCCZLocalBank (useBankWorkingRole selected (Fin.last 10) r)) = _
  rw [he]
  exact (targetCCZBankKey_survivor G fallback s r).symm

end QSampVerif
