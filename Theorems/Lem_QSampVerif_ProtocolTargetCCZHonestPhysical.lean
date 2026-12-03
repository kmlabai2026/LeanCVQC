import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestReplay
import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection NativeEvalProgram

/-- On a strict honest target record, the actual ten verifier updates
accept and install the final analytic pads on the original ordered
survivor chart. The same literal commands act on an arbitrary reference
fiber by the verified local native bank operator. -/
theorem targetCCZHonestReplay_runOnBank {v base height ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates) (decoded : UseDecodedRecord) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let c := useDecodedBit decoded.2.2
    let selected (g : Fin 3) := xor (c g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
    let place := targetCCZLocalBankPlace G.place
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord raw) = some decoded →
    ∃ states : Fin 11 → NativeCCZKeyState v,
      (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
      let final := states (Fin.last 10)
      let chosen := final.verifierState.member 0 0
      chosen = selected ∧
      final.live (targetCCZSurvivorPlacement G chosen)
        (fun r => targetCCZUseKeyOrigin R fallback chosen (targetCCZSurvivorChoice r)) =
          nativeUseBoundaryWorkingKeys split tracks π original decoded 10 ∧
      ∀ (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference place → ℂ) (cut : Fin 11),
        targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
          raw hCount hGates (ambientPacketState place φ) cut =
            ambientPacketState place (nativeLocalBankPrefix split tracks selected 0 raw φ cut) := by
  intro seed c selected original place pad reply advance hDecode
  obtain ⟨states,hAt,hWork,hCells⟩ := targetCCZHonestReplay_aligned G fallback split tracks π order keys raw hCount decoded hDecode
  let final := states (Fin.last 10)
  let chosen := final.verifierState.member 0 0
  have hMember : chosen = selected := by
    funext g
    have hi : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
    have hRead := hCells (Fin.last 10) g (by fin_cases g <;> decide)
    unfold chosen NativeCCZVerifierState.member
    rw [hi]
    change ((final.controls[g.val]?).getD []).getD 1 false = _
    rw [show final.controls[g.val]? = _ from hRead]
    rfl
  refine ⟨states,hAt,hMember,?_,?_⟩
  · rw [← targetCCZNativeWorkingKeys_survivor G fallback final]
    change targetCCZNativeWorkingKeys G fallback final chosen (Fin.last 10) = _
    rw [hMember]
    funext r
    exact hWork (Fin.last 10) r
  · intro φ cut
    have hRun := targetCCZSharedUsePrefix_ofReplay G fallback split tracks π order seed raw hCount hGates
      (ambientPacketState place φ) cut states hAt
    change _ = ambientPacketState place (nativeLocalBankPrefix split tracks selected 0 raw φ cut)
    rw [hRun,show final.verifierState.member 0 0 = selected from hMember]
    exact nativeLocalUsePrefix_run split tracks selected 0 raw place φ cut

end QSampVerif
