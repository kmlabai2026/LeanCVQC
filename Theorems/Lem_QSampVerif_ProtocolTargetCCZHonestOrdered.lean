import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestPhysical
import Theorems.Lem_QSampVerif_CCZNativeHonestOrderedUse
import Theorems.Lem_QSampVerif_CCZNativeLocalTerminalMass

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram
open scoped BigOperators Classical

/-- For each strict grouped raw branch, the actual target key feedback and
chronological padded interpreter perform one logical CCZ on the original
physical survivor packets. The private member ordering is respected and
all inactive resource and reference amplitudes are retained. -/
theorem targetCCZHonestReplay_orderedAction {v base height ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates) (decoded : UseDecodedRecord) :
    let place := targetCCZLocalBankPlace G.place
    let q := orderedNativeUsePlace order place
    let chosen := useDecodedBit decoded.2.2
    let selected := orderedNativeUseMembers chosen order
    let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord raw) = some decoded →
    ∀ (ψ : Qubits 3 → AmbientPacketReference q → ℂ)
      (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → AmbientPacketReference q → ℂ),
      ∃ states : Fin 11 → NativeCCZKeyState v,
        (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
        let final := states (Fin.last 10)
        let actual := final.verifierState.member 0 0
        actual = selected ∧
        let finalKeys := final.live (targetCCZSurvivorPlacement G actual)
          (fun r => targetCCZUseKeyOrigin R fallback actual (targetCCZSurvivorChoice r))
        let initial := ambientPacketState q (literalLocalCCZInput split tracks chosen 0 π original raw decoded ψ extra)
        let result : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference q → ℂ := fun a r =>
          let chart := localTerminalUseBasis v split tracks chosen 0 a
          let coeff := nativeAcceptedCoeff split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
            (useBankRawRecord raw) chart.1.2
          if chart.1.1 = raw then
            coeff * encodeRegister v 3 π finalKeys (logicalInstruction (.ccz 0 1 2) ψ) chart.2.1 r * extra chart.2.2 r
          else 0
        targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
          raw hCount hGates initial (Fin.last 10) = ambientPacketState q result := by
  intro place q chosen selected original seed pad reply advance hDecode ψ extra
  obtain ⟨states,hAt,hMember,hFinal,_⟩ := targetCCZHonestReplay_runOnBank G fallback split tracks π order keys raw
    hCount hGates decoded hDecode
  let initial := ambientPacketState q (literalLocalCCZInput split tracks chosen 0 π original raw decoded ψ extra)
  refine ⟨states,hAt,hMember,?_⟩
  have hPrefix := targetCCZSharedUsePrefix_ofReplay G fallback split tracks π order seed raw hCount hGates initial
    (Fin.last 10) states hAt
  intro payload initialState result
  change targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
    raw hCount hGates initial (Fin.last 10) = ambientPacketState q result
  trans nativeLocalUsePrefix split tracks selected 0 raw place initial (Fin.last 10)
  · exact hPrefix.trans (congrArg (fun member => nativeLocalUsePrefix split tracks member 0 raw place initial (Fin.last 10)) hMember)
  have hAction := nativeLocalUsePrefix_honestOrderedCCZ split tracks 0 order place π original raw decoded ψ extra hDecode
  refine hAction.trans ?_
  apply congrArg (ambientPacketState q)
  funext a r
  simp only [result,payload,localTerminalUseBasis_apply,hFinal]
  rfl

end QSampVerif
