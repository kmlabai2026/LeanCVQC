import Theorems.Lem_QSampVerif_ProtocolTargetHistorySupport
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreparedMembers
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation NativeEvalProgram
open scoped Classical

/-- The original strict ten-command branch preserves every later
resource factor and returns the next compiled logical prefix in its
actual survivor slots, with history independent of those future wires. -/
theorem targetCCZHistory_step {v base height ambient lam gates reports : ℕ} {C : TargetCircuit}
    {roster : List Str} {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates) (decoded : UseDecodedRecord)
    (before after : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (i : Fin (compiledTargetWord lam C).length)
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2))
    (old : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (magic : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (magicKeys : RegisterKeys v 3)
    (future : QState ambient) (later : Set (Fin ambient)) :
    let physicalKeys := targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    let ordered := targetCCZOrderedPadTable physicalKeys order
    let bank := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let selected := orderedNativeUseMembers (useDecodedBit decoded.2.2) order
    let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ (j : Fin 3) b, G.incomingPlace (E (.inl j),b) = magic (j,b)) →
    (∀ (j : Fin 3) b, G.incomingPlace (E (.inr j),b) = before (operand j,b)) →
    (∀ j, keys (E (.inl j)) = magicKeys j) →
    (∀ j, keys (E (.inr j)) = old (operand j)) →
    (∀ (j : Fin 3) b, targetCCZSurvivorPlacement G selected (j,b) = after (operand j,b)) →
    (∀ j : OutsideSelection operand, ∀ b, after (j.val,b) = before (j.val,b)) →
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
      (useBankRawRecord raw) = some decoded →
    (∀ p, G.place p ∉ later) →
    (∀ x y : Qubits ambient, (∀ j ∉ Set.range G.place, x j = y j) → future x = future y) →
    ∀ (_hOutside : ∀ j : OutsideSelection operand, ∀ b, before (j.val,b) ∉ Set.range bank)
      (history : (TargetCCZOutside bank before → Bool) → ℂ) (φ : QState ambient),
    (∀ x, φ x = authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
      encodeRegister v _ π old (fun z (_ : Unit) => targetLogicalStateAt lam C i.val z) (ambientPacketBasis before x).1 () *
      (targetCCZPreparedAuxColumn π ordered (ambientPacketBasis bank x).1 * history (fun w => x w.val))) →
    (∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) → φ x = φ y) →
    let outKeys := LivePreparedRoster.replaceKeys operand old (nativeUseBoundaryWorkingKeys split tracks π original decoded 10)
    ∃ nextHistory : AmbientPacketReference after → ℂ,
      (∀ r s : AmbientPacketReference after, (∀ j : {j : Fin ambient // j ∉ Set.range after},
        j.val ∉ later → r j = s j) → nextHistory r = nextHistory s) ∧
      targetCCZSharedUsePrefix G.place split tracks (fun _ => selected) raw hCount hGates
        (fun x => future x * φ x) (Fin.last 10) = fun x => future x *
          ambientPacketState after (fun a r =>
            encodeRegister v _ π outKeys (fun b (_ : Unit) => targetLogicalStateAt lam C (i.val+1) b) a () * nextHistory r) x := by
  intro physicalKeys ordered bank selected original E hMagic hData hMagicKeys hDataKeys hAfter hKeep hDecode hRegion
    hFuture hOutside history φ hLoaded hPlain outKeys
  let logical := targetLogicalStateAt lam C i.val
  let unused := targetUseUnusedMembers π ordered (useDecodedBit decoded.2.2)
  obtain ⟨_,hInitial⟩ := targetCCZPreparedInput_of_loaded G fallback split tracks π order keys before operand old
    logical magic magicKeys hMagic hData hMagicKeys hDataKeys hOutside history φ hLoaded
  obtain ⟨states,hTrace,ξ,hStep⟩ := targetCCZWholeRegister_product G fallback split tracks π order keys raw hCount hGates decoded
    before after operand old logical hData hAfter hOutside hKeep hDecode (fun u ext => unused u * history ext) φ
    (hInitial raw decoded)
  obtain ⟨verified,hVerified,hMember,_,_⟩ := targetCCZHonestReplay_runOnBank G fallback split tracks π order keys raw hCount hGates decoded hDecode
  have hFinal : states (Fin.last 10) = verified (Fin.last 10) :=
    Option.some.inj ((hTrace (Fin.last 10)).symm.trans (hVerified (Fin.last 10)))
  have hSelected : (states (Fin.last 10)).verifierState.member 0 0 = selected := by
    rw [hFinal]
    exact hMember
  have hReplay := targetCCZSharedUsePrefix_ofReplay G fallback split tracks π order
    (targetCCZInitialKeyState G.incomingPlace keys) raw hCount hGates φ (Fin.last 10) states hTrace
  change _ = nativeLocalUsePrefix split tracks ((states (Fin.last 10)).verifierState.member 0 0) 0 raw
    (targetCCZLocalBankPlace G.place) φ (Fin.last 10) at hReplay
  rw [hSelected] at hReplay
  have hConst := targetCCZSharedUsePrefix_eq_local G.place split tracks (fun _ => selected) selected
    (fun _ _ _ => rfl) raw hCount hGates φ (Fin.last 10)
  have hEqual := hConst.trans hReplay.symm
  let step (state : QState ambient) := targetCCZSharedUsePrefix G.place split tracks (fun _ => selected) raw hCount hGates
    state (Fin.last 10)
  have hLogical : logicalInstruction (.ccz (operand 0) (operand 1) (operand 2)) (fun b (_ : Unit) => logical b) =
      fun b (_ : Unit) => targetLogicalStateAt lam C (i.val+1) b := by
    funext b r
    cases r
    rw [targetLogicalStateAt_succ lam C i b,hGate]
  have hNormalized : bornWeight (targetLogicalStateAt lam C (i.val+1)) ≠ 0 := by
    rw [targetLogicalStateAt_weight]
    exact one_ne_zero
  have hNext : step φ = ambientPacketState after (fun a r =>
        encodeRegister v _ π outKeys (fun b (_ : Unit) => targetLogicalStateAt lam C (i.val+1) b) a () * ξ r) := by
    rw [hLogical] at hStep
    exact hEqual.trans hStep
  exact targetHistory_step_withResources after π outKeys (targetLogicalStateAt lam C (i.val+1)) hNormalized step φ future later
    (targetCCZSharedUsePrefix_factor G.place split tracks (fun _ => selected) raw hCount hGates φ future hFuture _)
    (targetCCZSharedUsePrefix_ignores G.place split tracks (fun _ => selected) raw hCount hGates φ later hRegion hPlain _)
    ⟨ξ,hNext⟩

end QSampVerif
