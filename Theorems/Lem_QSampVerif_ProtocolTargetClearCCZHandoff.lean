import Theorems.Lem_QSampVerif_ProtocolTargetClearFreshLoaded
import Theorems.Lem_QSampVerif_ProtocolTargetClearGateState
import Theorems.Lem_QSampVerif_CCZUseHonestInput

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Opening an original clear CCZ boundary supplies the native six
working packets, the original active resource tensor, and the same
unopened and retired packets in its outside reference. -/
theorem targetClearGateState_cczInput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (b : UseDecodedRecord) (ξ : targetGatePastBasis v lam C R i → ℂ) (x : TargetGateBoundaryBasis v lam C R i) :
    let π := Equiv.refl (Positions v)
    let zero : Pad (Positions v) := ⟨0,0⟩
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen (orders i)
    let F := TargetGateOutside v lam C R i
    let Inactive := Fin 3 → GadgetMemberEndpoint 2 → Report v
    let Ref := TargetCCZGateOutside v lam C R i op
    let state := targetGateCCZInput R i a d e hGate op split tracks selected x
    let φ (l : Qubits (Width lam C)) (r : Inactive × F) :=
      targetLogicalStateAt lam C i l * (targetUseUnusedMembers π (fun _ => zero) chosen r.1 *
        (targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) r.2.1 * ξ r.2.2))
    let focus := focusSelectedRegister op π (fun _ => zero) φ
    let ψ (l : Qubits 6) (r : Ref) := (magicState (l 0,l 1,l 2) : ℂ) *
      focus ![l 3,l 4,l 5] (r.2.1,(r.1,r.2.2))
    targetClearGateState v lam C orders i ξ x = nativeUseClearBoundary v split tracks b 0 ψ state := by
  intro π zero op chosen selected F Inactive Ref state φ focus ψ
  let z := targetGateBoundaryOpen R i x
  let fresh : TargetCCZGateFreshBasis v := cast (targetGateFresh_ccz v i a d e hGate) z.2.1
  let packetInput := (z.1,fresh,z.2.2)
  let join : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hCoord := targetCCZSelectedRegisterInput_at v op split tracks selected packetInput
  change (∀ j : Fin 3, state.1 (join (Sum.inl j)) = fresh.1 j) ∧
    (∀ j : Fin 3, state.1 (join (Sum.inr j)) = z.1 (op j)) ∧
    state.2.2.2.2 = ((selectedRegister op (Report v) z.1).2,z.2.2) at hCoord
  have hMagic : state.1 ∘ Fin.castAdd 3 = fresh.1 := funext hCoord.1
  have hLive : state.1 ∘ Fin.natAdd 3 = z.1 ∘ op := funext hCoord.2.1
  have hRef := hCoord.2.2
  have hAux := targetCCZSelectedRegisterInput_resources v op split tracks selected packetInput
  let E := targetCCZLoadedAuxEquiv v split tracks selected
  let inactive := state.2.2.2.1
  let tail := state.2.1
  change (tail,inactive) = E fresh.2 at hAux
  have hAuxInput : E.symm (tail,inactive) = fresh.2 := by rw [hAux,E.symm_apply_apply]
  let prepared := nativeUseClearResourceTail v split tracks b 0 10 tail
  let other := targetUseUnusedMembers π (fun _ => zero) chosen inactive
  have hFresh : targetClearGateFresh v lam C orders i z.2.1 =
      authenticatedMagicColumn π (fun _ => zero) fresh.1 * (prepared * other) := by
    rw [targetClearGateFresh_ccz orders i a d e hGate]
    change authenticatedMagicColumn π (fun _ => zero) fresh.1 * targetClearCCZAux (orders i) fresh.2 = _
    have hLoaded := targetClearCCZAux_loaded v split tracks (orders i) b (tail,inactive)
    change targetClearCCZAux (orders i) (E.symm (tail,inactive)) = prepared * other at hLoaded
    rw [hAuxInput] at hLoaded
    rw [hLoaded]
  let δ (s : Bits) (r : Ref) := focus ![s.1,s.2.1,s.2.2] (r.2.1,(r.1,r.2.2))
  let r := state.2.2.2
  let q (j : Qubits 3) (t : Ref) := δ (j 0,j 1,j 2) t
  have hNative := encodeNativeUseInput π (fun _ => zero) δ state.1 r
  change encodeRegister v 6 π (fun _ => zero) ψ state.1 r =
    authenticatedMagicColumn π (fun _ => zero) (state.1 ∘ Fin.castAdd 3) *
      encodeRegister v 3 π (fun _ => zero) q (state.1 ∘ Fin.natAdd 3) r at hNative
  rw [hMagic,hLive] at hNative
  have hQ : (fun j (_ : Unit) => q j r) = fun j (_ : Unit) =>
      focus j ((selectedRegister op (Report v) z.1).2,(inactive,z.2.2)) := by
    funext j _
    have hBits : ![j 0,j 1,j 2] = j := funext fun p => by fin_cases p <;> rfl
    change focus ![j 0,j 1,j 2] (r.2.1,(inactive,r.2.2)) = _
    rw [hBits,show r.2 = ((selectedRegister op (Report v) z.1).2,z.2.2) from hRef]
  have hSlice : encodeRegister v 3 π (fun _ => zero) q (z.1 ∘ op) r =
      encodeRegister v 3 π (fun _ => zero) (fun j (_ : Unit) => q j r) (z.1 ∘ op) () := rfl
  have hSelect := encodeRegister_select op π (fun _ => zero) φ z.1 (inactive,z.2.2)
  change encodeRegister v (Width lam C) π (fun _ => zero) φ z.1 (inactive,z.2.2) =
    encodeRegister v 3 π (fun _ => zero) (fun j (_ : Unit) =>
      focus j ((selectedRegister op (Report v) z.1).2,(inactive,z.2.2))) (z.1 ∘ op) () at hSelect
  rw [hSlice,hQ,← hSelect] at hNative
  let next (t : F) := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) t.1 * ξ t.2
  let logical (c : Qubits (Width lam C)) (_ : Unit) := targetLogicalStateAt lam C i c
  let pending (t : Inactive × F) := targetUseUnusedMembers π (fun _ => zero) chosen t.1 * next t.2
  have hEncode := encodeRegister_mulRef v (Width lam C) π (fun _ => zero) logical
    (fun _ : Inactive × F => ()) pending z.1 (inactive,z.2.2)
  have hφ : φ = fun c t => pending t * logical c () := by
    funext c t
    exact mul_comm _ _
  rw [hφ,hEncode] at hNative
  have hOpen := targetClearGateState_open orders i ξ x
  change targetClearGateState v lam C orders i ξ x =
    encodeRegister v (Width lam C) π (fun _ => zero) (fun c t => logical c () * next t) z.1 z.2.2 *
      targetClearGateFresh v lam C orders i z.2.1 at hOpen
  have hOld := encodeRegister_mulRef v (Width lam C) π (fun _ => zero) logical (fun _ : F => ()) next z.1 z.2.2
  have hSwap : (fun c t => logical c () * next t) = fun c t => next t * logical c () := by
    funext c t
    exact mul_comm _ _
  rw [hOpen,hSwap,hOld,hFresh]
  change _ = (prepared * 1) * encodeRegister v 6 π (fun _ => zero) ψ state.1 r
  rw [mul_one,hNative]
  change (next z.2.2 * encodeRegister v (Width lam C) π (fun _ => zero) logical z.1 ()) *
        (authenticatedMagicColumn π (fun _ => zero) fresh.1 * (prepared * other)) =
    prepared * (authenticatedMagicColumn π (fun _ => zero) fresh.1 * ((other * next z.2.2) *
      encodeRegister v (Width lam C) π (fun _ => zero) logical z.1 ()))
  ac_rfl

end QSampVerif
