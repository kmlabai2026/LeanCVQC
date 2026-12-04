import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedGate
import Theorems.Lem_QSampVerif_ProtocolTargetClearFreshLoaded
import Theorems.Lem_QSampVerif_ProtocolTargetCCZStrictMass
import Theorems.Lem_QSampVerif_CCZNativeBareBranchSpectators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

abbrev TargetGateCCZCoreReference (v lam : ℕ) (C : TargetCircuit) (R : Type)
    (i : ℕ) (op : Fin 3 ↪ Fin (Width lam C)) :=
  (OutsideSelection op → Report v) × targetGatePastBasis v lam C R i

noncomputable instance targetGateCCZCoreReferenceFintype {lam : ℕ} {C : TargetCircuit}
    (v : ℕ) (R : Type) [Fintype R] (i : ℕ) (op : Fin 3 ↪ Fin (Width lam C)) :
    Fintype (TargetGateCCZCoreReference v lam C R i op) := by
  let site : Fintype (OutsideSelection op) :=
    Fintype.ofInjective (fun j : OutsideSelection op => j.val) Subtype.val_injective
  let remaining : Fintype (OutsideSelection op → Report v) :=
    @Pi.instFintype _ _ (Classical.decEq _) site (fun _ => inferInstance)
  exact @instFintypeProd _ _ remaining (targetGatePastBasisFintype v lam C R i)

/-- The bare CCZ input prepares the original magic column and focuses
the three actual operand packets of the arbitrary carried amplitude.
It is common to every private order and strict decoder refinement. -/
noncomputable def targetClearLoadedCCZBare {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (i : ℕ) (op : Fin 3 ↪ Fin (Width lam C)) (ψ : TargetGateLivePast v lam C R i → ℂ)
    (x : NativeUseBareRegister v 0 (TargetGateCCZCoreReference v lam C R i op)) : ℂ :=
  authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) (x.1 ∘ Fin.castAdd 3) *
    ψ ((selectedRegister op (Report v)).symm (x.1 ∘ Fin.natAdd 3,x.2.2.1),x.2.2.2)

/-- Opening the actual physical CCZ input bank puts its unused
alternative members and later resources in their original reference
coordinates. The bare six-packet input itself is shared. -/
theorem targetClearLoadedGate_cczInput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (b : UseDecodedRecord) (ψ : TargetGateLivePast v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) :
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen (orders i)
    let Ref := TargetCCZGateOutside v lam C R i op
    let project (r : Ref) : TargetGateCCZCoreReference v lam C R i op := (r.2.1,r.2.2.2)
    let other := targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen
    let future := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1))
    let bare (r : NativeUseBareRegister v 0 Ref) :=
      (other r.2.2.1 * future r.2.2.2.2.1) *
        targetClearLoadedCCZBare i op ψ (nativeUseBareMapRef v 0 project r)
    targetClearLoadedGate orders i ψ x =
      nativeUseFutureTensor v split tracks b 0 bare (targetGateCCZInput R i a d e hGate op split tracks selected x) := by
  intro op chosen selected Ref project other future bare
  let z := targetGateBoundaryOpen R i x
  let fresh : TargetCCZGateFreshBasis v := cast (targetGateFresh_ccz v i a d e hGate) z.2.1
  let state := targetGateCCZInput R i a d e hGate op split tracks selected x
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
  let magic := authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) fresh.1
  have hFresh : targetClearGateFresh v lam C orders i z.2.1 = magic * (prepared * other inactive) := by
    rw [targetClearGateFresh_ccz orders i a d e hGate]
    change magic * targetClearCCZAux (orders i) fresh.2 = _
    have hLoaded := targetClearCCZAux_loaded v split tracks (orders i) b (tail,inactive)
    change targetClearCCZAux (orders i) (E.symm (tail,inactive)) = prepared * other inactive at hLoaded
    rw [hAuxInput] at hLoaded
    rw [hLoaded]
  have hCore : targetClearLoadedCCZBare i op ψ
      (nativeUseBareMapRef v 0 project (nativeUseForgetFuture v split tracks 0 state)) =
      magic * ψ (z.1,z.2.2.2) := by
    change authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) (state.1 ∘ Fin.castAdd 3) *
      ψ ((selectedRegister op (Report v)).symm (state.1 ∘ Fin.natAdd 3,state.2.2.2.2.1),state.2.2.2.2.2.2) = _
    rw [hMagic,hLive,hRef]
    change magic * ψ ((selectedRegister op (Report v)).symm (selectedRegister op (Report v) z.1),z.2.2.2) = _
    rw [Equiv.symm_apply_apply]
  have h := targetClearLoadedGate_open R orders i ψ x
  change _ = (targetClearGateFresh v lam C orders i z.2.1 * future z.2.2.1) * ψ (z.1,z.2.2.2) at h
  rw [h,hFresh]
  change (magic * (prepared * other inactive) * future z.2.2.1) * ψ (z.1,z.2.2.2) =
    prepared * ((other inactive * future state.2.2.2.2.2.1) *
      targetClearLoadedCCZBare i op ψ (nativeUseBareMapRef v 0 project (nativeUseForgetFuture v split tracks 0 state)))
  rw [hCore,hRef]
  ac_rfl

end QSampVerif
