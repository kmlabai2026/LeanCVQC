import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZ
import Theorems.Lem_QSampVerif_ProtocolTargetClearCCZOutput

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Reconstruct the next live column from the reduced CCZ survivor,
holding the unused physical members in the coherent retired register. -/
noncomputable def targetClearLoadedCCZReturn {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (chosen : Fin 3 → Bool)
    (φ : NativeUseBareRegister v 10 (TargetGateCCZCoreReference v lam C R i
      (targetCCZOperandEmbedding lam C i ![a,d,e] hGate)) → ℂ)
    (z : TargetGateLivePast v lam C R (i.val+1)) : ℂ :=
  let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
  let live := selectedRegister op (Report v) z.1
  let retired := Equiv.cast (targetGateRetired_ccz v i a d e hGate) z.2.1
  targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen retired.2 *
    φ (live.1,retired.1,live.2,z.2.2)

/-- The completed reduced branch closes the original whole-gate chart
with the same future-bank amplitude and its actual retired output. -/
theorem targetClearLoadedGate_cczOutput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (b : UseDecodedRecord)
    (φ : NativeUseBareRegister v 10 (TargetGateCCZCoreReference v lam C R i
      (targetCCZOperandEmbedding lam C i ![a,d,e] hGate)) → ℂ)
    (x : NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i
      (targetCCZOperandEmbedding lam C i ![a,d,e] hGate))) :
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let chosen := useDecodedBit b.2.2
    let Ref := TargetCCZGateOutside v lam C R i op
    let project (r : Ref) : TargetGateCCZCoreReference v lam C R i op := (r.2.1,r.2.2.2)
    let other := targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen
    let future := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1))
    let bare (r : NativeUseBareRegister v 10 Ref) :=
      (other r.2.2.1 * future r.2.2.2.2.1) * φ (nativeUseBareMapRef v 10 project r)
    nativeUseFutureTensor v split tracks b 10 bare x =
      targetClearLoadedGate orders (i.val+1) (targetClearLoadedCCZReturn i a d e hGate chosen φ)
        (targetGateCCZOutput R i a d e hGate op split tracks x) := by
  intro op chosen Ref project other future bare
  let z := targetGateCCZOutput R i a d e hGate op split tracks x
  let retired := Equiv.cast (targetGateRetired_ccz v i a d e hGate)
  obtain ⟨hLive,hFuture,hRetired,hPast⟩ := targetGateCCZOutput_retained R split tracks i a d e hGate x
  change z.1 = (selectedRegister op (Report v)).symm (x.1,x.2.2.2.2.1) at hLive
  change z.2.1 = x.2.2.2.2.2.1 at hFuture
  change retired z.2.2.1 = (x.2.2.1,x.2.2.2.1) at hRetired
  change z.2.2.2 = x.2.2.2.2.2.2 at hPast
  have hFocus : selectedRegister op (Report v) z.1 = (x.1,x.2.2.2.2.1) := by
    rw [hLive,Equiv.apply_symm_apply]
  change 1 * ((other x.2.2.2.1 * future x.2.2.2.2.2.1) *
      φ (x.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2)) =
    future z.2.1 * (other (retired z.2.2.1).2 *
      φ ((selectedRegister op (Report v) z.1).1,(retired z.2.2.1).1,
        (selectedRegister op (Report v) z.1).2,z.2.2.2))
  rw [one_mul,hFuture,hRetired,hFocus,hPast]
  ac_rfl

/-- Retiring the unused members preserves the reduced clear mass. -/
theorem targetClearLoadedCCZReturn_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (chosen : Fin 3 → Bool)
    (φ : NativeUseBareRegister v 10 (TargetGateCCZCoreReference v lam C R i
      (targetCCZOperandEmbedding lam C i ![a,d,e] hGate)) → ℂ) :
    nativePlainMass (targetClearLoadedCCZReturn i a d e hGate chosen φ) = nativePlainMass φ := by
  let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
  let focus := selectedRegister op (Report v)
  let retired := Equiv.cast (targetGateRetired_ccz v i a d e hGate)
  let Inactive := Fin 3 → GadgetMemberEndpoint 2 → Report v
  let B := NativeUseBareRegister v 10 (TargetGateCCZCoreReference v lam C R i op)
  let : Fintype Inactive := inferInstanceAs (Fintype (Fin 3 → GadgetMemberEndpoint 2 → Report v))
  let : Fintype B := inferInstanceAs (Fintype (NativeUseBareRegister v 10 (TargetGateCCZCoreReference v lam C R i op)))
  let E : TargetGateLivePast v lam C R (i.val+1) ≃ Inactive × B :=
    { toFun := fun z => ((retired z.2.1).2,(focus z.1).1,(retired z.2.1).1,(focus z.1).2,z.2.2)
      invFun := fun x => (focus.symm (x.2.1,x.2.2.2.1),retired.symm (x.2.2.1,x.1),x.2.2.2.2)
      left_inv := by rintro ⟨a,l,r⟩; simp only [Equiv.symm_apply_apply,Prod.mk.eta]
      right_inv := by rintro ⟨w,a,l,r,s⟩; simp only [Equiv.apply_symm_apply] }
  let other := targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen
  change nativePlainMass ((fun x : Inactive × B => other x.1 * φ x.2) ∘ E) = _
  rw [nativePlainMass_comp_equiv]
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [norm_mul,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
  rw [targetUseUnusedMembers_weight,one_mul]

end QSampVerif
