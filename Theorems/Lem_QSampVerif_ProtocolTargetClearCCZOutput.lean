import Theorems.Lem_QSampVerif_ProtocolTargetClearGateState
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZRows
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPads

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Word (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- The original final CCZ chart puts the compiled live packets back
in their named slots and carries the lower and unopened members. -/
theorem targetGateCCZOutput_retained {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin (Last lam C))
    (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (x : NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i
      (targetCCZOperandEmbedding lam C i ![a,d,e] hGate))) :
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let z := targetGateCCZOutput R i a d e hGate op split tracks x
    let retired := Equiv.cast (targetGateRetired_ccz v i a d e hGate)
    z.1 = (selectedRegister op (Report v)).symm (x.1,x.2.2.2.2.1) ∧
    z.2.1 = x.2.2.2.2.2.1 ∧ retired z.2.2.1 = (x.2.2.1,x.2.2.2.1) ∧
    z.2.2.2 = x.2.2.2.2.2.2 := by
  intro op z retired
  exact ⟨rfl,rfl,retired.apply_symm_apply _,rfl⟩

/-- The completed original low-weight CCZ clear trajectory has the
canonical next compiled logical state. Its exact lower and unopened
coordinates become the new coherent retired history. -/
theorem targetClearGateState_cczOutput {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (b : TargetPadRefinement lam C) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R i → ℂ) (q : ∀ s : Fin 10, Word v s × Word v s) (y : ∀ s : Fin 10, Word v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let chosen := useDecodedBit (b.ccz i).2.2
    let selected := targetRefinedCCZMember b
    let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e hGate
    let plain := Equiv.refl (Positions v)
    let zero : Pad (Positions v) := ⟨0,0⟩
    let F := TargetGateOutside v lam C R i
    let Inactive := Fin 3 → GadgetMemberEndpoint 2 → Report v
    let Ref := TargetCCZGateOutside v lam C R i op
    let retired := Equiv.cast (targetGateRetired_ccz v i a d e hGate)
    let other := targetUseUnusedMembers plain (fun _ => zero) chosen
    let grow (r : targetGatePastBasis v lam C R (i.val+1)) :=
      let s := retired r.1
      (targetCCZPauliTrajectoryCoeff v split tracks π (b.ccz i) q y 10 * branchScale) *
        (nativeUseClearLower v tracks 3 s.1 * (other s.2 * ξ r.2))
    let φ (l : Qubits (Width lam C)) (r : Inactive × F) :=
      targetLogicalStateAt lam C i l * (other r.1 *
        (targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) r.2.1 * ξ r.2.2))
    let focus := focusSelectedRegister op plain (fun _ => zero) φ
    let ψ (l : Qubits 6) (r : Ref) := (magicState (l 0,l 1,l 2) : ℂ) *
      focus ![l 3,l 4,l 5] (r.2.1,(r.1,r.2.2))
    ∀ z : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+10),
      targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e hGate π b q y
        (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) 10 z =
      targetClearGateState v lam C orders (i.val+1) grow
        (targetGateCCZOutput R i a d e hGate op split tracks (E 10 z)) := by
  intro op chosen selected E plain zero F Inactive Ref retired other grow φ focus ψ z
  let x := E 10 z
  let u := targetGateCCZOutput R i a d e hGate op split tracks x
  let live := (selectedRegister op (Report v)).symm (x.1,x.2.2.2.2.1)
  let future := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1))
  let logical (l : Qubits (Width lam C)) (_ : Unit) := targetLogicalStateAt lam C (i.val+1) l
  let refAmp (r : Inactive × F) := other r.1 * (future r.2.1 * ξ r.2.2)
  have hNext : logicalInstruction (.ccz a d e) φ = fun l r => refAmp r * logical l () := by
    funext l r
    simp only [φ,logical,targetLogicalStateAt_succ lam C i l,hGate,logicalInstruction,refAmp]
    split <;> ring
  have hLive := targetChronologicalCCZClearTrajectory_compiled R hOut split tracks selected i a d e hGate
    π b aux q y φ hY hLow z
  change _ = (targetCCZPauliTrajectoryCoeff v split tracks π (b.ccz i) q y 10 * branchScale) *
    (nativeUseClearLower v tracks 3 x.2.2.1 * encodeRegister v (Width lam C) plain (fun _ => zero)
      (logicalInstruction (.ccz a d e) φ) live (x.2.2.2.1,x.2.2.2.2.2)) at hLive
  rw [hNext,encodeRegister_mulRef] at hLive
  rw [hLive]
  obtain ⟨hu,hFuture,hPast,hOld⟩ := targetGateCCZOutput_retained R split tracks i a d e hGate x
  change u.1 = live at hu
  change u.2.1 = x.2.2.2.2.2.1 at hFuture
  change retired u.2.2.1 = (x.2.2.1,x.2.2.2.1) at hPast
  change u.2.2.2 = x.2.2.2.2.2.2 at hOld
  change _ = encodeRegister v (Width lam C) plain (fun _ => zero) logical u.1 () * (future u.2.1 * grow u.2.2)
  unfold grow refAmp
  rw [hu,hFuture,hPast,hOld]
  dsimp only
  ac_rfl

end QSampVerif
