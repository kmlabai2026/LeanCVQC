import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZBudget
import Theorems.Lem_QSampVerif_ProtocolTargetCCZBareTrajectoryRows
import Theorems.Lem_QSampVerif_ProtocolTargetClearCCZReducedTimeline

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev W (v j : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v j)

/-- For every strict CCZ refinement the reduced gate branch is exactly
the original ten-read carried clear trajectory. The incoming live
state need not have followed a low-weight trajectory. -/
theorem targetClearLoadedGate_cczBranch {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (orders : ℕ → Fin 3 → Bool) (b : TargetPadRefinement lam C)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (hOrder : orders i = b.order i) (mask : ∀ j, W v j)
    (y : NativeUseBareBranchWords v π (b.ccz i) 0 10) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let k := targetReadGateStart lam C i.val
    let start := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let close : B (k+10) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
      Equiv.cast ((congrArg B (targetChronologicalCCZSucc i a d e hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    let table := (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10).symm y
    let Y := nativePacketAbsoluteWords (fun j : Fin 10 => (table j).val)
    targetChronologicalCCZClearTrajectory R hOut split tracks (targetRefinedCCZMember b) i a d e hGate π b
      (fun j => (mask j,0)) (fun j => Y j) (targetClearLoadedGate orders i ψ ∘ start) 10 =
      targetClearLoadedGate orders (i.val+1)
        (targetClearLoadedCCZGateBranch π split tracks i a d e hGate mask (b.ccz i) y ψ) ∘ close := by
  intro B k start close table Y
  let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
  let Ref := TargetCCZGateOutside v lam C R i op
  let : Fintype Ref := targetCCZGateOutsideFintype v R i op
  let selected := targetRefinedCCZMember b
  let chosen := useDecodedBit (b.ccz i).2.2
  let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e hGate
  let project (r : Ref) : TargetGateCCZCoreReference v lam C R i op := (r.2.1,r.2.2.2)
  let other := targetUseUnusedMembers (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) chosen
  let future := targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1))
  let refAmp (r : Ref) := other r.1 * future r.2.2.1
  let core := targetClearLoadedCCZBare i op ψ
  let lifted (x : NativeUseBareRegister v 0 Ref) := refAmp x.2.2 * core (nativeUseBareMapRef v 0 project x)
  have hSelected : selected i = orderedNativeUseMembers chosen (orders i) := by
    rw [hOrder]
    rfl
  have hInput : targetClearLoadedGate orders i ψ ∘ start =
      nativeUseFutureTensor v split tracks (b.ccz i) 0 lifted ∘ E 0 := by
    funext z
    have hE := targetCCZChronologicalClearBasis_zero R hOut split tracks selected i a d e hGate z
    change E 0 z = targetGateCCZInput R i a d e hGate op split tracks (selected i) (start z) at hE
    change targetClearLoadedGate orders i ψ (start z) =
      nativeUseFutureTensor v split tracks (b.ccz i) 0 lifted (E 0 z)
    rw [hE,hSelected]
    exact targetClearLoadedGate_cczInput R split tracks orders i a d e hGate (b.ccz i) ψ (start z)
  rw [hInput]
  have hFlow := targetChronologicalCCZClearTrajectory_future R hOut π split tracks selected i a d e hGate b
    (fun j => (mask j,0)) (fun j => Y j) lifted 10
  let word (j : Fin 10) := Y j+mask j
  change _ = nativeUseFutureTensor v split tracks (b.ccz i) 10
    (targetCCZBareTrajectory v split tracks π (b.ccz i) word lifted 10) ∘ E 10 at hFlow
  rw [hFlow]
  have hRef :
      targetCCZBareTrajectory v split tracks π (b.ccz i) word lifted 10 =
        fun x => refAmp x.2.2 * targetCCZBareTrajectory v split tracks π (b.ccz i) word core 10
          (nativeUseBareMapRef v 10 project x) :=
    targetCCZBareTrajectory_mulRef v split tracks π (b.ccz i) word project refAmp core 10
  have hBranch : targetCCZBareTrajectory v split tracks π (b.ccz i) word core 10 =
      nativeUseBareBranchMatrix v split tracks π (b.ccz i) mask 0 10 (by decide) y *ᵥ core :=
    targetCCZBareTrajectory_branchMatrix v split tracks π (b.ccz i) mask y core
  rw [hRef,hBranch]
  funext z
  let row := nativeUseBareBranchMatrix v split tracks π (b.ccz i) mask 0 10 (by decide) y *ᵥ core
  let pass := targetClearLoadedGate orders (i.val+1) (targetClearLoadedCCZReturn i a d e hGate chosen row)
  have hOutRow := targetClearLoadedGate_cczOutput R split tracks orders i a d e hGate (b.ccz i) row (E 10 z)
  change _ = pass (close z)
  refine hOutRow.trans ?_
  exact congrArg pass (targetCCZChronologicalClearBasis_ten R hOut split tracks selected i a d e hGate z)

end QSampVerif
