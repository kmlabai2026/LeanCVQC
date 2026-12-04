import Theorems.Lem_QSampVerif_ProtocolTargetClearCCZTimeline
import Theorems.Lem_QSampVerif_ProtocolTargetClearCCZHandoff
import Theorems.Lem_QSampVerif_ProtocolTargetClearCCZOutput

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Word (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- On the actual original CCZ window, accepted low-weight rows carry
forward the canonical compiled state. A first high-weight row hitting
any checked trap kills that same absolute clear trajectory. -/
theorem targetClearTimeline_cczStep {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (hOrder : orders i = b.order i) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (word : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (ψ₀ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ)
    (ξ : targetGatePastBasis v lam C R i → ℂ)
    (q : ∀ s : Fin 10, Word v s × Word v s) (y : ∀ s : Fin 10, Word v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup s)) :
    let k := targetReadGateStart lam C i.val
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let selected := targetRefinedCCZMember b
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let flow := loadedClearTimeline U word ψ₀
    let enter := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let close : B (k+10) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) := Equiv.cast
      ((congrArg B (targetChronologicalCCZSucc i a d e hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    let width (s : Fin 10) := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e s hGate)
    flow k = targetClearGateState v lam C orders i ξ ∘ enter →
    (∀ s : Fin 10, word (k+s.val) = Equiv.cast (congrArg NativeMeasuredWord (width s).symm) (y s+(q s).1)) →
    ((∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) →
      ∃ η : targetGatePastBasis v lam C R (i.val+1) → ℂ,
        flow (k+10) = targetClearGateState v lam C orders (i.val+1) η ∘ close) ∧
    (∀ s : Fin 10, (∀ j : Fin 10, j < s → nativeUseGroupLowWeight v (nativeUseLayerGroup j) (q j)) →
      ¬nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) (q s) → flow (k+s.val+1) = 0) := by
  intro k B selected U flow enter close width hEnter hWord
  let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
  let E := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e hGate
  let plain := Equiv.refl (Positions v)
  let zero : Pad (Positions v) := ⟨0,0⟩
  let chosen := useDecodedBit (b.ccz i).2.2
  let F := TargetGateOutside v lam C R i
  let Inactive := Fin 3 → GadgetMemberEndpoint 2 → Report v
  let Ref := TargetCCZGateOutside v lam C R i op
  let other := targetUseUnusedMembers plain (fun _ => zero) chosen
  let φ (l : Qubits (Width lam C)) (r : Inactive × F) :=
    targetLogicalStateAt lam C i l * (other r.1 *
      (targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) r.2.1 * ξ r.2.2))
  let focus := focusSelectedRegister op plain (fun _ => zero) φ
  let ψ (l : Qubits 6) (r : Ref) := (magicState (l 0,l 1,l 2) : ℂ) *
    focus ![l 3,l 4,l 5] (r.2.1,(r.1,r.2.2))
  have hInput : flow (k+0) = nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0 := by
    funext z
    have h := congrFun hEnter z
    change flow (k+0) z = targetClearGateState v lam C orders i ξ (enter z) at h
    rw [h]
    have hNative := targetClearGateState_cczInput R split tracks orders i a d e hGate (b.ccz i) ξ (enter z)
    change _ = nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ
      (targetGateCCZInput R i a d e hGate op split tracks (orderedNativeUseMembers chosen (orders i)) (enter z)) at hNative
    rw [hOrder] at hNative
    exact hNative.trans (congrArg (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ)
      (targetCCZChronologicalClearBasis_zero R hOut split tracks selected i a d e hGate z).symm)
  have hFlow (s : Fin 11) : flow (k+s.val) = targetChronologicalCCZClearTrajectory R hOut split tracks selected
      i a d e hGate π b q y (nativeUseClearBoundary v split tracks (b.ccz i) 0 ψ ∘ E 0) s := by
    have h := targetChronologicalCCZClearTimeline R hOut π split tracks b selected i a d e hGate word ψ₀ q y hWord s
    change flow (k+s.val) = targetChronologicalCCZClearTrajectory R hOut split tracks selected
      i a d e hGate π b q y (flow (k+0)) s at h
    rwa [hInput] at h
  constructor
  · intro hLow
    let retired := Equiv.cast (targetGateRetired_ccz v i a d e hGate)
    let η (r : targetGatePastBasis v lam C R (i.val+1)) :=
      let s := retired r.1
      (targetCCZPauliTrajectoryCoeff v split tracks π (b.ccz i) q y 10 * branchScale) *
        (nativeUseClearLower v tracks 3 s.1 * (other s.2 * ξ r.2))
    refine ⟨η,?_⟩
    funext z
    have h := congrFun (hFlow 10) z
    refine h.trans ?_
    have hNative := targetClearGateState_cczOutput R hOut π split tracks orders i a d e hGate b aux ξ q y hY hLow z
    refine hNative.trans ?_
    exact congrArg (targetClearGateState v lam C orders (i.val+1) η)
      (targetCCZChronologicalClearBasis_ten R hOut split tracks selected i a d e hGate z)
  · intro s hLow hTrap
    exact (hFlow s.succ).trans (targetChronologicalCCZClearTrajectory_firstTrapZero R hOut split tracks selected
      i a d e hGate π b q y ψ hY s hLow hTrap s.succ (Nat.lt_succ_self _))

end QSampVerif
