import Theorems.Lem_QSampVerif_ProtocolTargetClearGateRefinementRows
import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedHadamardBoundary
import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedCCZBranch

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 5200000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

private theorem targetClearGate_inverse_shift {n w : ℕ} (e : n = w) (y q : NativeMeasuredWord n) :
    Equiv.cast (congrArg NativeMeasuredWord e.symm)
      (Equiv.cast (congrArg NativeMeasuredWord e) y+Equiv.cast (congrArg NativeMeasuredWord e) q) = y+q := by
  cases e
  rfl

private theorem targetClearGate_at_cast {B : ℕ → Type} (flow : ∀ j, B j → ℂ)
    {k j : ℕ} (h : k = j) {A : Type} (E : B k = A) (ψ : A → ℂ)
    (hEdge : flow j = ψ ∘ Equiv.cast ((congrArg B h.symm).trans E)) :
    flow k = ψ ∘ Equiv.cast E := by
  cases h
  exact hEdge

/-- One actual original compiled gate consumes the exact chronological
clear rows, using the same decoded record and shifted Fourier word
that its reduced strict branch retains. -/
theorem targetClearTimeline_actualGate {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (i : Fin (Last lam C)) (hOrder : orders i = b.order i)
    (g : RealInstr (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g)
    (q : ∀ j, Label (targetReadPadWidth v lam C j)) (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (χ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ)
    (ψ : TargetGateLivePast v lam C R i → ℂ) :
    let k := targetReadGateStart lam C i.val
    let selected := targetRefinedCCZMember b
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let flow := loadedClearTimeline U word χ
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let F := targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt
    let row := targetClearActualGateRow π b output i g hGate y hY
    let pass := targetClearGateBranch π split tracks i g hGate (fun j => (q j).1) row ψ
    flow k = targetClearLoadedGate orders i ψ ∘ E →
    flow (targetReadGateStart lam C (i.val+1)) = targetClearLoadedGate orders (i.val+1) pass ∘ Equiv.cast F := by
  intro k selected U word flow E F row pass hInput
  let B := targetChronologicalBasis v lam C R hOut split tracks
  cases g with
  | h wire =>
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let w := (targetStrictHadamardGateRow π b output i wire hGate y hY).val +
      targetHadamardGateMask i wire hGate (fun j => (q j).1)
    have hW : Equiv.cast (congrArg NativeMeasuredWord width.symm) w = word k :=
      targetClearGate_inverse_shift width (y k) (q k).1
    let nextClock := targetChronologicalHadamardSucc i wire hGate
    have hStep := targetClearLoadedGate_hadamardRow R hOut π split tracks b selected orders i wire hGate ψ w
    have hAt : flow (k+1) = targetClearLoadedGate orders (i.val+1) pass ∘
        Equiv.cast ((congrArg B nextClock.symm).trans F) := by
      change (fun z => (U k *ᵥ flow k) (word k,z)) = _
      rw [hInput,← hW]
      exact hStep
    exact targetClearGate_at_cast flow nextClock F _ hAt
  | ccz a d e =>
    let width (j : Fin 10) := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e j hGate)
    let mask := targetCCZGateMask i a d e hGate (fun j => (q j).1)
    let rows := targetStrictCCZGateRows π b output i a d e hGate y hY
    let T := (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10).symm rows
    let Y : ∀ j, NativeMeasuredWord ((nativeUseLayerGroup j).width v) :=
      nativePacketAbsoluteWords (fun t : Fin 10 => (T t).val)
    let qLocal (j : Fin 10) : Label ((nativeUseLayerGroup j).width v) := (mask j,0)
    have hW (j : Fin 10) : word (k+j.val) =
        Equiv.cast (congrArg NativeMeasuredWord (width j).symm) (Y j+(qLocal j).1) := by
      have hY₁ : Y j.val = Equiv.cast (congrArg NativeMeasuredWord (width j)) (y (k+j.val)) :=
        targetStrictCCZGateRows_table π b output i a d e hGate y hY j
      have hQ₁ : (qLocal j).1 = Equiv.cast (congrArg NativeMeasuredWord (width j)) (q (k+j.val)).1 := by
        unfold qLocal mask targetCCZGateMask
        rw [dif_pos j.isLt]
      rw [hY₁,hQ₁]
      exact (targetClearGate_inverse_shift (width j) (y (k+j.val)) (q (k+j.val)).1).symm
    have h := targetChronologicalCCZClearTimeline R hOut π split tracks b selected i a d e hGate word χ
      qLocal (fun j => Y j) hW 10
    change flow (k+10) = targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e hGate
      π b qLocal (fun j => Y j) (flow k) 10 at h
    rw [hInput] at h
    let nextClock := targetChronologicalCCZSucc i a d e hGate
    have hStep := targetClearLoadedGate_cczBranch R hOut π split tracks orders b i a d e hGate hOrder mask rows ψ
    have hAt : flow (k+10) = targetClearLoadedGate orders (i.val+1) pass ∘
        Equiv.cast ((congrArg B nextClock.symm).trans F) := h.trans hStep
    exact targetClearGate_at_cast flow nextClock F _ hAt

end QSampVerif
