import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZRows
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZBoundary
import Theorems.Lem_QSampVerif_NativePacketPlainTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Word (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

theorem targetCCZChronologicalClearBasis_zero {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (Last lam C) → Fin 3 → Bool) (i : Fin (Last lam C)) (a d e : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (x : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val)) :
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let enter := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    targetCCZChronologicalClearBasis R hOut split tracks selected i a d e hGate 0 x =
      targetGateCCZInput R i a d e hGate op split tracks (selected i) (enter x) := by
  rfl

theorem targetCCZChronologicalClearBasis_ten {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin (Last lam C) → Fin 3 → Bool) (i : Fin (Last lam C)) (a d e : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (x : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+10)) :
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let output := targetGateCCZOutput R i a d e hGate op split tracks
    let close : targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+10) ≃
        TargetGateBoundaryBasis v lam C R (i.val+1) := Equiv.cast
      ((congrArg (targetChronologicalBasis v lam C R hOut split tracks) (targetChronologicalCCZSucc i a d e hGate).symm).trans
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt))
    output (targetCCZChronologicalClearBasis R hOut split tracks selected i a d e hGate 10 x) = close x := by
  intro op output close
  change output (output.symm (close x)) = close x
  exact output.apply_symm_apply _

/-- At each cut of the original ten-read CCZ window, the whole clear
word timeline equals the actual local chronological CCZ trajectory. -/
theorem targetChronologicalCCZClearTimeline {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (selected : Fin (Last lam C) → Fin 3 → Bool)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (word : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (ψ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ)
    (q : ∀ s : Fin 10, Word v s × Word v s) (y : ∀ s : Fin 10, Word v s) :
    let k := targetReadGateStart lam C i.val
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let flow := loadedClearTimeline U word ψ
    let width (s : Fin 10) := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e s hGate)
    (∀ s : Fin 10, word (k+s.val) = Equiv.cast (congrArg NativeMeasuredWord (width s).symm) (y s+(q s).1)) →
      ∀ s : Fin 11, flow (k+s.val) =
        targetChronologicalCCZClearTrajectory R hOut split tracks selected i a d e hGate π b q y (flow (k+0)) s := by
  intro k U flow width hWord s
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    unfold targetChronologicalCCZClearTrajectory
    rw [Fin.induction_succ]
    change (fun z => (U (k+s.val) *ᵥ flow (k+s.val)) (word (k+s.val),z)) = _
    change flow (k+s.val) = _ at ih
    rw [ih,hWord s]
    rfl

end QSampVerif
