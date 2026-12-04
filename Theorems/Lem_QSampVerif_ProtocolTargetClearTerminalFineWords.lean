import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalTerminalRows
import Theorems.Lem_QSampVerif_NativePacketPlainTrajectory

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Start (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length
private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- All fine words read at the actual terminal clock, retaining the
per-packet coordinates imposed by the original schedule. -/
abbrev TargetTerminalFineWords (v lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin C.outW.length, Word v lam C (Start lam C+j.val)

private noncomputable def targetChronologicalTerminalFineBasis {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : TargetTerminalFineWords v lam C) :
    (TargetTerminalFineWords v lam C × targetChronologicalBasis v lam C R hOut split tracks
      (physicalReadPathEnd (Start lam C) C.outW.length)) ≃
      targetChronologicalBasis v lam C R hOut split tracks (Start lam C) :=
  let T := terminalReadWordsEquiv (Word v lam C) (Start lam C) C.outW.length
  let D := targetChronologicalTerminalReadChart (lam := lam) R hOut π split tracks
  (((Equiv.addRight mask).trans T).prodCongr (Equiv.refl _)).trans
    (terminalReadBasis (Start lam C) C.outW.length D).symm

/-- Evaluate one complete fine original terminal row at the fixed
physical shift, with the coherent unmeasured register still present. -/
noncomputable def targetChronologicalTerminalFineRow {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask raw : TargetTerminalFineWords v lam C)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks (Start lam C) → ℂ)
    (r : targetChronologicalBasis v lam C R hOut split tracks (physicalReadPathEnd (Start lam C) C.outW.length)) : ℂ :=
  ψ (targetChronologicalTerminalFineBasis R hOut π split tracks mask (raw,r))

/-- Summing all fine terminal rows at a fixed physical shift is
exactly the original terminal input mass. -/
theorem targetChronologicalTerminalFineRow_sum {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : TargetTerminalFineWords v lam C)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks (Start lam C) → ℂ) :
    (∑ raw : TargetTerminalFineWords v lam C,
      nativePlainMass (targetChronologicalTerminalFineRow R hOut π split tracks mask raw ψ)) = nativePlainMass ψ := by
  let L := targetChronologicalBasis v lam C R hOut split tracks
    (physicalReadPathEnd (Start lam C) C.outW.length)
  let : Fintype L := inferInstanceAs (Fintype (targetChronologicalBasis v lam C R hOut split tracks
    (physicalReadPathEnd (Start lam C) C.outW.length)))
  let E := targetChronologicalTerminalFineBasis R hOut π split tracks mask
  exact (Fintype.sum_prod_type (fun x : TargetTerminalFineWords v lam C × L => ‖ψ (E x)‖^2)).symm.trans
    (E.sum_comp (fun x => ‖ψ x‖^2))

/-- The absolute clear chronology agrees with its original fine
terminal row, including the exact absolute packet shifts. -/
theorem targetClearTimeline_terminalFineRow {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C)
    (q : ∀ j, Word v lam C j × Word v lam C j) (y : ∀ j, Word v lam C j)
    (χ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ) :
    let k := Start lam C
    let h := C.outW.length
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let flow := loadedClearTimeline U word χ
    flow (physicalReadPathEnd k h) = targetChronologicalTerminalFineRow R hOut π split tracks
      (fun j => (q (k+j.val)).1) (fun j => y (k+j.val)) (flow k) := by
  intro k h U word flow
  let B := targetChronologicalBasis v lam C R hOut split tracks
  let m := targetReadPadWidth v lam C
  let A (j : ℕ) (_ : Word v lam C j) : Finset (Word v lam C j) := Finset.univ
  let select (j : ℕ) : Word v lam C j := 0
  let saved (j : Fin h) : ↥(A (k+j.val) (select (k+j.val))) := ⟨y (k+j.val),Finset.mem_univ _⟩
  let Y := terminalReadOutcomesEquiv select A k h saved
  let tape := futureUseMasksEquiv m k h (fun j => q (k+j.val))
  let D := targetChronologicalTerminalReadChart (lam := lam) R hOut π split tracks
  have hTape : terminalReadShifted select A k h tape Y =
      terminalReadWordsEquiv (Word v lam C) k h (fun j => word (k+j.val)) :=
    terminalReadShifted_table select A k h (fun j => q (k+j.val)) saved
  have hU (j : ℕ) (ha : k ≤ j) (hb : j < k+h) (x : B j → ℂ) : U j *ᵥ x = x ∘ (D j ha hb).symm :=
    targetChronologicalTerminalPrepare_apply R hOut π split tracks (targetRefinedCCZMember b) b j ha hb x
  have hClear := loadedSuffixPlain_terminalReadBasis U select A k h D hU tape Y (flow k)
  have hReplay := loadedClearTimeline_suffix U select A word χ k h tape Y hTape
  change _ = flow (physicalReadPathEnd k h) at hReplay
  rw [← hReplay,hClear,hTape]
  rfl

end QSampVerif
