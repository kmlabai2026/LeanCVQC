import Theorems.Lem_QSampVerif_ProtocolTargetClearGateActualTimeline

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4450000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

private theorem terminalReadWordsEquiv_absolute_succ {D : ℕ → Type} (word : ∀ j, D j) (k h : ℕ) :
    terminalReadWordsEquiv D k (h+1) (fun j => word (k+j.val)) =
      (word k,terminalReadWordsEquiv D (k+1) h (fun j => word (k+1+j.val))) := by
  let e (j : Fin h) : k+j.succ.val = k+1+j.val := by simp only [Fin.val_succ]; omega
  change (word k,terminalReadWordsEquiv D (k+1) h
    (fun j => Equiv.cast (congrArg D (e j)) (word (k+j.succ.val)))) = _
  congr 1
  apply congrArg (terminalReadWordsEquiv D (k+1) h)
  funext j
  have castWord {a c : ℕ} (he : a = c) : Equiv.cast (congrArg D he) (word a) = word c := by
    cases he
    rfl
  exact castWord (e j)

/-- Gathering the same strict data gate by gate and following the
reduced branches reproduces the original absolute clear trajectory. -/
theorem targetClearTimeline_actualGateHistory {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (q : ∀ j, Label (targetReadPadWidth v lam C j)) (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (χ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ)
    (k n : ℕ) (hn : k+n ≤ Last lam C) (ψ : TargetGateLivePast v lam C R k → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let flow := loadedClearTimeline U word χ
    let last := physicalReadPathEnd k n
    let hLast : last ≤ Last lam C := by
      change physicalReadPathEnd k n ≤ Last lam C
      rwa [physicalReadPathEnd_eq_add]
    let hStart : k ≤ Last lam C := (Nat.le_add_right k n).trans hn
    let reads := targetClearActualGateReadAt π b output y hY
    let tape := terminalReadWordsEquiv (targetClearGateReadAt v lam C π) k n (fun j => reads (k+j.val))
    let pass := targetClearGateHistoryRow π split tracks (fun j => (q j).1) k n hn tape ψ
    flow (targetReadGateStart lam C k) = targetClearLoadedGate orders k ψ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks k hStart) →
    flow (targetReadGateStart lam C last) = targetClearLoadedGate orders last pass ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks last hLast) := by
  intro B U word flow last hLast hStart reads tape pass
  induction n generalizing k with
  | zero => exact id
  | succ n ih =>
    intro hInput
    let i : Fin (Last lam C) := ⟨k,by omega⟩
    let g := (compiledTargetWord lam C)[i]
    let row := targetClearActualGateRow π b output i g rfl y hY
    let next := targetClearGateBranch π split tracks i g rfl (fun j => (q j).1) row ψ
    have hNext : flow (targetReadGateStart lam C (k+1)) = targetClearLoadedGate orders (k+1) next ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (k+1) i.isLt) :=
      targetClearTimeline_actualGate R hOut π split tracks b output orders i (hOrder i) g rfl q y hY χ ψ hInput
    have hTape : tape = (reads k,terminalReadWordsEquiv (targetClearGateReadAt v lam C π) (k+1) n
        (fun j => reads (k+1+j.val))) :=
      terminalReadWordsEquiv_absolute_succ reads k n
    have hHead : Equiv.cast (targetClearGateReadAt_eq v lam C π i) (reads k) = row :=
      targetClearActualGateReadAt_valid π b output y hY i
    change flow (targetReadGateStart lam C last) =
      targetClearLoadedGate orders last (targetClearGateHistoryRow π split tracks (fun j => (q j).1)
        k (n+1) hn tape ψ) ∘ Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks last hLast)
    rw [hTape,targetClearGateHistoryRow,hHead]
    exact ih (k+1) (by omega) next hNext

end QSampVerif
