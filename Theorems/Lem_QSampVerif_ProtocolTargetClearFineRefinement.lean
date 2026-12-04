import Theorems.Lem_QSampVerif_ProtocolTargetClearRefinementRecover
import Theorems.Lem_QSampVerif_ProtocolTargetClearFineHistory

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- Gather an actual compatible absolute strict refinement on the
original gate clock and retain every terminal fine word. -/
noncomputable def targetClearFineHistoryOfAbsoluteWords {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (y : ∀ j, Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    TargetClearFineHistory v lam C π :=
  let read := targetClearActualGateReadAt π b output y hY
  (terminalReadWordsEquiv (targetClearGateReadAt v lam C π) 0 (Last lam C) (fun i => read (0+i.val)),
    fun j => y (Start lam C+j.val))

private theorem absoluteGateRead_cast {D : ℕ → Type} (f : ∀ j, D j) {j k : ℕ} (e : j = k) :
    Equiv.cast (congrArg D e) (f j) = f k := by
  cases e
  rfl

/-- Equality of the fine reduced histories forces equality of the
whole saved absolute word, across arbitrary differing private orders. -/
theorem targetClearFineHistoryOfAbsoluteWords_recover {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b d : TargetPadRefinement lam C) (u z : Qubits C.outW.length)
    (y w : ∀ j, Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b u ((targetReadRounds lam C)[j]?))
    (hW : ∀ j, j < (targetReadRounds lam C).length →
      w j ∈ targetRoundNativeAccept π d z ((targetReadRounds lam C)[j]?))
    (h : targetClearFineHistoryOfAbsoluteWords π b u y hY =
      targetClearFineHistoryOfAbsoluteWords π d z w hW) :
    ∀ j : Fin (targetReadRounds lam C).length, y j.val = w j.val := by
  let left := targetClearActualGateReadAt π b u y hY
  let right := targetClearActualGateReadAt π d z w hW
  let E := terminalReadWordsEquiv (targetClearGateReadAt v lam C π) 0 (Last lam C)
  have hGate : E (fun i => left (0+i.val)) = E (fun i => right (0+i.val)) := congrArg Prod.fst h
  have hRead (i : Fin (Last lam C)) : left i.val = right i.val := by
    let transport := Equiv.cast (congrArg (targetClearGateReadAt v lam C π) (Nat.zero_add i.val))
    exact (absoluteGateRead_cast left (Nat.zero_add i.val)).symm.trans
      ((congrArg transport (congrFun (E.injective hGate) i)).trans (absoluteGateRead_cast right (Nat.zero_add i.val)))
  have hG (i : Fin (Last lam C)) :
      targetClearActualGateRow π b u i (compiledTargetWord lam C)[i] rfl y hY =
      targetClearActualGateRow π d z i (compiledTargetWord lam C)[i] rfl w hW := by
    rw [← targetClearActualGateReadAt_valid π b u y hY i,← targetClearActualGateReadAt_valid π d z w hW i]
    exact congrArg (Equiv.cast (targetClearGateReadAt_eq v lam C π i)) (hRead i)
  exact targetClearActualRows_recoverWords π b d u z y w hY hW hG (congrFun (congrArg Prod.snd h))

end QSampVerif
