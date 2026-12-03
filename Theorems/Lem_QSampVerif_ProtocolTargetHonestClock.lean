import Theorems.Lem_QSampVerif_ProtocolTargetReplayFromView

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout

/-- The real verifier replay clock sees every previous gate and no later
gate at each literal native cut of the currently executed word. -/
theorem targetCompletedLogicalGates_atRead (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (relative : ℕ)
    (hRead : relative < (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length) :
    targetCompletedLogicalGates lam C (targetReadGateStart lam C i.val+relative) = i.val := by
  cases hGate : (compiledTargetWord lam C)[i] with
  | h q =>
    have hLen : relative = 0 := by simpa only [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,
      List.length_singleton,Nat.lt_one_iff] using hRead
    rw [hLen,Nat.add_zero]
    unfold targetCompletedLogicalGates
    rw [targetReadRound_hadamard lam C i q hGate]
  | ccz a b c =>
    have hLen : relative < 10 := by
      simpa only [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] using hRead
    unfold targetCompletedLogicalGates
    rw [targetReadRound_ccz lam C i a b c ⟨relative,hLen⟩ hGate]

/-- Each native gate boundary yields the exact number of completed
compiled instructions, including after the final gate and with no outputs. -/
theorem targetCompletedLogicalGates_atBoundary (lam : ℕ) (C : TargetCircuit)
    (i : Fin ((compiledTargetWord lam C).length+1)) :
    targetCompletedLogicalGates lam C (targetReadGateStart lam C i.val) = i.val := by
  by_cases h : i.val < (compiledTargetWord lam C).length
  · let g : Fin (compiledTargetWord lam C).length := ⟨i.val,h⟩
    rw [← Nat.add_zero (targetReadGateStart lam C i.val)]
    apply targetCompletedLogicalGates_atRead lam C g
    cases (compiledTargetWord lam C)[g] <;>
      simp only [PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,
        TargetReadRound.gateRounds_ccz,List.length_singleton,List.length_ofFn] <;> decide
  · have hLast : i.val = (compiledTargetWord lam C).length := by have := i.isLt; omega
    rw [hLast]
    by_cases hOut : 0 < (targetTerminalWires lam C).length
    · let j : Fin (targetTerminalWires lam C).length := ⟨0,hOut⟩
      have hj := targetReadRound_terminal lam C j
      change (targetReadRounds lam C)[targetReadGateStart lam C (compiledTargetWord lam C).length+0]? = _ at hj
      unfold targetCompletedLogicalGates
      rw [Nat.add_zero] at hj
      rw [hj]
    · apply targetCompletedLogicalGates_after
      rw [targetReadRounds_length_eq]
      omega

/-- All terminal readouts see the full compiled live table, including
after the last report and when the output list is empty. -/
theorem targetCompletedLogicalGates_terminal (lam : ℕ) (C : TargetCircuit) (relative : ℕ)
    (h : targetReadGateStart lam C (compiledTargetWord lam C).length ≤ relative) :
    targetCompletedLogicalGates lam C relative = (compiledTargetWord lam C).length := by
  by_cases hEnd : (targetReadRounds lam C).length ≤ relative
  · exact targetCompletedLogicalGates_after lam C relative hEnd
  · have hLength := targetReadRounds_length_eq lam C
    let j : Fin (targetTerminalWires lam C).length :=
      ⟨relative-targetReadGateStart lam C (compiledTargetWord lam C).length,by omega⟩
    have hAt := targetReadRound_terminal lam C j
    rw [show targetReadGateStart lam C (compiledTargetWord lam C).length+j.val = relative from Nat.add_sub_of_le h] at hAt
    unfold targetCompletedLogicalGates
    rw [hAt]

end QSampVerif
