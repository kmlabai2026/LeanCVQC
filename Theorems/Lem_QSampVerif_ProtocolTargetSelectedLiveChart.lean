import Theorems.Lem_QSampVerif_ProtocolTargetSelectedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardSuccessor

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The original H table update changes exactly the selected logical
slot to the second original prepared endpoint of the physical schedule. -/
theorem targetSelectedLiveChart_hadamard {v depth lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : Fin (Last lam C)) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (old : RegisterKeys v (Width lam C)) (key : Pad (Positions v))
    (hChart : ∀ r j, global (chart.place (r,j)) = input.liveAt selected i.val (r,j))
    (hFresh : ∀ j, global (targetHadamardResourceAddress v depth lam C i q hGate (1,j)) =
      input.hadamard ⟨i,by rw [hGate]; rfl⟩ (1,j)) :
    ∃ next : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C),
      (chart.rows global old).set q.val
        (targetLivePacket (fun j => global (targetHadamardResourceAddress v depth lam C i q hGate (1,j))) key) =
        next.rows global (Function.update old q key) ∧
      ∀ r j, global (next.place (r,j)) = input.liveAt selected (i.val+1) (r,j) := by
  obtain ⟨next,hWant,hKeep,hRows⟩ := targetHadamardLiveSuccessor i q hGate chart global
  refine ⟨next,hRows old key,?_⟩
  intro r j
  rw [input.liveAt_hadamard selected i q hGate (r,j)]
  by_cases h : q = r
  · subst r
    rw [if_pos rfl]
    exact (congrArg global (hWant j)).trans (hFresh j)
  · rw [if_neg h]
    exact (congrArg global (hKeep r (Ne.symm h) j)).trans (hChart r j)

/-- Replacing the original selected CCZ operands yields the same next
physical table in the pure command schedule and in the typed replay. -/
theorem targetSelectedLiveChart_ccz {v depth lam ambient cut : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : TargetCCZIndex lam C) (operands : Fin 3 ↪ Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz (operands 0) (operands 1) (operands 2))
    (next : LivePreparedRoster v depth (Width lam C) cut (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (hWritten : ∀ r j, global (next.place (operands r,j)) = input.survivors i (fun g => selected (i,g)) (r,j))
    (hKept : ∀ r, (∀ t, operands t ≠ r) → ∀ j,
      global (next.place (r,j)) = input.liveAt selected i.val.val (r,j)) :
    ∀ r j, global (next.place (r,j)) = input.liveAt selected (i.val.val+1) (r,j) := by
  intro r j
  rw [input.liveAt_ccz selected i operands hGate]
  by_cases h : ∃ t, operands t = r
  · obtain ⟨t,rfl⟩ := h
    rw [TargetSelectedPhysicalInput.writeCCZ_written]
    exact hWritten t j
  · rw [TargetSelectedPhysicalInput.writeCCZ,dif_neg h]
    exact hKept r (fun t ht => h ⟨t,ht⟩) j

end QSampVerif
