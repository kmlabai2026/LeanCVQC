import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInvariant

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout Distillation

/-- Each original preparation job lies in the initialization or one
compiled instruction's chronological interval. -/
theorem targetInstructionRosterBase_end (lam : ℕ) (C : TargetCircuit) :
    targetInstructionRosterBase lam C (compiledTargetWord lam C).length = (protocolPreparationJobs lam C).length := by
  unfold targetInstructionRosterBase protocolPreparationJobs preparationJobs
  rw [List.take_length,List.length_append,List.length_replicate,List.flatMap_map]
  rfl

/-- Assign an original noninitial roster job to its unique gate's
allocation. This uses the full original roster and absolute index. -/
theorem targetInstructionRosterInterval (lam : ℕ) (C : TargetCircuit)
    (j : Fin (protocolPreparationJobs lam C).length)
    (hInit : ambientWidth C.n (targetTicketBits lam C) ≤ j.val) :
    ∃! i : Fin (compiledTargetWord lam C).length,
      targetInstructionRosterBase lam C i.val ≤ j.val ∧ j.val < targetInstructionRosterBase lam C (i.val+1) := by
  let after (k : ℕ) := j.val < targetInstructionRosterBase lam C k
  have hEnd : after (compiledTargetWord lam C).length := by
    unfold after
    rw [targetInstructionRosterBase_end]
    exact j.isLt
  have hExists : ∃ k, after k := ⟨_,hEnd⟩
  have hNonzero : Nat.find hExists ≠ 0 := by
    intro hZero
    have h := Nat.find_spec hExists
    rw [hZero] at h
    exact (Nat.not_lt_of_ge hInit) h
  let k := Nat.find hExists-1
  have hk : k+1 = Nat.find hExists := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hNonzero)
  have hFit : k < (compiledTargetWord lam C).length := by
    have hEnd' := Nat.find_min' hExists hEnd
    rw [← hk] at hEnd'
    exact hEnd'
  have hStart : targetInstructionRosterBase lam C k ≤ j.val := by
    apply Nat.le_of_not_gt
    exact Nat.find_min hExists (hk ▸ Nat.lt_succ_self k)
  have hStop : j.val < targetInstructionRosterBase lam C (k+1) := hk.symm ▸ Nat.find_spec hExists
  refine ⟨⟨k,hFit⟩,⟨hStart,hStop⟩,?_⟩
  intro i hi
  apply Fin.ext
  rcases lt_trichotomy i.val k with h | h | h
  · exact (Nat.not_lt_of_ge ((targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)).trans hStart) hi.2).elim
  · exact h
  · exact (Nat.not_lt_of_ge ((targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)).trans hi.1) hStop).elim

/-- A CCZ block is indexed by its instruction in the original compiled
word, with the predicate complementary to the target H index. -/
abbrev TargetCCZIndex (lam : ℕ) (C : TargetCircuit) :=
  {i : Fin (compiledTargetWord lam C).length // ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false}

/-- The absolute original roster span allocated to one CCZ instruction. -/
def targetCCZRosterInterval {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C) (job : ℕ) : Prop :=
  targetInstructionRosterBase lam C i.val.val ≤ job ∧ job < targetInstructionRosterBase lam C (i.val.val+1)

theorem targetCCZRosterInterval_unique {lam : ℕ} {C : TargetCircuit} (i j : TargetCCZIndex lam C)
    (job : ℕ) (hi : targetCCZRosterInterval i job) (hj : targetCCZRosterInterval j job) : i = j := by
  apply Subtype.ext
  apply Fin.ext
  rcases lt_trichotomy i.val.val j.val.val with h | h | h
  · exact (Nat.not_lt_of_ge ((targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)).trans hj.1) hi.2).elim
  · exact h
  · exact (Nat.not_lt_of_ge ((targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)).trans hi.1) hj.2).elim


end QSampVerif
