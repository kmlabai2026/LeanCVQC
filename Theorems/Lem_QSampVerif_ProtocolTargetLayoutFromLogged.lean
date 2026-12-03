import Theorems.Lem_QSampVerif_ProtocolCCZRunFromLogged
import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The logged preparation produces a typed target layout even when its
labels came from a substituted source channel. -/
noncomputable def targetLayoutFromLogged (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary sourceRounds base ambient : ℕ) (tape keyTape maskTape : Str) (tr : List (Str × Str)) (log : RSPAttemptLog)
    (hWires : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary tape) ≤ ambient) :
    TargetAcceptedLayout (Nat.clog 3 ((protocolScale lam C.encode.length)^3))
      (Nat.clog 2 (((protocolScale lam C.encode.length)^3)+2*(8*protocolScale lam C.encode.length)+1)) ambient lam C := by
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let initial := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
  let first := sourceRounds+mbqcPlanEdgeRounds plans
  let keys := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
    (mbqcTerminalKeyAt first copies initial maskTape V x tr)
  refine ⟨protocolCoinPrecision (protocolScale lam C.encode.length),base,sourceRounds,protocolPrivatePermutation lam C boundary tape,
    protocolPreparationRunTapes lam C boundary tape,keys,(protocolPreparationRunTapes_length lam C boundary tape).symm,
    hWires,?_,?_⟩
  · change (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length
    simp only [keys,List.length_map,List.length_range,le_refl]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact Nat.le_refl 2

/-- The logged CCZ and target controllers share the same physical roster
and hidden permutation, and their jobs have the original target order. -/
theorem targetLayoutFromLogged_agrees_ccz (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary sourceRounds base ambient : ℕ) (tape keyTape maskTape : Str) (tr : List (Str × Str)) (log : RSPAttemptLog)
    (hWires : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary tape) ≤ ambient) :
    let B := targetLayoutFromLogged V lam C boundary sourceRounds base ambient tape keyTape maskTape tr log hWires
    let R := nativeCCZRunFromLogged V lam C boundary sourceRounds base ambient tape keyTape maskTape tr log hWires
    B.perm = flatTrapPermutation R.π ∧ R.roster = B.roster ∧
      R.jobs = protocolPreparationJobs lam C ∧ R.orders = protocolDistillationOrderTable lam C boundary tape := by
  intro B R
  have hPerm : flatTrapPermutation R.π = B.perm := by
    apply Equiv.ext
    intro i
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let E : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
    let perm := protocolPrivatePermutation lam C boundary tape
    change E (E.symm (perm (E (E.symm i)))) = perm i
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hRoster : R.roster = B.roster := by
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let x := commonInput lam C
    let jobs := protocolPreparationJobs lam C
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let initial := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    let first := sourceRounds+mbqcPlanEdgeRounds plans
    let keys := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt first copies initial maskTape V x tr)
    let perm := protocolPrivatePermutation lam C boundary tape
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let reveals := protocolPreparationRevealRows lam C boundary tape
    let roster := preparationSelectedRosterBank v base jobs reveals copies keys
    have hCCZ : R.roster = roster := rfl
    have hPlans : preparationRosterPlans v depth (protocolCoinPrecision μ) perm jobs tapes = plans := rfl
    have hReveal : preparationRosterRevealRows v depth (protocolCoinPrecision μ) perm jobs tapes = reveals := rfl
    rw [hCCZ]
    unfold TargetAcceptedLayout.roster
    dsimp only [B,targetLayoutFromLogged]
    rw [hPlans,hReveal]
  have hJobs : R.jobs = protocolPreparationJobs lam C := rfl
  have hOrders : R.orders = protocolDistillationOrderTable lam C boundary tape := rfl
  exact ⟨hPerm.symm,hRoster,hJobs,hOrders⟩

/-- Retained labels suffice for the target chart and thus for inspecting
the packet addresses and preparing its live-table initializer. -/
theorem targetLayoutFromLogged_eq_of_retainedLabels (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary sourceRounds base ambient : ℕ) (tape keyTape maskTape : Str) (tr : List (Str × Str))
    (left right : RSPAttemptLog) (h : left.retainedLabels = right.retainedLabels)
    (hWires : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary tape) ≤ ambient) :
    targetLayoutFromLogged V lam C boundary sourceRounds base ambient tape keyTape maskTape tr left hWires =
      targetLayoutFromLogged V lam C boundary sourceRounds base ambient tape keyTape maskTape tr right hWires := by
  unfold targetLayoutFromLogged
  simp only [rspMBQCKeyList_eq_of_retainedLabels left right _ keyTape h]

end QSampVerif.HNTest.NativeMeasurement
