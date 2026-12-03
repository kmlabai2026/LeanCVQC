import Theorems.Lem_QSampVerif_ProtocolCCZRunFromFront
import Theorems.Lem_QSampVerif_ProtocolLoggedHandoffExact
import Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ NativeMeasurement
attribute [local irreducible] protocolScale

/-- Construct the typed Section 10 controller from a terminal key table.
The original source tape and decryption are immaterial to this chart. -/
noncomputable def nativeCCZRunFromTerminalKeys (lam : ℕ) (C : TargetCircuit)
    (boundary sourceRounds base ambient : ℕ) (tape : Str) (keys : List Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    base+mbqcPlanVertices plans ≤ ambient →
    (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length →
    (∀ w ∈ keys,w.length ≤ 2) → NativeCCZRun v depth ambient := by
  intro μ v depth plans copies hWires hLength hDigits
  let jobs := protocolPreparationJobs lam C
  let roster := preparationSelectedRosterBank v base jobs (protocolPreparationRevealRows lam C boundary tape) copies keys
  let order := protocolDistillationOrderTable lam C boundary tape
  let perm := protocolPrivatePermutation lam C boundary tape
  let E : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
  let π : Equiv.Perm (Positions v) := (E.trans perm).trans E.symm
  have hOrder : order.length = roster.length := by
    simp only [order,protocolDistillationOrderTable,List.length_map,protocolPreparationRunTapes_length]
    simp only [roster,preparationSelectedRosterBank,List.length_map,List.length_range,jobs]
  refine ⟨jobs,roster,π,order,hOrder,?_⟩
  intro j
  have hm : (cczRootJobIndices jobs)[j] ∈ cczRootJobIndices jobs := List.getElem_mem j.isLt
  obtain ⟨before,after,hJobs,hIndex⟩ := preparationCCZRoot_hasBlock _ depth _ _ hm
  let P := protocolCCZPreparedLayout lam C boundary sourceRounds base ambient tape keys before after hJobs hWires hLength
  have hRoster : P.roster = roster :=
    (protocolCCZPreparedLayout_roster lam C boundary sourceRounds base ambient tape keys before after
      hJobs hWires hLength).1
  exact ⟨before,after,P,hJobs,hIndex,hRoster,hDigits⟩

theorem nativeCCZRunFromTerminalKeys_context (lam : ℕ) (C : TargetCircuit)
    (boundary sourceRounds base ambient : ℕ) (tape : Str) (keys : List Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let jobs := protocolPreparationJobs lam C
    ∀ (hWires : base+mbqcPlanVertices plans ≤ ambient)
      (hLength : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
      (hDigits : ∀ w ∈ keys,w.length ≤ 2),
      let R := nativeCCZRunFromTerminalKeys lam C boundary sourceRounds base ambient tape keys hWires hLength hDigits
      R.jobs = jobs ∧
      R.roster = preparationSelectedRosterBank v base jobs (protocolPreparationRevealRows lam C boundary tape) copies keys ∧
      flatTrapPermutation R.π = protocolPrivatePermutation lam C boundary tape ∧
      R.orders = protocolDistillationOrderTable lam C boundary tape ∧
      R.horizon = protocolCCZDistillationRounds lam C := by
  intro μ v plans copies jobs hWires hLength hDigits R
  have hPerm : flatTrapPermutation R.π = protocolPrivatePermutation lam C boundary tape := by
    apply Equiv.ext
    intro i
    let E : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
    let perm := protocolPrivatePermutation lam C boundary tape
    change E (E.symm (perm (E (E.symm i)))) = perm i
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  refine ⟨rfl,rfl,hPerm,rfl,?_⟩
  change (cczRootJobIndices jobs).length *
      cczDistillationNodes (Nat.clog 2 (μ^3+2*(8*μ)+1)) * cczDistillationNodeRounds = protocolCCZDistillationRounds lam C
  rw [cczRootJobIndices_length,Nat.mul_assoc]
  rfl

/-- The decoded terminal keys for a known source log determine the
counterfactual CCZ continuation on the original physical roster. -/
noncomputable def nativeCCZRunFromLogged (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary sourceRounds base ambient : ℕ) (tape keyTape maskTape : Str) (tr : List (Str × Str)) (log : RSPAttemptLog)
    (hWires : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary tape) ≤ ambient) :
    NativeCCZRun (Nat.clog 3 ((protocolScale lam C.encode.length)^3))
      (Nat.clog 2 (((protocolScale lam C.encode.length)^3)+2*(8*protocolScale lam C.encode.length)+1)) ambient :=
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let initial := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
  let first := sourceRounds+mbqcPlanEdgeRounds plans
  let keys := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
    (mbqcTerminalKeyAt first copies initial maskTape V x tr)
  nativeCCZRunFromTerminalKeys lam C boundary sourceRounds base ambient tape keys hWires
    (by simp only [keys,List.length_map,List.length_range]; exact le_rfl)
    (by intro w hw; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw; exact Nat.le_refl 2)

/-- A changed source history with the same chronological labels leaves
the entire typed Section 10 controller unchanged. -/
theorem nativeCCZRunFromLogged_eq_of_retainedLabels (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary sourceRounds base ambient : ℕ) (tape keyTape maskTape : Str) (tr : List (Str × Str))
    (left right : RSPAttemptLog) (h : left.retainedLabels = right.retainedLabels)
    (hWires : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary tape) ≤ ambient) :
    nativeCCZRunFromLogged V lam C boundary sourceRounds base ambient tape keyTape maskTape tr left hWires =
      nativeCCZRunFromLogged V lam C boundary sourceRounds base ambient tape keyTape maskTape tr right hWires := by
  unfold nativeCCZRunFromLogged
  simp only [rspMBQCKeyList_eq_of_retainedLabels left right _ keyTape h]

end QSampVerif.HNTest
