import Theorems.Lem_QSampVerif_CCZNativeIncomingDispatch
import Theorems.Lem_QSampVerif_ProtocolAuthenticatedHandoff
import Theorems.Lem_QSampVerif_ProtocolDistillationOrderTable

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- Interpret one original CCZ job block inside the accepted preparation
roster of the protocol. The layout uses the original tape, permutation,
terminal key log, and physical allocation without copying any packet. -/
noncomputable def protocolCCZPreparedLayout (lam : ℕ) (C : TargetCircuit) (boundary sourceRounds base ambient : ℕ)
    (tape : Str) (recorded : List Str) (before after : List PreparationTreeKind) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let plans := protocolRosterPlansFromTape lam C boundary tape
    protocolPreparationJobs lam C = cczGlobalJobs depth before after →
    base+mbqcPlanVertices plans ≤ ambient →
    ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum ≤ recorded.length →
      CCZGlobalPreparationLayout v depth ambient before after := by
  intro μ v depth plans hJobs hFit hKeys
  refine ⟨NativeMeasurement.protocolCoinPrecision μ,base,sourceRounds,protocolPrivatePermutation lam C boundary tape,
    protocolPreparationRunTapes lam C boundary tape,recorded,?_,?_,?_⟩
  · rw [← hJobs]
    exact (protocolPreparationRunTapes_length lam C boundary tape).symm
  · rw [← hJobs]
    exact hFit
  · rw [← hJobs]
    exact hKeys

/-- The instantiated layout has precisely the accepted selected roster
and the original key, permutation, and tape fields at the handoff. -/
theorem protocolCCZPreparedLayout_roster (lam : ℕ) (C : TargetCircuit) (boundary sourceRounds base ambient : ℕ)
    (tape : Str) (recorded : List Str) (before after : List PreparationTreeKind) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    ∀ (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
      (hFit : base+mbqcPlanVertices plans ≤ ambient)
      (hKeys : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ recorded.length),
      let P := protocolCCZPreparedLayout lam C boundary sourceRounds base ambient tape recorded before after hJobs hFit hKeys
      P.roster = preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
        (protocolPreparationRevealRows lam C boundary tape) copies recorded ∧
      P.π = protocolPrivatePermutation lam C boundary tape ∧
      P.tapes = protocolPreparationRunTapes lam C boundary tape ∧
      P.keys = recorded ∧ P.copies = copies ∧ P.plans = plans := by
  intro μ v depth plans copies hJobs hFit hKeys P
  have hPlans : P.plans = plans := by
    change preparationRosterPlans v depth (NativeMeasurement.protocolCoinPrecision μ)
      (protocolPrivatePermutation lam C boundary tape) (cczGlobalJobs depth before after)
      (protocolPreparationRunTapes lam C boundary tape) = plans
    rw [← hJobs]
    rfl
  have hCopies : P.copies = copies := by
    change mbqcVerifierCopies 0 0 sourceRounds P.plans = copies
    rw [hPlans]
  have hReveal : P.reveals = protocolPreparationRevealRows lam C boundary tape := by
    change preparationRosterRevealRows v depth (NativeMeasurement.protocolCoinPrecision μ)
      (protocolPrivatePermutation lam C boundary tape) (cczGlobalJobs depth before after)
      (protocolPreparationRunTapes lam C boundary tape) = _
    rw [← hJobs]
    rfl
  refine ⟨?_,rfl,rfl,rfl,hCopies,hPlans⟩
  change preparationSelectedRosterBank v base (cczGlobalJobs depth before after) P.reveals P.copies recorded = _
  rw [← hJobs,hReveal,hCopies]

/-- At each native node the request uses the original job number,
physical authentication width and addressed accepted roster. -/
theorem protocolCCZPreparedLayout_request (lam : ℕ) (C : TargetCircuit) (boundary sourceRounds base ambient : ℕ)
    (tape : Str) (recorded : List Str) (before after : List PreparationTreeKind) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    ∀ (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
      (hFit : base+mbqcPlanVertices plans ≤ ambient)
      (hKeys : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ recorded.length)
      (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      let P := protocolCCZPreparedLayout lam C boundary sourceRounds base ambient tape recorded before after hJobs hFit hKeys
      P.rosterRequest node member = tup [unary (cczNodeRosterBase (before.length+cczEvaluationJobs.length)
        (cczTreeNodeOrdinal node).val),unary (3*7^v),cczPublicMemberWord (member node),
        tup (preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
          (protocolPreparationRevealRows lam C boundary tape) copies recorded)] := by
  intro μ v depth plans copies hJobs hFit hKeys node member P
  have hRoster := (protocolCCZPreparedLayout_roster lam C boundary sourceRounds base ambient tape recorded before after
    hJobs hFit hKeys).1
  change P.roster = _ at hRoster
  unfold CCZGlobalPreparationLayout.rosterRequest CCZGlobalPreparationLayout.firstNodeJob
  rw [hRoster]

/-- Reconstruct the terminal key log in the original clipped verifier
view, in exactly the order used by `ProtocolAuthenticatedHandoffSpec`. -/
noncomputable def protocolCCZRecordedKeys (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary : ℕ) (tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) : List Str :=
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let sourceRounds := 2*N+1
  let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let m := mbqcPlanVertices plans
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let raw := (tr.take sourceRounds).map fun row => row.2.take (V.msgBound x)
  let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape raw
  let keys := rspMBQCKeyList log m (mbqcKeyTape tape sourceBits m)
  let masks := mbqcMaskTape tape sourceBits m
  let first := sourceRounds+mbqcPlanEdgeRounds plans
  (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map (mbqcTerminalKeyAt first copies keys masks V x tr)

/-- Matching clipping limits give the same original terminal key records. -/
theorem protocolCCZRecordedKeys_cap (S : QFHEScheme) (A B : ClassicalVerifier) (h : A.msgBound = B.msgBound)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) :
    protocolCCZRecordedKeys S A lam C boundary tape tr p = protocolCCZRecordedKeys S B lam C boundary tape tr p := by
  unfold protocolCCZRecordedKeys mbqcTerminalKeyAt MBQCCopyLayout.replay
  simp only [h]

/-- Terminal pads depend only on the completed preparation transcript. -/
theorem protocolCCZRecordedKeys_take (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary : ℕ) (tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) (stop : ℕ) :
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    sourceRounds+mbqcPlanEdgeRounds plans+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ stop →
    protocolCCZRecordedKeys S V lam C boundary tape (tr.take stop) p = protocolCCZRecordedKeys S V lam C boundary tape tr p := by
  intro plans sourceRounds copies hStop
  have hSource : 2*rspAttemptCount p.calibration p.modes.length p.defect+1 ≤ stop := by
    change sourceRounds ≤ stop
    omega
  simp only [protocolCCZRecordedKeys,List.take_take,Nat.min_eq_left hSource]
  apply List.map_congr_left
  intro i hi
  have hi' : i < (copies.map MBQCVerifierCopy.terminalRounds).sum := List.mem_range.mp hi
  have hBefore : sourceRounds+mbqcPlanEdgeRounds plans+i ≤ stop := by omega
  unfold mbqcTerminalKeyAt
  rw [List.take_take,show min (sourceRounds+mbqcPlanEdgeRounds plans+i) stop = _ from Nat.min_eq_left hBefore]

theorem protocolCCZRecordedKeys_length (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary : ℕ) (tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) :
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 sourceRounds (protocolRosterPlansFromTape lam C boundary tape)
    (protocolCCZRecordedKeys S V lam C boundary tape tr p).length = (copies.map MBQCVerifierCopy.terminalRounds).sum := by
  intro sourceRounds copies
  unfold protocolCCZRecordedKeys
  simp only [List.length_map,List.length_range]
  rfl

theorem protocolCCZRecordedKeys_width (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (boundary : ℕ) (tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) (d : Str)
    (h : d ∈ protocolCCZRecordedKeys S V lam C boundary tape tr p) : d.length = 2 := by
  unfold protocolCCZRecordedKeys at h
  obtain ⟨slot,_,rfl⟩ := List.mem_map.mp h
  rfl

/-- The accepted original handoff yields a globally placed CCZ layout
on the same prover core and the same authenticated terminal key log.
The serialized bank, permutation, and private tape remain the original
values needed by the next chronological verifier round. -/
theorem protocolCCZLayout_fromAuthenticatedHandoff {S : QFHEScheme}
    {config geometry offset physicalBase bank : Str → Str}
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (p : RSPPublicSetup) [NeZero p.side] (base ambient : ℕ) (before after : List PreparationTreeKind) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let raw := (tr.take sourceRounds).map fun row => row.2.take (V.msgBound x)
    let recorded := protocolCCZRecordedKeys S V lam C boundary tape tr p
    protocolPreparationJobs lam C = cczGlobalJobs depth before after →
    config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    offset x = unary boundary → physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    p.Valid → p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw = true →
    sourceRounds+mbqcPlanEdgeRounds plans+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ tr.length →
    ∃ P : CCZGlobalPreparationLayout v depth ambient before after,
      bank (V.view x tape tr) = tup [wireList (List.ofFn P.π),tup P.roster] ∧
      P.roster = preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
        (protocolPreparationRevealRows lam C boundary tape) copies recorded ∧
      P.π = protocolPrivatePermutation lam C boundary tape ∧ P.base = base ∧ P.sourceRounds = sourceRounds ∧
      P.tapes = protocolPreparationRunTapes lam C boundary tape ∧ P.keys = recorded ∧
      P.keys.length = (copies.map MBQCVerifierCopy.terminalRounds).sum ∧
      (∀ d ∈ P.keys, d.length = 2) ∧ P.copies = copies ∧ P.plans = plans := by
  intro x μ v depth boundary plans sourceRounds copies raw recorded hJobs hConfig hGeo hOffset hBase hFit
    hValid hModes hAccepted hFull
  have hLength : recorded.length = (copies.map MBQCVerifierCopy.terminalRounds).sum :=
    protocolCCZRecordedKeys_length S V lam C boundary tape tr p
  let P := protocolCCZPreparedLayout lam C boundary sourceRounds base ambient tape recorded before after
    hJobs hFit hLength.ge
  have hRoster := protocolCCZPreparedLayout_roster lam C boundary sourceRounds base ambient tape recorded before after
    hJobs hFit hLength.ge
  change P.roster = _ ∧ P.π = _ ∧ P.tapes = _ ∧ P.keys = _ ∧ P.copies = _ ∧ P.plans = _ at hRoster
  have hBank := hAuth V lam C tape tr p base ambient hConfig hGeo hOffset hBase hFit hValid hModes hAccepted hFull
  refine ⟨P,?_,hRoster.1,hRoster.2.1,rfl,rfl,hRoster.2.2.1,hRoster.2.2.2.1,?_,?_,hRoster.2.2.2.2⟩
  · rw [hRoster.1,hRoster.2.1]
    exact hBank
  · exact hLength
  · exact protocolCCZRecordedKeys_width S V lam C boundary tape tr p

/-- The preparation pair's exact context serialization retains both
this instantiated roster and the original private order tape. -/
theorem protocolCCZContext_ofAuthenticatedLayout (lam : ℕ) (C : TargetCircuit) (tape : Str) (view : Str)
    (offset bank context : Str → Str) {ambient : ℕ} {before after : List PreparationTreeKind} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let boundary := (offset x).length
    ∀ P : CCZGlobalPreparationLayout v depth ambient before after,
    offset x = unary boundary → bank view = tup [wireList (List.ofFn P.π),tup P.roster] →
    (∀ perm roster, offset x = unary boundary → bank view = tup [perm,tup roster] →
      context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
        tup roster,perm,tup ((protocolDistillationOrderTable lam C boundary tape).map fun bit => [bit])]) →
    context view = tup [preparationJobsCode (protocolPreparationJobs lam C),unary (4^depth),unary (7^v),
      tup P.roster,wireList (List.ofFn P.π),tup ((protocolDistillationOrderTable lam C boundary tape).map fun bit => [bit])] := by
  intro x μ v depth boundary P hOffset hBank hContext
  exact hContext _ _ hOffset hBank

end QSampVerif.TriorthogonalCCZ
