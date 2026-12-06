import Theorems.Lem_QSampVerif_ProtocolGroupedSourceCCZBank

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- Compare the retained terminal pad rows in each disclosed job and
leaf position. Other rows of the original terminal tape are unrestricted. -/
def PreparationSelectedTerminalKeysEq (v : ℕ) (jobs : List PreparationTreeKind)
    (reveals : List PreparationRevealRow) (copies : List MBQCVerifierCopy)
    (left right : List Str) : Prop :=
  ∀ i < jobs.length, ∀ j ∈ (reveals.getD i ([],[])).2,
    let first := mbqcTerminalKeyIndex copies (preparationRevealCopyOffset reveals i+j) 0
    let count := (jobs.getD i .zero).resourceRows v
    (left.drop first).take count = (right.drop first).take count

theorem PreparationSelectedTerminalKeysEq.roster {v : ℕ} {jobs : List PreparationTreeKind}
    {reveals : List PreparationRevealRow} {copies : List MBQCVerifierCopy} {left right : List Str}
    (h : PreparationSelectedTerminalKeysEq v jobs reveals copies left right) (base : ℕ) :
    preparationSelectedRosterBank v base jobs reveals copies left =
      preparationSelectedRosterBank v base jobs reveals copies right := by
  unfold preparationSelectedRosterBank
  apply List.map_congr_left
  intro i hi
  apply congrArg tup
  unfold preparationSelectedRunBank
  apply List.map_congr_left
  intro j hj
  unfold preparationSelectedResourceRecord
  dsimp only
  rw [h i (List.mem_range.mp hi) j hj]

namespace TriorthogonalCCZ

open HNTest NativeMeasurement

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- Equality of the actual serialized selected terminal rows gives the
same authenticated wire and pad bank at both accepted preparation cuts. -/
theorem protocolCCZBank_of_selectedTerminalKeys {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) (base ambient : ℕ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ left.length → front.rounds x ≤ right.length →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    leftTape.drop boundary = rightTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    ∃ perm roster, roster.length = jobs.length ∧
      bank (V.view x leftTape left) = tup [perm,tup roster] ∧
      bank (V.view x rightTape right) = tup [perm,tup roster] := by
  intro x boundary plans p copies jobs reveals v hGeo hBase hFit hLeft hRight hAcceptL hAcceptR hTape hPads
  have hPlans : protocolRosterPlansFromTape lam C boundary rightTape = plans :=
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl hTape).symm
  obtain ⟨hPerm,hReveal,_,_⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl hTape
  have hFitR : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary rightTape) ≤ ambient := by
    rwa [hPlans]
  obtain ⟨_,hL⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C leftTape left base ambient
    hGeo hBase hFit hLeft hAcceptL
  obtain ⟨_,hR⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C rightTape right base ambient
    hGeo hBase hFitR hRight hAcceptR
  let bankCode (tape : Str) (plan : List MBQCCopyPlan) (row : RSPPublicSetup) (tr : Transcript) :=
    tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),
      tup (preparationSelectedRosterBank v base jobs (protocolPreparationRevealRows lam C boundary tape)
        (mbqcVerifierCopies 0 0 (2*rspAttemptCount row.calibration row.modes.length row.defect+1) plan)
        (protocolCCZRecordedKeys S V lam C boundary tape tr row))]
  have hLeftCode : bank (V.view x leftTape left) = bankCode leftTape plans p left := hL
  have hRightCode : bank (V.view x rightTape right) = bankCode rightTape plans p right := by
    let plan := protocolRosterPlansFromTape lam C boundary rightTape
    let q := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plan
    have hQ : q = p := congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
    have hEq : bank (V.view x rightTape right) = bankCode rightTape plan q right := hR
    exact hEq.trans (congrArg₂ (fun a b => bankCode rightTape a b right) hPlans hQ)
  let perm := wireList (List.ofFn (protocolPrivatePermutation lam C boundary leftTape))
  let roster := preparationSelectedRosterBank v base jobs reveals copies (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
  refine ⟨perm,roster,by simp only [roster,preparationSelectedRosterBank,List.length_map,List.length_range],hLeftCode,?_⟩
  rw [hRightCode]
  simp only [bankCode,← hPerm,← hReveal]
  exact congrArg (fun rows => tup [perm,tup rows]) (hPads.roster base).symm

end TriorthogonalCCZ

end QSampVerif
