import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys
import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks
import Theorems.Lem_QSampVerif_ProtocolCCZFrontAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetRosterWire

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HNTest HonestSourceEval NativeMeasurement TrapCode

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationCoinWidths

/-- Later private tape ingredients use only bits at or after the stated
boundary, including the original hidden permutation and run disclosures. -/
theorem protocolPreparationPrivateData_eq_of_drop (lam : ℕ) (C : TargetCircuit) (start boundary : ℕ)
    (left right : Str) (hBoundary : start ≤ boundary) (hTape : left.drop start = right.drop start) :
    protocolPrivatePermutation lam C boundary left = protocolPrivatePermutation lam C boundary right ∧
    protocolPreparationRevealRows lam C boundary left = protocolPreparationRevealRows lam C boundary right ∧
    protocolPreparationReveal lam C boundary left = protocolPreparationReveal lam C boundary right ∧
    protocolDistillationOrderTable lam C boundary left = protocolDistillationOrderTable lam C boundary right := by
  have hBit (j : ℕ) (hj : boundary ≤ j) : left.getD j false = right.getD j false := by
    have h := congrArg (fun tape : Str => tape[j-start]?) hTape
    have hIndex : start+(j-start) = j := by omega
    simp only [List.getElem?_drop] at h
    rw [hIndex] at h
    simp only [List.getD_eq_getElem?_getD,h]
  have hPerm : protocolPermutationTape lam C boundary left = protocolPermutationTape lam C boundary right := by
    funext i
    exact hBit _ (Nat.le_add_right ..)
  have hTapeRuns : protocolPreparationRunTapes lam C boundary left = protocolPreparationRunTapes lam C boundary right := by
    unfold protocolPreparationRunTapes indexedTapeSegments
    apply congrArg List.tail
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    exact hBit _ (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · unfold protocolPrivatePermutation
    rw [hPerm]
  · unfold protocolPreparationRevealRows
    rw [hPerm,hTapeRuns]
  · unfold protocolPreparationReveal
    rw [hPerm,hTapeRuns]
  · unfold protocolDistillationOrderTable
    rw [hTapeRuns]

/-- Two accepted preparation histories with the same retained axes, labels,
and later clipped reports produce the same original retained bank. -/
theorem protocolCCZBank_eq_of_graphCoins {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : List (Str × Str)) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ left.length → front.rounds x ≤ right.length →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    ProtocolGraphCoinsEq lam C boundary sourceBits leftTape rightTape →
    protocolPrivatePermutation lam C boundary leftTape = protocolPrivatePermutation lam C boundary rightTape →
    protocolPreparationRevealRows lam C boundary leftTape = protocolPreparationRevealRows lam C boundary rightTape →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    bank (V.view x leftTape left) = bank (V.view x rightTape right) := by
  intro x boundary plans p N sourceBits sourceRounds log hGeo hBase hFit hLeft hRight hAcceptL hAcceptR
    hCoins hPerm hReveal hLog hRaw
  have hPlans : protocolRosterPlansFromTape lam C boundary rightTape = plans :=
    hCoins.plans.symm
  have hFitR : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary rightTape) ≤ ambient := by
    rwa [hPlans]
  obtain ⟨_,hL⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C leftTape left base ambient
    hGeo hBase hFit hLeft hAcceptL
  obtain ⟨_,hR⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C rightTape right base ambient
    hGeo hBase hFitR hRight hAcceptR
  have hRecord := protocolCCZRecordedKeys_eq_of_graphCoins S V lam C boundary leftTape rightTape left right p
    hCoins hLog hRaw
  let bankCode (tape : Str) (plan : List MBQCCopyPlan) (row : RSPPublicSetup) (tr : List (Str × Str)) :=
    tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),
      tup (preparationSelectedRosterBank (Nat.clog 3 ((protocolScale lam C.encode.length)^3)) base
        (protocolPreparationJobs lam C) (protocolPreparationRevealRows lam C boundary tape)
        (mbqcVerifierCopies 0 0 (2*rspAttemptCount row.calibration row.modes.length row.defect+1) plan)
        (protocolCCZRecordedKeys S V lam C boundary tape tr row))]
  have hLeftCode : bank (V.view x leftTape left) = bankCode leftTape plans p left := hL
  have hRightCode : bank (V.view x rightTape right) = bankCode rightTape plans p right := by
    let plan := protocolRosterPlansFromTape lam C boundary rightTape
    let q := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plan
    have hQ : q = p := congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
    have hEq : bank (V.view x rightTape right) = bankCode rightTape plan q right := hR
    exact hEq.trans (congrArg₂ (fun a b => bankCode rightTape a b right) hPlans hQ)
  rw [hLeftCode,hRightCode]
  simp only [bankCode,← hPerm,← hReveal,hRecord]

/-- Two accepted preparation histories with the same retained axes, labels,
and later clipped reports produce the same original retained bank. -/
theorem protocolCCZBank_eq_of_computationLabels {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : List (Str × Str)) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ left.length → front.rounds x ≤ right.length →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    sourceBits ≤ boundary → leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    bank (V.view x leftTape left) = bank (V.view x rightTape right) := by
  intro x boundary plans p N sourceBits sourceRounds log hGeo hBase hFit hLeft hRight hAcceptL hAcceptR
    hBoundary hTape hLog hRaw
  obtain ⟨hPerm,hReveal,_,_⟩ := protocolPreparationPrivateData_eq_of_drop lam C sourceBits boundary leftTape rightTape
    hBoundary hTape
  exact protocolCCZBank_eq_of_graphCoins hFront hAuth hCap lam C leftTape rightTape left right base ambient
    hGeo hBase hFit hLeft hRight hAcceptL hAcceptR
    (ProtocolGraphCoinsEq.of_drop lam C boundary sourceBits leftTape rightTape hBoundary hTape) hPerm hReveal hLog hRaw

/-- Equality of all original retained labels implies the same authenticated bank. -/
theorem protocolCCZBank_eq_of_retainedLabels {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : List (Str × Str)) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ left.length → front.rounds x ≤ right.length →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    sourceBits ≤ boundary → leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).retainedLabels = (log rightTape right).retainedLabels →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    bank (V.view x leftTape left) = bank (V.view x rightTape right) := by
  intro x boundary plans p N sourceBits sourceRounds log hGeo hBase hFit hLeft hRight hAcceptL hAcceptR hBoundary hTape hLog hRaw
  exact protocolCCZBank_eq_of_computationLabels hFront hAuth hCap lam C leftTape rightTape left right base ambient
    hGeo hBase hFit hLeft hRight hAcceptL hAcceptR hBoundary hTape
    (rspComputationLabels_eq_of_retainedLabels (log leftTape left) (log rightTape right) hLog) hRaw

/-- Two accepted preparation histories with the same completed source
log and later clipped reports produce the same original retained bank. -/
theorem protocolCCZBank_eq_of_sourceLog {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let sourceRounds := 2*N+1
    let log (tape : Str) (tr : List (Str × Str)) :=
      rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape ((tr.take sourceRounds).map fun row => row.2.take (V.msgBound x))
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ left.length → front.rounds x ≤ right.length →
    (front.output (front.view x leftTape (left.take (front.rounds x)))).isSome = true →
    (front.output (front.view x rightTape (right.take (front.rounds x)))).isSome = true →
    sourceBits ≤ boundary → leftTape.drop sourceBits = rightTape.drop sourceBits →
    log leftTape left = log rightTape right →
    (∀ j, sourceRounds ≤ j → ((left.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      ((right.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
    bank (V.view x leftTape left) = bank (V.view x rightTape right) := by
  intro x boundary plans p N sourceBits sourceRounds log hGeo hBase hFit hLeft hRight hAcceptL hAcceptR hBoundary hTape hLog hRaw
  exact protocolCCZBank_eq_of_retainedLabels hFront hAuth hCap lam C leftTape rightTape left right base ambient
    hGeo hBase hFit hLeft hRight hAcceptL hAcceptR hBoundary hTape (congrArg RSPAttemptLog.retainedLabels hLog) hRaw

/-- The CCZ typed controller receives the same run whenever the physical
roster, permutation, job list and order tape agree. -/
theorem NativeCCZRun.eq_of_serialized_bank {v depth ambient : ℕ}
    (R T : NativeCCZRun v depth ambient) (hJobs : R.jobs = T.jobs) (hOrders : R.orders = T.orders)
    (hBank : tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] =
      tup [wireList (List.ofFn (flatTrapPermutation T.π)),tup T.roster]) : R = T := by
  have h := tup_inj hBank
  have hPermCode : wireList (List.ofFn (flatTrapPermutation R.π)) = wireList (List.ofFn (flatTrapPermutation T.π)) :=
    congrArg List.head? h |> Option.some.inj
  have hRoster : R.roster = T.roster :=
    tup_inj (Option.some.inj (congrArg (fun l : List Str => l[1]?) h))
  have hPerm := preparationPermutation_eq_of_code hPermCode
  have hPi : R.π = T.π := by
    apply Equiv.ext
    intro x
    have hx := congrFun (congrArg Equiv.toFun hPerm) (finProdFinEquiv x)
    apply finProdFinEquiv.injective
    change finProdFinEquiv (R.π (finProdFinEquiv.symm (finProdFinEquiv x))) =
      finProdFinEquiv (T.π (finProdFinEquiv.symm (finProdFinEquiv x))) at hx
    simpa only [Equiv.symm_apply_apply] using hx
  cases R
  cases T
  dsimp only at hJobs hOrders hRoster hPi
  subst_vars
  rfl

/-- The original adaptive CCZ state reads only report cells after its
start, and the equal-length prefix controls the same completed rounds. -/
theorem NativeCCZRun.stateAt_congr_report_suffix {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (first cap : ℕ)
    (left right : List (Str × Str)) (hLen : left.length = right.length)
    (hRaw : ∀ j, first ≤ j → ((left.getD j ([],[])).2.take cap) = ((right.getD j ([],[])).2.take cap)) :
    R.stateAt split tracks first cap left = R.stateAt split tracks first cap right := by
  have hGet (tr : List (Str × Str)) (j : ℕ) : ((tr[j]?).map Prod.snd).getD [] = (tr.getD j ([],[])).2 := by
    rw [List.getD_eq_getElem?_getD]
    cases tr[j]? <;> rfl
  have hRead (r : ℕ) : ((((left[first+r]?).map Prod.snd).getD []).take cap) =
      ((((right[first+r]?).map Prod.snd).getD []).take cap) := by
    rw [hGet,hGet]
    exact hRaw _ (Nat.le_add_right ..)
  simp only [NativeCCZRun.stateAt,hLen,hRead]

end QSampVerif.TriorthogonalCCZ
