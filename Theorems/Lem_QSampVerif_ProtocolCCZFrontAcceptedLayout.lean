import Theorems.Lem_QSampVerif_ProtocolCCZAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolFrontVerifier

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest NativeMeasurement

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

private theorem verifierCopies_terminalSizes (sourceRounds : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds =
      (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.terminalRounds := by
  apply List.ext_getElem
  · simp only [List.length_map,mbqcVerifierCopies_length]
  · intro j h₁ h₂
    have hj : j < plans.length := by simpa only [List.length_map] using h₂
    simp only [List.getElem_map]
    rw [mbqcVerifierCopies_at 0 0 sourceRounds plans j hj]
    rfl

/-- The preparation clock includes every original terminal key row. -/
theorem protocolCCZRecordedKeys_takeFront {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary tape)
    protocolCCZRecordedKeys S V lam C boundary tape (tr.take (front.rounds x)) p =
      protocolCCZRecordedKeys S V lam C boundary tape tr p := by
  intro x boundary p
  let plans := protocolRosterPlansFromTape lam C boundary tape
  have hRounds := (hFront lam C tape).2.2.2.2.2.2.1
  change front.rounds x = 2*rspAttemptCount p.calibration p.modes.length p.defect+1+
    mbqcPlanEdgeRounds plans+((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hRounds
  apply protocolCCZRecordedKeys_take
  rw [verifierCopies_terminalSizes,protocolRosterPlansFromTape_geometry]
  exact hRounds.ge

/-- The accepted original preparation verdict certifies the exact source
reports and the complete terminal record interval. -/
private theorem acceptedPreparationHandoffFacts {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let raw := (tr.take sourceRounds).map fun row => row.2.take (V.msgBound x)
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    front.rounds x ≤ tr.length →
    (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
    p.Valid ∧ offset x = unary boundary ∧
    config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] ∧
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw = true ∧
    sourceRounds+mbqcPlanEdgeRounds plans+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ tr.length := by
  intro x boundary plans p sourceRounds copies raw hRoundsFit hAccepted
  obtain ⟨_,_,_,hValid,hOffset,hConfig,hRounds,_,hFrontCap,hVerdict⟩ := hFront lam C tape
  have hOffset' : offset x = unary boundary := by
    change offset x = unary (offset x).length
    change offset x = unary (rspFrontPreparationOffset S p plans) at hOffset
    rw [hOffset]
    simp [unary]
  have hSize : (copies.map MBQCVerifierCopy.terminalRounds).sum =
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := by
    change ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum = _
    rw [verifierCopies_terminalSizes]
    exact congrArg (fun d => (d.map MBQCDimensions.terminalRounds).sum)
      (protocolRosterPlansFromTape_geometry lam C boundary tape)
  have hRounds' : front.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+(copies.map MBQCVerifierCopy.terminalRounds).sum := by
    rw [hSize]
    exact hRounds
  let past := tr.take (front.rounds x)
  have hPrefix : past.length = front.rounds x := by
    simp only [past,List.length_take,Nat.min_eq_left hRoundsFit]
  have hPrefixFull : sourceRounds+mbqcPlanEdgeRounds plans ≤ past.length := by
    rw [hPrefix,hRounds']
    omega
  have hSrcRounds : sourceRounds ≤ front.rounds x := by rw [hRounds']; omega
  have hTr : sourceRounds+mbqcPlanEdgeRounds plans+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ tr.length :=
    by rw [← hRounds']; exact hRoundsFit
  have : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  let prefixRaw := (past.take sourceRounds).map fun row => row.2.take p.messageCap
  have hRaw : prefixRaw = raw := by
    change ((tr.take (front.rounds x)).take sourceRounds).map (fun row : Str × Str => row.2.take p.messageCap) = _
    rw [List.take_take,Nat.min_eq_left hSrcRounds]
    change front.msgBound x = p.messageCap at hFrontCap
    exact congrArg (fun n => (tr.take sourceRounds).map fun row : Str × Str => row.2.take n)
      (hFrontCap.symm.trans (congrFun hCap x).symm)
  have hVerdictAt := (hVerdict past).2.2 hPrefixFull
  have hSrc : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw = true := by
    let passed := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape prefixRaw
    have hV : front.output (front.view x tape past) = if passed && _ then some [] else none := hVerdictAt
    change (front.output (front.view x tape past)).isSome = true at hAccepted
    rw [hV] at hAccepted
    have h : passed = true := by
      cases he : passed <;> simp [he] at hAccepted ⊢
    rw [← hRaw]
    exact h
  exact ⟨hValid,hOffset',hConfig,hSrc,hTr⟩

/-- The original accepted bank is available even when the compiled
circuit contains no native CCZ roots. -/
theorem protocolCCZBank_fromAcceptedFront {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let recorded := protocolCCZRecordedKeys S V lam C boundary tape tr p
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ tr.length →
    (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
    offset x = unary boundary ∧ bank (V.view x tape tr) =
      tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),
        tup (preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
          (protocolPreparationRevealRows lam C boundary tape) copies recorded)] := by
  intro x μ v boundary plans p sourceRounds copies recorded hGeo hBase hWires hRoundsFit hAccepted
  obtain ⟨hValid,hOffset,hConfig,hSrc,hTr⟩ := acceptedPreparationHandoffFacts hFront hCap lam C tape tr hRoundsFit hAccepted
  have : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) := rfl
  exact ⟨hOffset,hAuth V lam C tape tr p base ambient hConfig hGeo hOffset hBase hWires hValid hModes hSrc hTr⟩

/-- Once the preparation verdict passes, extending its transcript does
not alter the recovered bank of selected addresses and private pads. -/
theorem protocolCCZBank_takeFront {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let cut := front.rounds x
    let past := tr.take cut
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    cut ≤ tr.length → (front.output (front.view x tape past)).isSome = true →
    bank (V.view x tape past) = bank (V.view x tape tr) := by
  intro x plans cut past hGeo hBase hWires hLen hPass
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hPast : past.length = cut := by
    change (tr.take cut).length = cut
    rw [List.length_take,Nat.min_eq_left hLen]
  have hPass' : (front.output (front.view x tape (past.take cut))).isSome = true := by
    rw [List.take_of_length_le hPast.le]
    exact hPass
  have hKeys : protocolCCZRecordedKeys S V lam C (offset x).length tape past p =
      protocolCCZRecordedKeys S V lam C (offset x).length tape tr p :=
    protocolCCZRecordedKeys_takeFront hFront V lam C tape tr
  obtain ⟨_,hSmall⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape past base ambient
    hGeo hBase hWires hPast.ge hPass'
  obtain ⟨_,hFull⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape tr base ambient hGeo hBase hWires hLen hPass
  rw [hSmall,hFull,hKeys]

/-- A passing original `front` verdict gives the same globally placed
CCZ preparation on every longer transcript of the shared verifier.
All private keys come from the terminal rows of that same transcript. -/
theorem protocolCCZLayout_fromAcceptedFront {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (base ambient : ℕ)
    (before after : List PreparationTreeKind) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let recorded := protocolCCZRecordedKeys S V lam C boundary tape tr p
    protocolPreparationJobs lam C = cczGlobalJobs depth before after →
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ tr.length →
    (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
    ∃ P : CCZGlobalPreparationLayout v depth ambient before after,
      bank (V.view x tape tr) = tup [wireList (List.ofFn P.π),tup P.roster] ∧
      P.roster = preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
        (protocolPreparationRevealRows lam C boundary tape) copies recorded ∧
      P.π = protocolPrivatePermutation lam C boundary tape ∧ P.base = base ∧ P.sourceRounds = sourceRounds ∧
      P.tapes = protocolPreparationRunTapes lam C boundary tape ∧ P.keys = recorded ∧
      P.keys.length = (copies.map MBQCVerifierCopy.terminalRounds).sum ∧
      (∀ d ∈ P.keys, d.length = 2) ∧ P.copies = copies ∧ P.plans = plans := by
  intro x μ v depth boundary plans p sourceRounds copies recorded hJobs hGeo hBase hWires hRoundsFit hAccepted
  obtain ⟨hValid,hOffset',hConfig,hSrc,hTr⟩ := acceptedPreparationHandoffFacts hFront hCap lam C tape tr hRoundsFit hAccepted
  have : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) := rfl
  exact protocolCCZLayout_fromAuthenticatedHandoff hAuth V lam C tape tr p base ambient before after
    hJobs hConfig hGeo hOffset' hBase hWires hValid hModes hSrc hTr

end QSampVerif.TriorthogonalCCZ
