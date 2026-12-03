import Theorems.Lem_QSampVerif_ProtocolCCZFrontAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolCCZRun
import Theorems.Lem_QSampVerif_ProtocolCCZCompactCommands

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ NativeMeasurement

attribute [local irreducible] protocolScale

private theorem activeLayout_of_roster {v depth ambient base width : ℕ}
    {before after otherBefore otherAfter : List PreparationTreeKind}
    (L : CCZGlobalPreparationLayout v depth ambient before after)
    (P : CCZGlobalPreparationLayout v depth ambient otherBefore otherAfter)
    (hJobs : cczGlobalJobs depth before after = cczGlobalJobs depth otherBefore otherAfter)
    (hPosition : before.length = otherBefore.length) (hRoster : L.roster = P.roster)
    (hBase : P.base = base) (hWidth : mbqcPlanVertices P.plans = width) :
    ∃ Q : CCZGlobalPreparationLayout v depth ambient before after,
      Q.base = base ∧ mbqcPlanVertices Q.plans = width ∧ L.place = Q.place := by
  let block := gatePreparationJobs (cczDistillationNodes depth) true
  have hLists : before ++ (block ++ after) = otherBefore ++ (block ++ otherAfter) := by
    simpa only [cczGlobalJobs,List.append_assoc,block] using hJobs
  have hBefore : before = otherBefore := by
    have he := congrArg (List.take before.length) hLists
    rw [List.take_append_of_le_length le_rfl,List.take_length,hPosition,
      List.take_append_of_le_length le_rfl,List.take_length] at he
    exact he
  subst otherBefore
  have hAfter : after = otherAfter := List.append_cancel_left (List.append_cancel_left hLists)
  subst otherAfter
  exact ⟨P,hBase,hWidth,L.place_eq_of_roster P hRoster⟩

/-- Every root of the native CCZ runtime comes from the original accepted
front records, with its exact hidden permutation and original order tape. -/
theorem nativeCCZRun_fromAcceptedFront {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (base ambient : ℕ) :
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
    let jobs := protocolPreparationJobs lam C
    let roster := preparationSelectedRosterBank v base jobs (protocolPreparationRevealRows lam C boundary tape) copies recorded
    let order := protocolDistillationOrderTable lam C boundary tape
    let perm := protocolPrivatePermutation lam C boundary tape
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    front.rounds x ≤ tr.length → (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
    ∃ R : NativeCCZRun v depth ambient,
      R.jobs = jobs ∧ R.roster = roster ∧ flatTrapPermutation R.π = perm ∧ R.orders = order ∧
      R.horizon = protocolCCZDistillationRounds lam C ∧
      offset x = unary boundary ∧ bank (V.view x tape tr) = tup [wireList (List.ofFn perm),tup roster] ∧
      R.HasActiveLayout base (mbqcPlanVertices plans) := by
  intro x μ v depth boundary plans p sourceRounds copies recorded jobs roster order perm
    hGeo hBase hWires hRounds hAccepted
  let E : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
  let π : Equiv.Perm (Positions v) := (E.trans perm).trans E.symm
  have hPi : flatTrapPermutation π = perm := by
    apply Equiv.ext
    intro i
    change E (E.symm (perm (E (E.symm i)))) = perm i
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hLength : order.length = roster.length := by
    simp only [order,protocolDistillationOrderTable,List.length_map,protocolPreparationRunTapes_length]
    simp [roster,preparationSelectedRosterBank,jobs]
  have hLayout (j : Fin (cczRootJobIndices jobs).length) :
      ∃ (before after : List PreparationTreeKind) (P : CCZGlobalPreparationLayout v depth ambient before after),
        jobs = cczGlobalJobs depth before after ∧ before.length = (cczRootJobIndices jobs)[j] ∧ P.roster = roster ∧
          (∀ d ∈ P.keys,d.length ≤ 2) ∧ P.base = base ∧ P.plans = plans := by
    have hm : (cczRootJobIndices jobs)[j] ∈ cczRootJobIndices jobs := List.getElem_mem j.isLt
    obtain ⟨before,after,hJobs,hJob⟩ := preparationCCZRoot_hasBlock _ depth _ _ hm
    obtain ⟨P,_,hRoster,_,hLocation,_,_,_,_,hDigits,_,hPlans⟩ := protocolCCZLayout_fromAcceptedFront
      hFront hAuth hCap lam C tape tr base ambient before after hJobs hGeo hBase hWires hRounds hAccepted
    exact ⟨before,after,P,hJobs,hJob,hRoster,fun d hd => (hDigits d hd).le,hLocation,hPlans⟩
  let R : NativeCCZRun v depth ambient := ⟨jobs,roster,π,order,hLength,fun j => by
    obtain ⟨before,after,P,hJobs,hIndex,hRoster,hDigits,_,_⟩ := hLayout j
    exact ⟨before,after,P,hJobs,hIndex,hRoster,hDigits⟩⟩
  refine ⟨R,rfl,rfl,hPi,rfl,?_,?_,?_,?_⟩
  · change (cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds =
      protocolCCZDistillationRounds lam C
    rw [cczRootJobIndices_length,Nat.mul_assoc]
    rfl
  · exact (protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape tr base ambient
      hGeo hBase hWires hRounds hAccepted).1
  · exact (protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape tr base ambient
      hGeo hBase hWires hRounds hAccepted).2
  · intro j root
    obtain ⟨before,after,P,hJobs,hIndex,hRoster,_,hLocation,hPlans⟩ := hLayout j
    exact activeLayout_of_roster root.layout P (root.jobsEq.symm.trans hJobs) (root.prefixLength.trans hIndex.symm)
      (root.rosterEq.trans hRoster.symm) hLocation (congrArg mbqcPlanVertices hPlans)

/-- Fix the typed run once at the preparation boundary. Its chart,
orders and initial pads apply throughout each continuation of that view. -/
theorem nativeCCZRun_forAcceptedContinuations {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : List (Str × Str)) (base ambient : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let cut := front.rounds x
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    physicalBase x = unary base → base+mbqcPlanVertices plans ≤ ambient →
    past.length = cut → (front.output (front.view x tape past)).isSome = true →
    ∃ R : NativeCCZRun v depth ambient,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = protocolCCZDistillationRounds lam C ∧
      R.orders = protocolDistillationOrderTable lam C boundary tape ∧ offset x = unary boundary ∧
      R.HasActiveLayout base (mbqcPlanVertices plans) ∧
      ∀ tr : List (Str × Str), tr.take cut = past →
        bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
  intro x μ v depth boundary plans cut hGeo hBase hWires hLen hPass
  have hPass' : (front.output (front.view x tape (past.take cut))).isSome = true := by
    rw [List.take_of_length_le hLen.le]
    exact hPass
  obtain ⟨R,hJobs,hRoster,hPi,hOrder,hHorizon,hOff,hAt,hLayout⟩ :=
    nativeCCZRun_fromAcceptedFront hFront hAuth hCap lam C tape past base ambient hGeo hBase hWires hLen.ge hPass'
  refine ⟨R,hJobs,hHorizon,hOrder,hOff,hLayout,?_⟩
  intro tr ht
  have hFull : cut ≤ tr.length := by
    have h := congrArg List.length ht
    rw [List.length_take,hLen] at h
    exact h.ge.trans (Nat.min_le_right ..)
  have hPassFull : (front.output (front.view x tape (tr.take cut))).isSome = true := by rwa [ht]
  have hBank := protocolCCZBank_takeFront hFront hAuth hCap lam C tape tr base ambient hGeo hBase hWires hFull hPassFull
  change bank (V.view x tape (tr.take cut)) = bank (V.view x tape tr) at hBank
  rw [ht] at hBank
  rw [← hBank,hAt,hPi,hRoster]

end QSampVerif.HNTest
