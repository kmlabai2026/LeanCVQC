import Theorems.Lem_QSampVerif_ProtocolCCZFrontAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolCCZRun

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ NativeMeasurement

attribute [local irreducible] protocolScale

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
      offset x = unary boundary ∧ bank (V.view x tape tr) = tup [wireList (List.ofFn perm),tup roster] := by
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
          (∀ d ∈ P.keys,d.length ≤ 2) ∧ bank (V.view x tape tr) = tup [wireList (List.ofFn perm),tup roster] := by
    have hm : (cczRootJobIndices jobs)[j] ∈ cczRootJobIndices jobs := List.getElem_mem j.isLt
    obtain ⟨before,after,hJobs,hJob⟩ := preparationCCZRoot_hasBlock _ depth _ _ hm
    obtain ⟨P,hBank,hRoster,hPerm,_,_,_,_,_,hDigits,_,_⟩ := protocolCCZLayout_fromAcceptedFront
      hFront hAuth hCap lam C tape tr base ambient before after hJobs hGeo hBase hWires hRounds hAccepted
    refine ⟨before,after,P,hJobs,hJob,hRoster,fun d hd => (hDigits d hd).le,?_⟩
    rw [hBank,show P.π = perm from hPerm,show P.roster = roster from hRoster]
  let R : NativeCCZRun v depth ambient := ⟨jobs,roster,π,order,hLength,fun j => by
    obtain ⟨before,after,P,hJobs,hLen,hRoster,hDigits,_⟩ := hLayout j
    exact ⟨before,after,P,hJobs,hLen,hRoster,hDigits⟩⟩
  refine ⟨R,rfl,rfl,hPi,rfl,?_,?_⟩
  · change (cczRootJobIndices jobs).length*cczDistillationNodes depth*cczDistillationNodeRounds =
      protocolCCZDistillationRounds lam C
    rw [cczRootJobIndices_length,Nat.mul_assoc]
    rfl
  · exact protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape tr base ambient
      hGeo hBase hWires hRounds hAccepted

end QSampVerif.HNTest
