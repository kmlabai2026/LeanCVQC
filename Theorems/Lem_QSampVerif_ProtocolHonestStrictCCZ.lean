import Theorems.Lem_QSampVerif_ProtocolHonestForestRuntime
import Theorems.Lem_QSampVerif_ProtocolCCZControllerFromFour
import Theorems.Lem_QSampVerif_ProtocolCCZStrictWordFromRaw
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralReportBranch
import Theorems.Lem_QSampVerif_ProtocolTargetFromCompletedCCZ
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZForestLedger
import Theorems.Lem_QSampVerif_ProtocolCCZStaticNodeCommands
import Theorems.Lem_QSampVerif_CCZNativeUseRosterDispatch
import Theorems.Lem_QSampVerif_ProtocolCCZForestInputPads

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram TriorthogonalCCZ TrapCode CCZInjection Distillation RealCompilerLayout
open TriorthogonalCCZ.CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] protocolScale Fintype.equivFin

/-- The original verifier's honest CCZ distillation and target
evaluation have their compiled sampling law after each strict Four path. -/
theorem protocolOriginalCCZHonestTail_of_strictForest {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (hActor : ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit)
    (hPrep : (Pprep lam C).steps.length = front.rounds (commonInput lam C))
    (hClock : prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C)
    (hNext : ∀ tape q, let x := commonInput lam C
      q.length < prior.rounds x → V.next (V.view x tape q) = prior.next (prior.view x tape q)) :
    ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep M lam C := by
  classical
  intro referenceTape x μ v depth bits boundary plans p N w start base jobs gates reports P short long bounds Q work shortWork
    tape past hTape hPast hPass F hg ref four tr carried ψ out decorated initial hTime hFour hPrefix _hWords hCarry sample
  let count := protocolCCZDistillationRounds lam C
  have hBegin : tr.length = beforeCCZ.rounds x := hTime.trans (hCCZ.2.2.2.1 lam C).symm
  have hDone : prior.rounds x = beforeCCZ.rounds x+count := by
    rw [hCCZ.2.2.2.1 lam C,hClock,protocolThroughCCZRounds]
    simp only [count,Nat.add_assoc]
  have hPastCut : front.rounds x ≤ past.length := by rw [hPast]; exact Nat.le_succ _
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w boundary tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  obtain ⟨R,hJobs,hHorizon,hOrders,hPerm,hRoster,hReplay⟩ := protocolOriginalCCZController_fromFour hFront hAuth hLayout
    hCCZ hCap hFrontCap lam C tape referenceTape past tr hDone (hNext tape)
    hPast hPass hPrefix hBegin hFour hPlans F
  let ambient := P.n
  let canonical : TargetAcceptedLayout v depth ambient lam C := F.targetAcceptedLayout (lam := lam) (C := C)
  obtain ⟨B,hB⟩ : ∃ B : TargetAcceptedLayout v depth ambient lam C, B = canonical := ⟨canonical,rfl⟩
  have hPermB : B.perm = flatTrapPermutation R.π := hB.symm ▸ hPerm
  have hRosterB : B.roster = R.roster := hB.symm ▸ hRoster
  let roots := Fin (cczRootJobIndices R.jobs).length
  let aux := R.originalCCZForestAux B hJobs
  let order := R.originalCCZForestOrder
  let leaf := R.originalCCZForestLeaf B hJobs
  let A := roots → CCZTreeNode depth → OriginalNodeRecords v
  let valid (raw : A) := R.OriginalForestReportsStrict split tracks aux order leaf raw
  let weight (raw : A) := R.originalForestReportWeight split tracks aux order leaf raw * bornWeight decorated
  have hOrderBank : R.orders = FourRosterReplay.secrets B.tapes := by
    rw [hB]
    exact hOrders
  have hGates : 195*(3*7^v) ≤ gates := (protocolCCZStaticSlots_fit lam C).1
  have hSyn : 36*(3*7^v) ≤ reports := (protocolCCZStaticSlots_fit lam C).2
  have hUse (s : Fin 10) : (cczUseReadWord s).length*(3*7^v) ≤ reports := by
    have hFitRead : (cczUseReadWord s).length ≤ 36 := (cczUseReadWord_bound s).trans (by decide)
    exact (Nat.mul_le_mul_right _ hFitRead).trans hSyn
  have hBell : 2*(3*7^v) ≤ reports := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 36)).trans hSyn
  let embedding := R.literalRenderForestReports (NativeCCZRun.originalNodeReportEmbedding hUse hSyn hBell)
  let e : Fin R.horizon ≃ Fin count := finCongr hHorizon
  let render : A ↪ (Fin count → Qubits reports) := embedding.trans (Equiv.arrowCongr e (Equiv.refl _)).toEmbedding
  have hData : B.MatchesFourData bits base start (protocolPrivatePermutation lam C boundary tape)
      (protocolPreparationRunTapes lam C boundary tape) (protocolCCZRecordedKeys S V lam C boundary tape past p) :=
    B.matchesFourData_of_eq F hB
  obtain ⟨history,hHistory,hProduct⟩ := targetOriginalFour_decorated_output B F hData four hg ref
  have hController (q : Transcript) (hq : tr <+: q) :
      prior.output (prior.view x tape q) = (R.stateAt split tracks tr.length (V.msgBound x) q).map (fun _ => []) ∧
      ∀ h : q.length-tr.length < R.horizon, V.next (V.view x tape q) =
        ((R.stateAt split tracks tr.length (V.msgBound x) q).map
          (R.command split tracks (q.length-tr.length) gates reports h)).getD [] := by
    rw [hBegin]
    exact (hReplay q hq).2.2
  let _ : Fintype (OriginalNodeRecords v) := Fintype.ofFinite _
  let _ : Fintype A := Pi.instFintype
  apply runFrom_originalCCZThenTarget_byEmbeddedReports M (front := front) Pprep hActor hDecoder lam C tape tr
    hPrep hClock hTime decorated carried render valid weight hCarry _ _ sample
  · intro raw hValid
    obtain ⟨member,model,trace,record,hRaw,hChildren,hMatch,hInitial,hFinal,hAdvance,hCommands,hFold⟩ :=
      R.originalCCZStrictWord_fromRaw B hJobs hRosterB split tracks hGates hUse hSyn hBell raw hValid
    let result := (List.ofFn record).foldl sharedEvalCoreStep decorated
    have hTarget (q : Transcript) (hq : tr <+: q) (hLen : q.length = tr.length+count)
        (hAccept : prior.output (prior.view x tape q) = some [])
        (hState : R.stateAt split tracks tr.length (V.msgBound x) q = some (trace R.horizon)) :
        OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape q result ∧
          bornWeight result = weight raw := by
      have hQlen : q.length = prior.rounds x := hLen.trans ((congrArg (·+count) hBegin).trans hDone.symm)
      have hQbank := (hReplay q hq).1
      rw [hBegin] at hState
      apply originalTargetCoreInput_fromCompletedCCZ hFront hAuth hLayout hCCZ hCap hFrontCap hContext hSeed
        lam C tape referenceTape past q hClock hQlen (congrArg Option.isSome hAccept) (hPrefix.trans hq) hPastCut hPlans
        F R hJobs (trace R.horizon) hOrders hQbank hState result (bornWeight result = weight raw)
      intro D hDepth pads resource support hChart _ _ hZero hFrozen hWithin hSupport
      have hSameChart : D = B := hChart.trans hB.symm
      clear hChart
      subst D
      have hSecret (i : TargetCCZIndex lam C) :
          targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C boundary tape) =
            targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) R.orders :=
        congrArg (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)) hOrders.symm
      have hPhysical := targetOriginalCCZForest_onLedger B F.slots R hJobs hDepth (trace R.horizon) hPermB hRosterB hOrderBank
        _ pads resource support hZero hFrozen hSecret hSupport hWithin
        raw member split tracks model hValid hMatch hChildren hRaw hFinal decorated history hHistory hProduct
      exact (congrArg (fun φ : QState ambient =>
        TargetInitializedJoint B.place resource support R.π pads φ ∧ bornWeight φ = weight raw) (hFold decorated)).mpr hPhysical
    let row := record ∘ e.symm
    have hBranch := originalCCZLiteralReport_branch (offset := offset) (bank := bank) (retained := retained) (seed := seed)
      (beforeCCZ := beforeCCZ) hFit lam C tape tr R hHorizon hController (embedding raw) trace record decorated (weight raw)
      hInitial hAdvance hCommands hTarget
    exact ⟨row,hBranch⟩
  · have hMass := R.originalForestReportWeight_strict_total split tracks aux order leaf
    calc
      (∑ raw : A, if valid raw then weight raw else 0) =
          (∑ raw : A, if valid raw then R.originalForestReportWeight split tracks aux order leaf raw else 0) *
            bornWeight decorated := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun raw _ => ?_)
        by_cases h : valid raw
        · simp only [if_pos h,weight]
        · simp only [if_neg h,zero_mul]
      _ = bornWeight decorated := (congrArg (fun s : ℝ => s * bornWeight decorated) hMass).trans (one_mul _)

end QSampVerif.HNTest.NativeMeasurement
