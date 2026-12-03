import Theorems.Lem_QSampVerif_ProtocolCCZDisclosureController
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourHandoff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ TrapCode

attribute [local irreducible] protocolScale Fintype.equivFin

/-- Recover the original CCZ controller and identify its bank with the
literal Four forest before running any CCZ command. The same controller
then governs all strict extensions of that original transcript. -/
theorem protocolOriginalCCZController_fromFour {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape referenceTape : Str) (past tr : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let done := prior.rounds x
    let boundary := (offset x).length
    let orig := protocolRosterPlansFromTape lam C boundary tape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let bits := protocolCoinPrecision μ
    let core := (Pprep lam C).n
    let base := (physicalBase x).length
    done = begin+count →
    (∀ q : Transcript, q.length < done → V.next (V.view x tape q) = prior.next (prior.view x tape q)) →
    past.length = cut+1 → (front.output (front.view x tape (past.take cut))).isSome = true →
    past <+: tr → tr.length = begin → beforeCCZ.output (beforeCCZ.view x tape tr) = some [] → orig = plans →
    ∀ (F : FourRosterReplay v depth bits base core start (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      (protocolPrivatePermutation lam C boundary tape) (protocolPreparationJobs lam C)
      (protocolPreparationRunTapes lam C boundary tape) (protocolCCZRecordedKeys S V lam C boundary tape past p)),
    ∃ R : NativeCCZRun v depth core,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = count ∧
      R.orders = protocolDistillationOrderTable lam C boundary tape ∧
      F.targetAcceptedLayout.perm = flatTrapPermutation R.π ∧ F.targetAcceptedLayout.roster = R.roster ∧
      ∀ q : Transcript, tr <+: q →
        let view := V.view x tape q
        let current := R.stateAt split tracks begin (V.msgBound x) q
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
        ∀ h : q.length-begin < R.horizon, V.next view = (current.map (R.command split tracks (q.length-begin)
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] := by
  intro x μ v depth cut begin count done boundary orig plans p start bits core base
    hDone hNext hPast hPass hPrefix hBegin hPassFour hPlans F
  obtain ⟨R,hJobs,hHorizon,hOrder,hReplay⟩ := protocolOriginalCCZController_afterFour hFront hCCZ hCap lam C tape past tr
    hDone hNext hPast hPass hPrefix hBegin hPassFour
  have hCut : cut ≤ past.length := by rw [hPast]; exact Nat.le_succ _
  have hLen : cut ≤ tr.length := hCut.trans hPrefix.length_le
  have hTake : tr.take cut = past.take cut := by
    obtain ⟨rest,rfl⟩ := hPrefix
    exact List.take_append_of_le_length hCut
  have hAccept : (front.output (front.view x tape (tr.take cut))).isSome = true := by rwa [hTake]
  obtain ⟨B,hPerm,hRoster,_,_,_,hFourData⟩ := targetAcceptedLayout_fromFront_original hFront hAuth hLayout
    (hCap.trans hFrontCap) lam C tape tr R hLen hAccept (hReplay tr ⟨[],List.append_nil _⟩).1
  have hOriginal := TargetAcceptedLayout.matchesFourData_disclosure (V := V) hFront lam C tape referenceTape past tr B
    hPrefix hCut hPlans hFourData
  have hSame := B.eq_of_matchesFourData F hOriginal
  rw [hSame] at hPerm hRoster
  exact ⟨R,hJobs,hHorizon,hOrder,hPerm,hRoster,hReplay⟩

end QSampVerif.HNTest.NativeMeasurement
