import Theorems.Lem_QSampVerif_ProtocolCCZNativePair

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeRoundSerializer TriorthogonalCCZ TrapCode

attribute [local irreducible] protocolScale

/-- One controller runs all original Section 10 branches extending the
certified Four history. Its order table, retained bank, commands and
acceptance are read from the same original verifier and private tape. -/
theorem protocolOriginalCCZController_afterFour_of_accepted {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let done := prior.rounds x
    done = begin+count →
    (∀ q : Transcript, q.length < done → V.next (V.view x tape q) = prior.next (prior.view x tape q)) →
    past.length = cut+1 → (front.output (front.view x tape (past.take cut))).isSome = true →
    past <+: tr → tr.length = begin → (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome = true →
    ∃ R : NativeCCZRun v depth (Pprep lam C).n,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = count ∧
      R.orders = protocolDistillationOrderTable lam C (offset x).length tape ∧
      ∀ q : Transcript, tr <+: q →
        let view := V.view x tape q
        let current := R.stateAt split tracks begin (V.msgBound x) q
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
        ∀ h : q.length-begin < R.horizon, V.next view = (current.map (R.command split tracks (q.length-begin)
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] := by
  intro x μ v depth cut begin count done hDone hNext hPast hPass hPrefix hBegin hPassFour
  have hCut : cut ≤ past.length := by rw [hPast]; exact Nat.le_succ _
  have hCutLen : (past.take cut).length = cut := by rw [List.length_take,Nat.min_eq_left hCut]
  obtain ⟨R,hJobs,hHorizon,hOrder,hAt⟩ := hCCZ.2.1 lam C tape (past.take cut) hCutLen hPass
  have hOrderExact : R.orders = protocolDistillationOrderTable lam C (offset x).length tape := by
    rw [← hFront.preparationOffset_eq_coinLen_sub lam C]
    exact hOrder
  refine ⟨R,hJobs,hHorizon,hOrderExact,?_⟩
  intro q hq view current
  have hTake : q.take cut = past.take cut := by
    obtain ⟨tail,rfl⟩ := hPrefix.trans hq
    exact List.take_append_of_le_length hCut
  have hBefore : q.take begin = tr := by
    obtain ⟨tail,rfl⟩ := hq
    rw [← hBegin,List.take_append_length]
  obtain ⟨hBank,hState,hVerdict,hSend⟩ := hAt q hTake
  have hPriorView : prior.view x tape q = view := by
    change prior.view x tape q = V.view x tape q
    unfold ClassicalVerifier.view
    rw [hCap]
  have hStateCap : R.stateAt split tracks begin (prior.msgBound x) q = current := by
    change R.stateAt split tracks begin (prior.msgBound x) q = R.stateAt split tracks begin (V.msgBound x) q
    rw [hCap]
  rw [hPriorView] at hBank hState
  rw [hStateCap] at hState hVerdict hSend
  rw [hBefore,hPassFour] at hVerdict hSend
  refine ⟨hBank,hState,hVerdict,?_⟩
  intro hRelative
  have hBeginLe : begin ≤ q.length := hBegin.symm.le.trans hq.length_le
  have hShort : q.length < done := by rw [hDone]; omega
  exact (hNext q hShort).trans (hSend hBeginLe hRelative)

/-- The original empty acceptance word is sufficient to enter the
same Section 10 controller and keep all its actual callbacks. -/
theorem protocolOriginalCCZController_afterFour {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let done := prior.rounds x
    done = begin+count →
    (∀ q : Transcript, q.length < done → V.next (V.view x tape q) = prior.next (prior.view x tape q)) →
    past.length = cut+1 → (front.output (front.view x tape (past.take cut))).isSome = true →
    past <+: tr → tr.length = begin → beforeCCZ.output (beforeCCZ.view x tape tr) = some [] →
    ∃ R : NativeCCZRun v depth (Pprep lam C).n,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = count ∧
      R.orders = protocolDistillationOrderTable lam C (offset x).length tape ∧
      ∀ q : Transcript, tr <+: q →
        let view := V.view x tape q
        let current := R.stateAt split tracks begin (V.msgBound x) q
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
        ∀ h : q.length-begin < R.horizon, V.next view = (current.map (R.command split tracks (q.length-begin)
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] := by
  intro x μ v depth cut begin count done hDone hNext hPast hPass hPrefix hBegin hFour
  have hAdmit : (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome = true := by
    rw [hFour]
    rfl
  exact protocolOriginalCCZController_afterFour_of_accepted hFront hCCZ hCap lam C tape past tr
    hDone hNext hPast hPass hPrefix hBegin hAdmit

end QSampVerif.HNTest.NativeMeasurement
