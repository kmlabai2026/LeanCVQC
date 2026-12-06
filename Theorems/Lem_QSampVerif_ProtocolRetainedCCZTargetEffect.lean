import Theorems.Lem_QSampVerif_ProtocolCCZRetainedSuffix
import Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands
import Theorems.Lem_QSampVerif_ProtocolRetainedFourContinuation
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourEffect
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourSeed

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] protocolScale

/-- The original Section 10 callbacks on extensions of an accepted
decoration transcript. -/
def OriginalRetainedCCZReplay {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V prior : ClassicalVerifier) (bank retained : Str → Str) (lam : ℕ) (C : TargetCircuit)
    (start : ℕ) (tape : Str) (past : Transcript) : Prop :=
  ∀ tr : Transcript, past <+: tr →
    let x := commonInput lam C
    let view := V.view x tape tr
    let current := R.stateAt split tracks start (V.msgBound x) tr
    bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
    retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
    prior.output (prior.view x tape tr) = current.map (fun _ => []) ∧
    ∀ h : tr.length-start < R.horizon, V.next view = (current.map (R.command split tracks (tr.length-start)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD []

/-- Starting at two accepted original decoration histories, the literal
CCZ replay and target readout depend on the retained Four pads and
original CCZ leaf pads. All future raw replies remain shared. -/
theorem protocolNativeCCZTargetEffect_eq_of_retainedFourBank
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (left right : Transcript)
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let go := prior.rounds x
    let count := (targetReadRounds lam C).length
    let width := (compiledTargetCircuit lam C).outW.length
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := nativeOutputWord width (V.output (V.view x tape tr))
    ∀ (L M : TargetAcceptedLayout v depth ambient lam C) (R T : NativeCCZRun v depth ambient)
      (_hJobsR : R.jobs = protocolPreparationJobs lam C) (_hJobsT : T.jobs = protocolPreparationJobs lam C),
      L.RetainedFourBankEq M →
      L.perm = flatTrapPermutation R.π → M.perm = flatTrapPermutation T.π →
      L.roster = R.roster → M.roster = T.roster →
      R.orders = protocolDistillationOrderTable lam C (offset x).length leftTape →
      T.orders = protocolDistillationOrderTable lam C (offset x).length rightTape →
      R.orders = T.orders → offset x = unary (offset x).length →
      left.length = start → right.length = start → go = start+R.horizon →
      OriginalRetainedCCZReplay R split tracks V prior bank retained lam C start leftTape left →
      OriginalRetainedCCZReplay T split tracks V prior bank retained lam C start rightTape right →
      nativeAcceptedOutput P (next leftTape) (out leftTape) start (R.horizon+count) left =
        nativeAcceptedOutput P (next rightTape) (out rightTape) start (R.horizon+count) right := by
  intro x μ v depth ambient start go count width next out L M R T hJobsR hJobsT
    hBank hPermL hPermR hRosterL hRosterR hOrderL hOrderR hOrder hOffset hLenL hLenR hGo hReplayL hReplayR
  have hRun : R.RetainedKeysEq T := hBank.cczRun R T hJobsR hJobsT hPermL hPermR hRosterL hRosterR hOrder
  have hDepth : 0 < depth := by
    have hμ : 0 < μ := by dsimp only [μ]; unfold protocolScale; omega
    have hPos : 0 < μ^3 := pow_pos hμ _
    apply Nat.clog_pos (by decide)
    omega
  obtain ⟨padsL,hSeedL,hPadsL⟩ := L.targetSeed_fromRetainedZeroPads V prior hContext hSeed lam C
  obtain ⟨padsR,hSeedR,hPadsR⟩ := M.targetSeed_fromRetainedZeroPads V prior hContext hSeed lam C
  have hPads := hBank.initialZeroPads padsL padsR hPadsL hPadsR
  let cap := V.msgBound x
  let leftState := R.stateAt split tracks start cap
  let rightState := T.stateAt split tracks start cap
  have hLen (tail : Transcript) : (left++tail).length = (right++tail).length := by
    simp only [List.length_append,hLenL,hLenR]
  have hRaw (tail : Transcript) (j : ℕ) (hj : start ≤ j) :
      ((left++tail).getD j ([],[])).2.take cap = ((right++tail).getD j ([],[])).2.take cap := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hLenL.symm ▸ hj),
      List.getElem?_append_right (hLenR.symm ▸ hj),hLenL,hLenR]
  have hCompare (tail : Transcript) :=
    protocolOriginalCCZController_retainedSuffix R T hRun split tracks V prior retained lam C start leftTape
      rightTape (left++tail) (right++tail) (hLen tail) (hRaw tail)
      (hReplayL _ (List.prefix_append _ _)).2.1 (hReplayR _ (List.prefix_append _ _)).2.1
      (hReplayL _ (List.prefix_append _ _)).2.2.1 (hReplayR _ (List.prefix_append _ _)).2.2.1
      (hReplayL _ (List.prefix_append _ _)).2.2.2 (hReplayR _ (List.prefix_append _ _)).2.2.2
  have hNext (tail : Transcript) (ht : tail.length < R.horizon) :
      next leftTape (left++tail) = next rightTape (right++tail) := by
    have hClock : (left++tail).length-start < R.horizon := by
      rwa [List.length_append,hLenL,Nat.add_sub_cancel_left]
    exact congrArg (fun m : Str => m.take cap) ((hCompare tail).2.2.2 hClock)
  have hOrders : (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length leftTape) i.2) =
      (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length rightTape) i.2) := by
    rw [← hOrderL,← hOrderR,hOrder]
  have hPrior (tape : Str) (tr : Transcript) (h : (out tape tr).isSome = true) :
      (prior.output (prior.view x tape (tr.take go))).isSome = true := by
    apply hAcceptPrior tape tr
    cases he : V.output (V.view x tape tr) with
    | none => simp [out,he,nativeOutputWord] at h
    | some w => rfl
  apply LinearMap.ext
  intro ρ
  funext z
  apply nativeAcceptedOutput_eq_of_sharedPrefix P (next leftTape) (next rightTape) (out leftTape) (out rightTape)
    start R.horizon count left right z hNext _ ρ
  intro tail hTail σ
  rw [← hGo]
  let l := left++tail
  let r := right++tail
  have hl : l.length = go := by simp only [l,List.length_append,hLenL,hTail,hGo]
  have hr : r.length = go := (hLen tail).symm.trans hl
  have hCur : leftState l = rightState r := (hCompare tail).1
  have hOutL := (hReplayL l (List.prefix_append _ _)).2.2.1
  have hOutR := (hReplayR r (List.prefix_append _ _)).2.2.1
  cases hState : leftState l with
  | none =>
    have hStateR : rightState r = none := hCur.symm.trans hState
    have hRejectL : prior.output (prior.view x leftTape l) = none := hOutL.trans (congrArg (Option.map fun _ => []) hState)
    have hRejectR : prior.output (prior.view x rightTape r) = none := hOutR.trans (congrArg (Option.map fun _ => []) hStateR)
    have hZeroL := nativeAcceptedOutput_zero_of_prior_reject P (next leftTape) (out leftTape)
      prior x leftTape go count l hl hRejectL (hPrior leftTape)
    have hZeroR := nativeAcceptedOutput_zero_of_prior_reject P (next rightTape) (out rightTape)
      prior x rightTape go count r hr hRejectR (hPrior rightTape)
    change nativeAcceptedOutput P (next leftTape) (out leftTape) go count l σ z =
      nativeAcceptedOutput P (next rightTape) (out rightTape) go count r σ z
    rw [hZeroL,hZeroR]
  | some s =>
    have hStateR : rightState r = some s := hCur.symm.trans hState
    have hChart := L.selectedPhysicalInput_eq_of_place M R T hJobsR hJobsT hDepth s s hBank.place hRosterL hRosterR (fun _ => rfl)
    have hViewL (tr : Transcript) (ht : l <+: tr) :
        let view := V.view x leftTape tr
        (prior.output (prior.view x leftTape (tr.take go))).isSome = true ∧
        leftState tr = some s ∧ retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place padsL) := by
      intro view
      have hTake : tr.take go = l := by rw [← hl,← List.prefix_iff_eq_take.mp ht]
      have hAt := (R.stateAt_take_completed split tracks start cap go tr hGo.ge (hl.symm.le.trans ht.length_le)).symm
      change leftState tr = leftState (tr.take go) at hAt
      have hNow : leftState tr = some s := hAt.trans ((congrArg leftState hTake).trans hState)
      obtain ⟨hAtBank,hRet,_,_⟩ := hReplayL tr ((List.prefix_append left tail).trans ht)
      have hAcc : prior.output (prior.view x leftTape l) = some [] :=
        hOutL.trans (congrArg (Option.map fun _ => []) hState)
      exact ⟨by rw [hTake,hAcc]; rfl,hNow,
        hRet.trans (congrArg (fun a => encOpt (a.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))) hNow),
        hAtBank,hSeedL leftTape tr (by rwa [hPermL,hRosterL])⟩
    have hViewR (tr : Transcript) (ht : r <+: tr) :
        let view := V.view x rightTape tr
        (prior.output (prior.view x rightTape (tr.take go))).isSome = true ∧
        rightState tr = some s ∧ retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation T.π)),tup T.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows M.place padsL) := by
      intro view
      have hTake : tr.take go = r := by rw [← hr,← List.prefix_iff_eq_take.mp ht]
      have hCompleted : start+T.horizon ≤ go := by rw [← hRun.horizon,← hGo]
      have hAt := (T.stateAt_take_completed split tracks start cap go tr hCompleted (hr.symm.le.trans ht.length_le)).symm
      change rightState tr = rightState (tr.take go) at hAt
      have hNow : rightState tr = some s := hAt.trans ((congrArg rightState hTake).trans hStateR)
      obtain ⟨hAtBank,hRet,_,_⟩ := hReplayR tr ((List.prefix_append right tail).trans ht)
      have hAcc : prior.output (prior.view x rightTape r) = some [] :=
        hOutR.trans (congrArg (Option.map fun _ => []) hStateR)
      exact ⟨by rw [hTake,hAcc]; rfl,hNow,
        hRet.trans (congrArg (fun a => encOpt (a.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))) hNow),
        hAtBank,hPads ▸ hSeedR rightTape tr (by rwa [hPermR,hRosterR])⟩
    let e := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let answer := e.symm z
    have hRawEq := protocolNativeLiteralTargetReadout_eq_of_retainedFourBank V beforeCCZ prior Pprep hContext hSeed
      split tracks hRuntime lam C hOut P leftTape rightTape l r σ answer L M R T hJobsR hJobsT hDepth s
      padsL hBank hRun hPermL hPermR hRosterL hRosterR hChart hOrders hl hr hOffset hViewL hViewR
    have hDecL := targetNativeAcceptedOutput_compiled_decode lam C P (next leftTape)
      (fun tr => V.output (V.view x leftTape tr)) go count l σ answer
    have hDecR := targetNativeAcceptedOutput_compiled_decode lam C P (next rightTape)
      (fun tr => V.output (V.view x rightTape tr)) go count r σ answer
    change nativeAcceptedOutput P (next leftTape) (out leftTape) go count l σ z =
      nativeAcceptedOutput P (next rightTape) (out rightTape) go count r σ z
    have hDec : e answer = z := e.apply_symm_apply z
    change nativeAcceptedOutput P (next leftTape) (out leftTape) go count l σ (e answer) = _ at hDecL
    change nativeAcceptedOutput P (next rightTape) (out rightTape) go count r σ (e answer) = _ at hDecR
    rw [hDec] at hDecL hDecR
    exact hDecL.trans (hRawEq.trans hDecR.symm)

end QSampVerif.HNTest.NativeMeasurement
