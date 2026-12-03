import Theorems.Lem_QSampVerif_ProtocolHonestForestRuntime
import Theorems.Lem_QSampVerif_ProtocolCCZDisclosureController
import Theorems.Lem_QSampVerif_ProtocolOriginalCCZReportContinuation
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourHandoff
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestFold

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram TriorthogonalCCZ Distillation RealCompilerLayout FourRosterReplay
open scoped Classical

attribute [local irreducible] protocolScale Fintype.equivFin

noncomputable section

private theorem emptyCCZIndex (lam : ℕ) (C : TargetCircuit) (h : protocolCCZDistillationRounds lam C = 0) :
    IsEmpty (TargetCCZIndex lam C) := by
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  have hμ : 0 < μ := by unfold μ; delta protocolScale; omega
  have hDepth : 0 < depth := by
    apply Nat.clog_pos (by decide)
    have := pow_pos hμ 3
    omega
  have hN : 0 < cczDistillationNodes depth := by
    unfold cczDistillationNodes
    rw [← cczTreeNodeOrder_length]
    exact List.length_pos_of_mem (cczTreeNodeOrder_mem (cczTreeRoot hDepth))
  have hCount : (cczRootJobIndices (protocolPreparationJobs lam C)).length = 0 := by
    change ((protocolPreparationJobs lam C).filter (fun k => decide (k = .ccz))).length *
      (cczDistillationNodes depth*cczDistillationNodeRounds) = 0 at h
    rw [← cczRootJobIndices_length] at h
    exact (Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt (Nat.mul_pos hN (by decide)))
  exact Fintype.card_eq_zero_iff.mp ((targetCCZRootIndex_count lam C).trans hCount)

/-- When the compiled target has an empty CCZ ledger, the verified
original Four and decoration output is already the exact initialized
input of the original target actor. -/
theorem protocolOriginalCCZHonestTail_of_empty {S : QFHEScheme} {b : ℕ}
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
    (lam : ℕ) (C : TargetCircuit)
    (hPrep : (Pprep lam C).steps.length = front.rounds (commonInput lam C))
    (hClock : prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C)
    (hNext : ∀ tape q, let x := commonInput lam C
      q.length < prior.rounds x → V.next (V.view x tape q) = prior.next (prior.view x tape q))
    (hEmpty : protocolCCZDistillationRounds lam C = 0) :
    ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep M lam C := by
  intro referenceTape x μ v depth bits boundary plans p N w start base jobs gates reports P short long bounds Q work shortWork
    tape past hTape hPast hPass F hg ref raw tr carried ψ out decorated initial hTime hFour hPrefix _hWords hCarry sample
  let count := protocolCCZDistillationRounds lam C
  have hNo : count = 0 := hEmpty
  have hBegin : tr.length = beforeCCZ.rounds x := hTime.trans (hCCZ.2.2.2.1 lam C).symm
  have hDone : prior.rounds x = beforeCCZ.rounds x+count := by
    rw [hCCZ.2.2.2.1 lam C,hClock,protocolThroughCCZRounds]
    simp only [count,Nat.add_assoc]
  have hTr : tr.length = prior.rounds x := by rw [hDone,hNo,Nat.add_zero,hBegin]
  obtain ⟨R₀,_,_,_,hReplay⟩ := protocolOriginalCCZController_afterFour hFront hCCZ hCap lam C tape past tr hDone
    (hNext tape) hPast hPass hPrefix hBegin hFour
  have hSelf : tr <+: tr := ⟨[],List.append_nil _⟩
  have hVerdict := (hReplay tr hSelf).2.2.1
  have hInitial := show R₀.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr =
    some (NativeCCZKeyState.initial (Pprep lam C).n R₀.nodes) by
      simp only [NativeCCZRun.stateAt,hBegin,Nat.sub_self,Nat.zero_min,List.range_zero,List.foldl_nil]
  rw [hInitial] at hVerdict
  have hPassPrior : (prior.output (prior.view x tape tr)).isSome = true := congrArg Option.isSome hVerdict
  obtain ⟨B,R,hJobs,hDepth,state,pads,resource,support,hPerm,hRoster,hOffset,_,_,hView,hZero,hFrozen,hWithin,hSupport,_,hFourData⟩ :=
    targetInitializedBank_fromAccepted_original hFront hAuth hLayout hCCZ hCap hFrontCap hContext hSeed
      lam C tape tr hClock hTr hPassPrior
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w boundary tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  have hMatched := TargetAcceptedLayout.matchesFourData_disclosure (V := V) hFront lam C tape referenceTape past tr B hPrefix
    (show front.rounds x ≤ past.length by rw [hPast]; exact Nat.le_succ _) hPlans hFourData
  obtain ⟨history,hHistory,hProduct⟩ := targetOriginalFour_decorated_output B F hMatched raw hg ref
  let _ : IsEmpty (TargetCCZIndex lam C) := emptyCCZIndex lam C hNo
  have hSchedule : targetOriginalCCZSchedule lam C = [] := by
    cases targetOriginalCCZSchedule lam C with
    | nil => rfl
    | cons i rest => exact isEmptyElim i
  let tree : TargetCCZIndex lam C → QState (Pprep lam C).n := fun i => isEmptyElim i
  let act : TargetCCZIndex lam C → QState (Pprep lam C).n → QState (Pprep lam C).n := fun i => isEmptyElim i
  have hJoint := targetOriginalForest_fold_joint B F.slots R hJobs hDepth state _ pads resource support hPerm hRoster.symm
    (fun q => by obtain ⟨L,_,hBank,_,hKey⟩ := hZero q; exact ⟨L,hBank,hKey⟩) hFrozen hSupport hWithin
    tree tree act (fun i => isEmptyElim i) (fun i => isEmptyElim i) decorated history hHistory hProduct
  rw [hSchedule] at hJoint
  have hTarget : OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape tr decorated :=
    ⟨B,R,state,hJobs,hDepth,pads,resource,support,hPerm,hRoster,hOffset,hView,hFrozen,hWithin,hSupport,hJoint⟩
  let _ : IsEmpty (Fin count) := ⟨fun i => Nat.not_lt_zero i.val (hNo ▸ i.isLt)⟩
  let _ : Unique (Fin count → Qubits reports) := ⟨⟨fun i => isEmptyElim i⟩,fun f => funext fun i => isEmptyElim i⟩
  let valid (_ : Fin count → Qubits reports) := True
  let record (_ : Fin count → Qubits reports) (i : Fin count) : SharedEvalRecord P.n gates reports := isEmptyElim i
  have hRows (words : Fin count → Qubits reports) : List.ofFn (record words) = [] := by
    have hLength : (List.ofFn (record words)).length = 0 := List.length_ofFn.trans hNo
    cases hRows : List.ofFn (record words) with
    | nil => rfl
    | cons row tail => rw [hRows,List.length_cons] at hLength; omega
  apply runFrom_originalCCZThenTarget M (front := front) Pprep hActor hDecoder lam C tape tr hPrep hClock hTime
    decorated carried valid record hCarry _ _ _ sample
  · intro raw _ q _ _ _ i
    exact isEmptyElim i
  · intro raw _ q hp hLen _
    have hEq : tr = q := hp.eq_of_length (by rw [hLen,hEmpty,Nat.add_zero])
    rw [← hEq]
    change OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape tr
      (List.foldl sharedEvalCoreStep decorated (List.ofFn (record raw)))
    rw [hRows raw,List.foldl_nil]
    exact hTarget
  · simp only [hRows,List.foldl_nil,valid,if_true,Fintype.sum_unique]

end

end QSampVerif.HNTest.NativeMeasurement
