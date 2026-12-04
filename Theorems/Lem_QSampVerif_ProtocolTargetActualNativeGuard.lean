import Theorems.Lem_QSampVerif_ProtocolTargetSelectedGuardActual
import Theorems.Lem_QSampVerif_ProtocolTargetSuccessfulRefinement

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Finite strict guards for a complete arbitrary prover path are the
original output condition and, on that same support, the common
physically selected callback. The prover may have spectators outside
the public layout and its reports may contain extra bits. -/
theorem targetActualNativePath_guards
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSeedSpec : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hSendH : TargetHadamardSendSpec context bounds hadamard) (hSendZ : TargetTerminalSendSpec context bounds terminal)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (past : Transcript)
    (ambient first offsetBits gates reports stepStart : ℕ) (P : Prover) (ψ : QState P.n)
    (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cap := V.msgBound x
    let start := clock x
    let count := (targetReadRounds lam C).length
    let n := Last lam C
    let actual (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let decision (tr : Transcript) := V.output (V.view x tape tr)
    let order (i : TargetCCZIndex lam C × Fin 3) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C offsetBits tape) i.2
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let commandAt (s : (TargetCCZIndex lam C × Fin 3) → Bool) (tr : Transcript) :=
        (input.command split tracks s gates reports (tr.length-start)).take cap
      let book (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement order
      let selected (d : TargetStrictGateTape lam C) := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
      let strict (d : TargetStrictGateTape lam C) (a : Path P stepStart count) :=
        let b := book d
        let pad := keys.tape R.π split tracks b
        (targetNativePauliPath_adaptive R.π cap b z P actual stepStart a past).passes 0 count
          (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b pad).1
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → past.length = start →
      (∀ tr, past <+: tr → let view := V.view x tape tr
        R.stateAt split tracks first cap tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ tr, past <+: tr → ∀ r : Fin count, start+r.val = tr.length → ∀ table : Str,
        live tr (targetCompletedLogicalGates lam C r.val) = some table →
        V.next (V.view x tape tr) = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
          (tup [V.view x tape tr,table])) →
      (∀ tr, past <+: tr → tr.length = start+count →
        TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (live tr n)) →
      ∀ a : Path P stepStart count,
        let full := past ++ (adaptiveRecords P actual stepStart count a past).map Prod.snd
        let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (stepStart+j)).outW.length
        let accepted := decision (adaptivePath P actual stepStart count a past ψ).1 = some (List.ofFn z)
        (accepted → hasWidth ∧ ∃! d : TargetStrictGateTape lam C, strict d a) ∧
        (hasWidth → ∀ d : TargetStrictGateTape lam C, strict d a → accepted ∧
          ∀ j < count, actual (full.take (past.length+j)) = commandAt (selected d) (full.take (past.length+j))) := by
  intro x μ v depth cap start count n actual decision order live B R hJobs hDepth state initial input keys commandAt book selected strict
    hPerm hRoster hPast hAt hOffset hBounds hGates hReports hDispatch hOutput a full hasWidth accepted
  let S := NativePacketPathFields.adaptive P actual stepStart count a past
  let view := V.view x tape full
  let ctx := tup [context view,retained view]
  let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
  let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C n ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
  have hFullLength : full.length = start+count := by
    dsimp only [full]
    rw [List.length_append,List.length_map,adaptiveRecords_length,hPast]
  have hFullPrefix : past <+: full := ⟨_,rfl⟩
  have hFrozen := hAt full hFullPrefix
  have hCuts (tr : Transcript) (hAfter : start ≤ tr.length) (hBefore : tr <+: full) :
      R.stateAt split tracks first cap tr = some state ∧ retained (V.view x tape tr) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
    have hP : past <+: tr := List.prefix_iff_eq_take.mpr
      ((List.prefix_iff_eq_take.mp hFullPrefix).trans (by
        rw [List.prefix_iff_eq_take.mp hBefore,List.take_take,min_eq_left (hPast.trans_le hAfter)]))
    exact ⟨(hAt tr hP).1,(hAt tr hP).2.1,(hAt tr hP).2.2.1⟩
  have hNext (r : Fin count) (table : Str) :
      live (full.take (start+r.val)) (targetCompletedLogicalGates lam C r.val) = some table →
      V.next (V.view x tape (full.take (start+r.val))) = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
        (tup [V.view x tape (full.take (start+r.val)),table]) := by
    let tr := full.take (start+r.val)
    have hL : tr.length = start+r.val := List.length_take_of_le (by rw [hFullLength]; exact Nat.add_le_add_left r.isLt.le _)
    have hEarlier : past.length ≤ start+r.val := by rw [hPast]; exact Nat.le_add_right ..
    have hPrefix : past <+: tr := List.prefix_iff_eq_take.mpr
      ((List.prefix_iff_eq_take.mp hFullPrefix).trans (by dsimp only [tr]; rw [List.take_take,min_eq_left hEarlier]))
    exact hDispatch tr hPrefix r hL.symm table
  have hFinal : replay n = live full n := by
    change (((targetLiveCompiledInstructions lam C n ctx).take n).foldl _ _) = _
    rw [List.take_of_length_le (by simp only [targetLiveCompiledInstructions,List.length_map,List.length_range,le_rfl])]
    rfl
  have hOutput' : TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape full R.π (replay n) :=
    hFinal.symm ▸ hOutput full hFullPrefix hFullLength
  have hRecords (j : ℕ) (hj : j < count) :
      (full.getD (start+j) ([],[])).2.take cap = (List.ofFn (S.raw j)).take cap := by
    have h := NativePacketPathFields.adaptive_raw_at P actual stepStart count a past j hj
    change List.ofFn (S.raw j) = (full.getD (past.length+j) ([],[])).2 at h
    rw [hPast] at h
    exact congrArg (fun r : Str => r.take cap) h.symm
  have hWidths : hasWidth ↔ ∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (S.raw j)).take cap).length := by
    change (∀ j < count, _) ↔ _
    apply forall_congr'
    intro j
    refine imp_congr_right (fun hj => ?_)
    have hStep := NativePacketPathFields.adaptive_step P actual stepStart count a past j hj
    change S.step j = nativePacketProverStep P (stepStart+j) at hStep
    rw [List.length_take,List.length_ofFn,hStep]
  have hFull : (adaptivePath P actual stepStart count a past ψ).1 = full :=
    congrArg Prod.fst (adaptivePath_eq_replay P actual stepStart count a past ψ)
  change (decision (adaptivePath P actual stepStart count a past ψ).1 = some (List.ofFn z) → _) ∧
    (hasWidth → ∀ d, strict d a → (decision (adaptivePath P actual stepStart count a past ψ).1 = some (List.ofFn z)) ∧ _)
  rw [hFull]
  constructor
  · intro hAccept
    obtain ⟨hWidths',hUnique⟩ := targetSuccessfulRefinement_of_actualOutput hContext hSendContext hSeedSpec hRoots hPrepare split tracks
      hHadamard hHStep hCCZ hCStep hCmd hSend V lam C hOut tape full ambient first offsetBits gates reports S.step S.msg S.raw z
      B R hJobs hDepth state initial hPerm hRoster hCuts hOffset hBounds hFrozen.2.2.2 hFullLength hGates hReports hRecords hOutput' hAccept
    exact ⟨hWidths.mpr hWidths',hUnique⟩
  · intro hGood d hPass
    have hOrder (i : TargetCCZIndex lam C) : targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C offsetBits tape) = (book d).order i.val := by
      funext g
      exact ((d.withOutput z).padRefinement_order order i g).symm
    have hMember (i g) : targetRefinedCCZMember (book d) i.val g = selected d (i,g) := by
      let E := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz
      have h := (d.withOutput z).reindexed_member (selected d) i g
      change targetRefinedCCZMember ((d.withOutput z).padRefinement (E.symm (selected d))) i.val g = _
        at h
      rw [show E.symm (selected d) = order from E.symm_apply_apply order] at h
      exact h
    obtain ⟨hAccepted,hSent⟩ := targetSelectedGuard_onActualLayout hContext hSendContext hSeedSpec hRoots hPrepare split tracks
      hHadamard hHStep hCCZ hCStep hCmd hSend hSendH hSendZ hWrap V lam C hOut tape full ambient first offsetBits gates reports
      (book d) S.step S.msg S.raw (selected d) z B R hJobs hDepth state initial hPerm hRoster hCuts hOffset hBounds hFrozen.2.2.2
      hFullLength hGates hReports hRecords hNext hOutput' (hWidths.mp hGood) hOrder hMember hPass
    refine ⟨hAccepted,fun j hj => ?_⟩
    let tr := full.take (start+j)
    have hL : tr.length = start+j := List.length_take_of_le (by rw [hFullLength]; exact Nat.add_le_add_left hj.le _)
    rw [hPast]
    change (V.next (V.view x tape tr)).take cap = (input.command split tracks (selected d) gates reports (tr.length-start)).take cap
    rw [hL,Nat.add_sub_cancel_left]
    exact congrArg (fun s : Str => s.take cap) (hSent ⟨j,hj⟩)

end QSampVerif
