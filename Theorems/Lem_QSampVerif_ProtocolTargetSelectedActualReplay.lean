import Theorems.Lem_QSampVerif_ProtocolTargetSelectedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadInput
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedHadamardStep
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedCCZLayoutStep

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- A single original passing gate installs its next authenticated table.
At CCZ it also identifies each physical send in the gate's replay. -/
theorem targetSelectedActualReplay_stage
    {context sendContext bank retained roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let sends (i : TargetCCZIndex lam C) (table : Str) :=
        ∀ u : Fin 10, let k := targetReadGateStart lam C i.val.val+u.val
          let past := V.view x tape (tr.take (start+targetReadGateStart lam C i.val.val+u.val))
          send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,table]),encOpt (some state.verifierState.code)]) =
            input.command split tracks selected gates reports k
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, ((tr.getD (start+j) ([],[])).2.take cap) = (List.ofFn (raw j)).take cap) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) →
      (∀ i : TargetCCZIndex lam C,
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val) →
      (∀ i g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      ∀ (i : Fin (Last lam C)) (table : Str),
        let s := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
        targetCompiledLiteralGateCheck R.π split tracks cap b native raw i.val s.live (s.openFuture i).1 →
        TargetSelectedReplayBoundary input selected B.place s (some table) →
        TargetSelectedReplayBoundary input selected B.place (s.advance i)
          (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table) ∧
        ∀ h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false, sends ⟨i,h⟩ table := by
  intro x μ v depth view start cap count ctx advance B R hJobs hDepth state initial input keys p sends
    hPerm hRoster hAt hOffset hBounds hLength hGates hReports hRaw hFits hOrder hMember i table s hCheck hCurrent
  have hFrozen := hAt tr (by rw [hLength]; exact Nat.le_add_right ..) (List.prefix_refl tr)
  obtain ⟨chart,hTable,hChart⟩ := hCurrent
  have hTable' : table = tup (chart.rows B.place (padComponents _ ∘ s.live)) := Option.some.inj hTable
  let k := targetReadGateStart lam C i.val
  have hBank : bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] := by
    rw [← hRoster]
    exact hFrozen.2.2
  have hGateCases : (∃ q : Fin (Width lam C), (compiledTargetWord lam C)[i] = .h q) ∨
      ∃ a d e : Fin (Width lam C), (compiledTargetWord lam C)[i] = .ccz a d e := by
    cases (compiledTargetWord lam C)[i] with
    | h q => exact Or.inl ⟨q,rfl⟩
    | ccz a d e => exact Or.inr ⟨a,d,e,rfl⟩
  rcases hGateCases with ⟨q,hGate⟩ | ⟨a,d,e,hGate⟩
  ·
    have hClock := targetReadRound_hadamard lam C i q hGate
    have hk : k < count := (List.getElem?_eq_some_iff.mp hClock).choose
    have hRound : start+k < tr.length := by rw [hLength]; exact Nat.add_lt_add_left hk start
    let reply := (tr[start+k]'hRound).2.take cap
    have hRawH : reply = (List.ofFn (raw k)).take cap := by
      have h := hRaw k hk
      rwa [List.getD_eq_getElem _ _ hRound] at h
    have hFitsH : 2*(3*7^v) ≤ reply.length := by
      rw [hRawH]
      have h := hFits k hk
      rw [targetReadPadWidth,hClock,targetRoundPadWidth] at h
      simpa only [Nat.one_mul,two_mul] using h
    let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard R.π split tracks b i q hGate)) (s.openFuture i).1
    let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
    have hFresh : fresh = keys.hadamard j := keys.tape_hadamard R.π split tracks b i q hGate
    obtain ⟨next,hStepH,hNext⟩ := targetHadamardStep_fromSelectedTape hContext hHadamard hHStep V lam C tape tr ambient
      split tracks selected i q hGate b native raw (retained view) B R hJobs hDepth state chart s hBank hPerm hChart
      hRound hRawH hFitsH (by
        intro L hL
        have h := B.selectedPadInput_hadamard R hJobs hDepth state initial j L hL
        exact ⟨(congrArg (fun p => padComponents _ p.1) hFresh).trans h.1,
          (congrArg (fun p => padComponents _ p.2) hFresh).trans h.2⟩) hCheck
    refine ⟨⟨next,?_,hNext⟩,?_⟩
    · rw [hGate,hTable']
      change targetVerifierOption (hStep (tup [tup [ctx,unary i.val],tup (chart.rows B.place (padComponents _ ∘ s.live))])) = _
      rw [hStepH,targetVerifierOption_encOpt]
    · intro h
      exact (h (by rw [hGate]; rfl)).elim
  ·
    let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
    have hTime : start+k+10 ≤ tr.length := by
      have hLast := (List.getElem?_eq_some_iff.mp (targetReadRound_ccz lam C i a d e 9 hGate)).choose
      change k+9 < count at hLast
      omega
    let reply (u : ℕ) := ((((tr[start+k+u]?).map Prod.snd).getD []).take cap)
    have hStage (u : Fin 10) : k+u.val < count := (List.getElem?_eq_some_iff.mp (targetReadRound_ccz lam C i a d e u hGate)).choose
    have hRawC (u : Fin 10) : reply u = (List.ofFn (raw (k+u.val))).take cap := by
      have h := hRaw (k+u.val) (hStage u)
      rw [List.getD_eq_getElem?_getD] at h
      dsimp only [reply]
      rw [Nat.add_assoc]
      have hOption (a : Option (Str × Str)) :
          (a.map Prod.snd).getD [] = (a.getD ([],[])).2 := by cases a <;> rfl
      rw [hOption]
      exact h
    have hFitsC (u : Fin 10) : (cczUseReadWord u).length*(3*7^v) ≤ (reply u).length := by
      rw [hRawC u]
      have h := hFits (k+u.val) (hStage u)
      rw [targetReadPadWidth,targetReadRound_ccz lam C i a d e u hGate,targetRoundPadWidth] at h
      rw [cczUseReadWord_width]
      exact h
    have hAtC (past : Transcript) (hp : past ∈ tr :: List.ofFn (fun u : Fin 10 => tr.take (start+k+u.val))) :
        R.stateAt split tracks first cap past = some state ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hFrozen.1,hFrozen.2.2⟩
      · obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hp
        have hu : start+k+u.val ≤ tr.length := by have := u.isLt; omega
        have h := hAt (tr.take (start+k+u.val)) (by rw [List.length_take,Nat.min_eq_left hu]; omega) (List.take_prefix _ _)
        exact ⟨h.1,h.2.2⟩
    have hPad := B.selectedPadInput_ccz R hJobs hDepth state initial j
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz R.π split tracks b j.val ![a,d,e] hGate)) (s.openFuture j.val).1
    have hFresh : fresh = keys.ccz j := keys.tape_ccz R.π split tracks b j a d e hGate
    obtain ⟨hSendC,next,hStepC,hNext⟩ := targetCCZSelectedStep_onLayout hContext hSendContext hRoots hPrepare split tracks
      hCCZ hCStep hCmd hSend V lam C tape tr ambient first offsetBits gates reports j a d e hGate b native raw selected
      B R hJobs hDepth state chart s hRoster hAtC hOffset hBounds hTime hGates hReports hRawC hFitsC
      (fun q => (hPad.1 q).trans (congrArg (fun p => padComponents _ (p.1 q)) hFresh.symm))
      (fun A q => (hPad.2 A q).trans (congrArg (fun p => padComponents _ (p.2 q)) hFresh.symm))
      (hOrder j) (hMember j) hChart hCheck
    refine ⟨⟨next,?_,hNext⟩,?_⟩
    · rw [hGate,hTable']
      change targetVerifierOption (cStep (tup [tup [tup [context view,retained view],unary i.val],
      tup (chart.rows B.place (padComponents _ ∘ s.live))])) = _
      rw [hFrozen.2.1,hStepC,targetVerifierOption_encOpt]
    · intro h u
      rw [hTable']
      exact hSendC u

/-- The original verifier's live replay has the literal fresh pad and
physical chart at every compiled boundary on a strict native path. -/
theorem targetSelectedActualReplay_onStrictTape
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C (Last lam C) ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let sends (i : TargetCCZIndex lam C) (table : Str) :=
        ∀ u : Fin 10, let k := targetReadGateStart lam C i.val.val+u.val
          let past := V.view x tape (tr.take (start+targetReadGateStart lam C i.val.val+u.val))
          send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,table]),encOpt (some state.verifierState.code)]) =
            input.command split tracks selected gates reports k
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, ((tr.getD (start+j) ([],[])).2.take cap) = (List.ofFn (raw j)).take cap) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) →
      (∀ i : TargetCCZIndex lam C,
        targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val) →
      (∀ i g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      targetOriginalPadTapePasses (targetCompiledGatePadCut R.π split tracks b)
        (targetCompiledLiteralGateCheck R.π split tracks cap b native raw) 0 (Last lam C) p →
      (∀ j (hj : j ≤ Last lam C),
        TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p j hj) (replay j)) ∧
      ∀ i : TargetCCZIndex lam C, ∀ table, replay i.val.val = some table → sends i table := by
  intro x μ v depth view start cap count ctx advance replay B R hJobs hDepth state initial input keys p sends
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hFits hOrder hMember hPass
  have hSeedKeys : padComponents (Positions v) ∘ (targetGatePadStateAt R.π split tracks b p 0 (Nat.zero_le _)).live = initial := by
    funext q
    exact (padComponents (Positions v)).apply_symm_apply _
  have hBase : TargetSelectedReplayBoundary input selected B.place
      (targetGatePadStateAt R.π split tracks b p 0 (Nat.zero_le _)) (some (seed view)) := by
    refine ⟨targetInitialLiveGeometry v depth lam C,?_,fun _ _ => rfl⟩
    rw [hSeedKeys,hSeed]
  have hStepAt (i : Fin (Last lam C)) (table : Str)
      (hCurrent : TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p i.val i.isLt.le) (some table)) :
      let s := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
      TargetSelectedReplayBoundary input selected B.place (s.advance i)
        (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) table) ∧
      ∀ h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false, sends ⟨i,h⟩ table := by
    intro s
    exact targetSelectedActualReplay_stage hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep
      hCCZ hCStep hCmd hSend V lam C tape tr ambient first offsetBits gates reports b native raw selected
      B R hJobs hDepth state initial hPerm hRoster hAt hOffset hBounds hLength hGates hReports hRaw hFits hOrder hMember
      i table (targetOriginalPadTapePasses_at R.π split tracks b p _ hPass i) hCurrent
  have hReplay := targetSelectedReplay_onStrictTape input selected B.place R.π split tracks b p ctx (seed view) advance hBase
    (fun i table current => (hStepAt i table current).1)
  refine ⟨hReplay,?_⟩
  intro i table hTable
  have hNow := hReplay i.val.val i.val.isLt.le
  change TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p i.val.val i.val.isLt.le)
    (replay i.val.val) at hNow
  rw [hTable] at hNow
  exact (hStepAt i.val table hNow).2 i.2

end QSampVerif
