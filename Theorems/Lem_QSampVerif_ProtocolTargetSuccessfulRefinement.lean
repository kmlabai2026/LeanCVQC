import Theorems.Lem_QSampVerif_ProtocolTargetSuccessfulGateRecords
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalDecodeFromLayout
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedActualReplay
import Theorems.Lem_QSampVerif_ProtocolTargetActualLayoutReplay
import Theorems.Lem_QSampVerif_ProtocolTargetOrderedLowMass
import Theorems.Lem_QSampVerif_ProtocolTargetLiveKeyInjective

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 18500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- One original accepted target transcript has all scheduled report
widths and exactly one strict record on its original physical key tape. -/
theorem targetSuccessfulRefinement_of_actualOutput
    {context sendContext bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback command send : Str → Str}
    {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSeedSpec : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCmd : TargetCCZTranscriptCommandSpec split tracks command) (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (native : ℕ → RoundStep proverWidth) (msg : ℕ → Str) (raw : ∀ k, Qubits (native k).outW.length)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let n := Last lam C
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C n ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    let order (i : TargetCCZIndex lam C × Fin 3) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C offsetBits tape) i.2
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)),
      let keys := B.selectedPadInput R hJobs hDepth state initial
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, (tr.getD (start+j) ([],[])).2.take cap = (List.ofFn (raw j)).take cap) →
      TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (replay n) →
      V.output view = some (List.ofFn output) →
      (∀ j < count, targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length) ∧
      ∃! d : TargetStrictGateTape lam C,
        let b := (d.withOutput output).padRefinement order
        let Rpath := targetNativePauliPath R.π cap b output native msg raw
        let p := keys.tape R.π split tracks b
        Rpath.passes 0 count (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b p).1 := by
  intro x μ v depth view start cap count n ctx advance replay order B R hJobs hDepth state initial keys
    hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hOutput hAccept
  have hClock : start ≤ tr.length := by rw [hLength]; exact Nat.le_add_right ..
  have hFrozen := hAt tr hClock (List.prefix_refl tr)
  have hDone : targetCompletedLogicalGates lam C (tr.length-start) = n := by
    rw [hLength,Nat.add_sub_cancel_left]
    exact targetCompletedLogicalGates_after lam C _ le_rfl
  obtain ⟨hTyped,_,hPresent⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeedSpec hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports B R state
    hPerm hRoster hJobs hDepth hFrozen.1 hFrozen.2.1 hFrozen.2.2 hOffset hBounds hClock
  change (∀ i ≤ targetCompletedLogicalGates lam C (tr.length-start), ∀ t ∈
    ((targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start)) ctx).take i).foldl
      (targetLiveAdvance advance) (some (seed view)), _) at hTyped
  change ((((targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start)) ctx).take
    (targetCompletedLogicalGates lam C (tr.length-start))).foldl (targetLiveAdvance advance) (some (seed view))).isSome = true →
    ∀ i ≤ targetCompletedLogicalGates lam C (tr.length-start), _) at hPresent
  rw [hDone] at hTyped hPresent
  have hAll : ∀ i ≤ n, (replay i).isSome = true := by
    apply hPresent
    change (replay n).isSome = true
    cases h : replay n with
    | none => exact False.elim (by rw [hOutput.1 h] at hAccept; contradiction)
    | some _ => rfl
  have hHave (j : Fin (n+1)) : ∃ table, replay j.val = some table :=
    Option.isSome_iff_exists.mp (hAll j.val (Nat.le_of_lt_succ j.isLt))
  choose table hTable using hHave
  have hCharts (j : Fin (n+1)) :
      ∃ (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C j.val) (protocolPreparationJobs lam C))
        (old : RegisterKeys v (Width lam C)), table j = tup (chart.rows B.place old) := by
    exact hTyped j.val (Nat.le_of_lt_succ j.isLt) (table j) (by change table j ∈ replay j.val; rw [hTable j]; simp)
  choose chart old hRows using hCharts
  have hMove (i : Fin n) : advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val])
      (table i.castSucc) = some (table i.succ) :=
    targetLiveCompiledTrajectory_step_at lam C ctx (seed view) n i i.isLt _ _ (hTable i.castSucc) (hTable i.succ)
  obtain ⟨hBell,hCCZRecord⟩ := targetSuccessfulGateRecords_fromLayout hContext hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep
    V lam C tape tr ambient first offsetBits gates reports native raw B R hJobs hDepth state initial
    (fun i => old i.castSucc) (fun i => chart i.castSucc) hRoster hFrozen.1 hFrozen.2.1 hFrozen.2.2 hOffset hBounds
    hLength hGates hReports hRaw (by
      intro i g
      have h := hMove i
      rw [hRows i.castSucc] at h
      exact congrArg Option.isSome h)
  have hTerminal := targetTerminalDecode_onSuccessfulLayout hOut R.π B.place (chart (Fin.last n)) (old (Fin.last n))
    V tape start tr (replay n) output hOutput ((hTable (Fin.last n)).trans (congrArg some (hRows (Fin.last n)))) hAccept
  have hTerminal' (j : Fin C.outW.length) :
      3*7^v ≤ ((List.ofFn (raw (targetReadGateStart lam C n+j.val))).take cap).length ∧
      MeasurementBasis.z.decode v R.π (old (Fin.last n) (targetOutputSelection lam C hOut j))
        (nativeRawPacket (reports := 1) (fun r => ((List.ofFn (raw (targetReadGateStart lam C n+j.val))).take cap).getD r.val false) 0) =
        some (output j) := by
    let l := Fin.cast (targetTerminalWires_length lam C).symm j
    have hj : targetReadGateStart lam C n+j.val < count := (List.getElem?_eq_some_iff.mp (targetReadRound_terminal lam C l)).choose
    let reply := (tr.getD (start+targetReadGateStart lam C n+j.val) ([],[])).2.take cap
    have hR : reply = (List.ofFn (raw (targetReadGateStart lam C n+j.val))).take cap := by
      dsimp only [reply]
      rw [Nat.add_assoc]
      exact hRaw _ hj
    have h := hTerminal j
    change 3*7^v ≤ reply.length ∧
      MeasurementBasis.z.decode v R.π (old (Fin.last n) (targetOutputSelection lam C hOut j))
        (nativeRawPacket (reports := 1) (fun r => reply.getD r.val false) 0) = some (output j) at h
    rw [hR] at h
    exact h
  have hFits (j : ℕ) (hj : j < count) : targetReadPadWidth v lam C j ≤ ((List.ofFn (raw j)).take cap).length := by
    let r : Fin count := ⟨j,hj⟩
    rcases targetReadRound_cases_at lam C r with ⟨i,q,hGate,hr,_⟩ | ⟨i,a,d,e,u,hGate,hr,_⟩ | ⟨i,hr,_⟩
    · change j = _ at hr
      rw [hr]
      exact (hBell ⟨i,by rw [hGate]; rfl⟩ q hGate).1
    · change j = _ at hr
      rw [hr]
      let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
      exact (hCCZRecord ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩ op hGate).1 u
    · change j = _ at hr
      rw [hr,targetReadPadWidth,targetReadRound_terminal lam C i,targetRoundPadWidth]
      exact (hTerminal' (Fin.cast (targetTerminalWires_length lam C) i)).1
  refine ⟨hFits,?_⟩
  let input := B.selectedPhysicalInput R hJobs hDepth state
  let book (d : TargetStrictGateTape lam C) := (d.withOutput output).padRefinement order
  let selected (d : TargetStrictGateTape lam C) (i : TargetCCZIndex lam C × Fin 3) := targetRefinedCCZMember (book d) i.1.val i.2
  let p (d : TargetStrictGateTape lam C) := keys.tape R.π split tracks (book d)
  let atPad (d : TargetStrictGateTape lam C) (j : Fin (n+1)) := targetGatePadStateAt R.π split tracks (book d) (p d) j.val (Nat.le_of_lt_succ j.isLt)
  let valid (d : TargetStrictGateTape lam C) (j : Fin (n+1)) :=
    TargetSelectedReplayBoundary input (selected d) B.place (atPad d j) (replay j.val)
  let gateTest (d : TargetStrictGateTape lam C) (i : Fin n) :=
    let s := atPad d i.castSucc
    targetCompiledLiteralGateCheck R.π split tracks cap (book d) native raw i.val s.live (s.openFuture i).1
  have hKeys (d : TargetStrictGateTape lam C) (j : Fin (n+1)) (h : valid d j) :
      padComponents (Positions v) ∘ (atPad d j).live = old j := by
    obtain ⟨L,hRows',_⟩ := h
    apply targetLiveRecords_keys_eq (B.place ∘ L.place) (B.place ∘ (chart j).place)
    exact Option.some.inj (hRows'.symm.trans ((hTable j).trans (congrArg some (hRows j))))
  have hOrder (d : TargetStrictGateTape lam C) (i : TargetCCZIndex lam C) :
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = (book d).order i.val := by
    funext g
    exact ((d.withOutput output).padRefinement_order order i g).symm
  have hHCheck (d : TargetStrictGateTape lam C) (i : TargetHadamardIndex lam C)
      (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i.val] = .h q) (h : valid d i.val.castSucc) :
      gateTest d i.val ↔
        decodeBell v R.π (old i.val.castSucc q) (padComponents _ (keys.hadamard i).1)
          (nativeBellRawPair (pairs := 1) (fun r => ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).getD r.val false) 0) =
          some (d.1 i) := by
    let s := atPad d i.val.castSucc
    let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard R.π split tracks (book d) i.val q hGate)) (s.openFuture i.val).1
    have hFresh : fresh = keys.hadamard i := keys.tape_hadamard R.π split tracks (book d) i.val q hGate
    have hOld := congrFun (hKeys d i.val.castSucc h) q
    have hb := (d.withOutput output).padRefinement_hadamard order i
    unfold gateTest
    rw [targetCompiledLiteralGateCheck_at R.π split tracks cap (book d) native raw i.val s (.h q) hGate]
    change (decodeBell v R.π (padComponents _ (s.live q)) (padComponents _ fresh.1) _ = some ((book d).hadamard i.val)) ↔ _
    rw [show padComponents _ (s.live q) = old i.val.castSucc q from hOld,hFresh,show (book d).hadamard i.val = d.1 i from hb]
  have hCCheck (d : TargetStrictGateTape lam C) (i : TargetCCZIndex lam C) (a e f : Fin (Width lam C))
      (hGate : (compiledTargetWord lam C)[i.val] = .ccz a e f) (h : valid d i.val.castSucc) :
      let k := targetReadGateStart lam C i.val.val
      let operand := targetCCZOperandEmbedding lam C i.val ![a,e,f] hGate
      let member := orderedNativeUseMembers (useDecodedBit (d.2 i).2.2)
        (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape))
      let key := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (old i.val.castSucc) (keys.ccz i))
      gateTest d i.val ↔ decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
        (targetCCZNativeRawTape v cap (fun s => (native (k+s.val)).outW.length) (fun s => raw (k+s.val))) = some (d.2 i) := by
    intro k operand member key
    let s := atPad d i.val.castSucc
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz R.π split tracks (book d) i.val ![a,e,f] hGate)) (s.openFuture i.val).1
    have hFresh : fresh = keys.ccz i := keys.tape_ccz R.π split tracks (book d) i a e f hGate
    have hOld : padComponents (Positions v) ∘ s.live = old i.val.castSucc := hKeys d i.val.castSucc h
    have hD : (book d).ccz i.val = d.2 i := (d.withOutput output).padRefinement_ccz order i
    unfold gateTest
    rw [targetCompiledLiteralGateCheck_at R.π split tracks cap (book d) native raw i.val s (.ccz a e f) hGate]
    let src (o : Fin 3 → Bool) (d : UseDecodedRecord) (p : RegisterKeys v (Width lam C)) (f : TargetCCZPhysicalFreshPads v) :=
      targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit d.2.2) o) (targetCCZSelectedGateKeys operand p f)
    change (decodeNativeUse split tracks R.π (originalNativeUseAux (src (book d |>.order i.val) ((book d).ccz i.val) (padComponents _ ∘ s.live) fresh))
      (originalNativeUseKeys (src (book d |>.order i.val) ((book d).ccz i.val) (padComponents _ ∘ s.live) fresh)) _ = some ((book d).ccz i.val)) ↔ _
    rw [← hOrder d i,hD,hOld,hFresh]
  have hHGate (i : TargetHadamardIndex lam C) : ∃ q : Fin (Width lam C), (compiledTargetWord lam C)[i.val] = .h q := by
    cases e : (compiledTargetWord lam C)[i.val] with
    | h q => exact ⟨q,rfl⟩
    | ccz a d f => have he := i.2; rw [e] at he; contradiction
  have hCGate (i : TargetCCZIndex lam C) :
      ∃ a e f : Fin (Width lam C), (compiledTargetWord lam C)[i.val] = .ccz a e f := by
    cases e : (compiledTargetWord lam C)[i.val] with
    | h q => exact (i.2 (by rw [e]; rfl)).elim
    | ccz a d f => exact ⟨a,d,f,rfl⟩
  have hHRecord (i : TargetHadamardIndex lam C) : ∃ y : BellLabel, ∀ q (hGate : (compiledTargetWord lam C)[i.val] = .h q),
      decodeBell v R.π (old i.val.castSucc q) (padComponents _ (keys.hadamard i).1)
        (nativeBellRawPair (pairs := 1) (fun r => ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).getD r.val false) 0) = some y := by
    obtain ⟨q,hq⟩ := hHGate i
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (hBell i q hq).2
    refine ⟨y,fun r hr => ?_⟩
    rw [RealInstr.h.inj (hr.symm.trans hq)]
    exact hy
  have hCRecord (i : TargetCCZIndex lam C) : ∃ y : UseDecodedRecord,
      ∀ a e f : Fin (Width lam C), ∀ hGate : (compiledTargetWord lam C)[i.val] = .ccz a e f,
        let k := targetReadGateStart lam C i.val.val
        let operand := targetCCZOperandEmbedding lam C i.val ![a,e,f] hGate
        let test (d : UseDecodedRecord) :=
          let member := orderedNativeUseMembers (useDecodedBit d.2.2)
            (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape))
          let key := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand (old i.val.castSucc) (keys.ccz i))
          decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
            (targetCCZNativeRawTape v cap (fun s => (native (k+s.val)).outW.length) (fun s => raw (k+s.val))) = some d
        test y ∧ ∀ d, test d → d = y := by
    obtain ⟨a,e,f,hA⟩ := hCGate i
    let op := targetCCZOperandEmbedding lam C i.val ![a,e,f] hA
    obtain ⟨y,hy,hUnique⟩ := (hCCZRecord i op hA).2
    refine ⟨y,?_⟩
    intro a' e' f' hB
    obtain ⟨rfl,rfl,rfl⟩ := RealInstr.ccz.inj (hB.symm.trans hA)
    exact ⟨hy,hUnique⟩
  choose hd hHD using hHRecord
  choose cd hCD using hCRecord
  let d : TargetStrictGateTape lam C := (hd,cd)
  have hLocal (i : Fin n) (h : valid d i.castSucc) : gateTest d i := by
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
      exact (hHCheck d j q hGate h).mpr (hHD j q hGate)
    | ccz a e f =>
      let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
      exact (hCCheck d j a e f hGate h).mpr (hCD j a e f hGate).1
  have hGateMove (i : Fin n) (h : valid d i.castSucc) : valid d i.succ := by
    have hT : replay i.val = some (table i.castSucc) := hTable i.castSucc
    have hv := h
    change TargetSelectedReplayBoundary input (selected d) B.place (atPad d i.castSucc) (replay i.val) at hv
    rw [hT] at hv
    have hStep := (targetSelectedActualReplay_stage hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep
      hCmd hSend V lam C tape tr ambient first offsetBits gates reports (book d) native raw (selected d) B R hJobs hDepth state initial
      hPerm hRoster hAt hOffset hBounds hLength hGates hReports hRaw hFits (hOrder d) (fun _ _ => rfl)
      i (table i.castSucc) (hLocal i h) hv).1
    change TargetSelectedReplayBoundary input (selected d) B.place ((atPad d i.castSucc).advance i)
      (advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) (table i.castSucc)) at hStep
    rw [hMove i] at hStep
    change TargetSelectedReplayBoundary input (selected d) B.place (atPad d i.succ) (replay i.succ.val)
    rw [hTable i.succ]
    exact hStep
  have hStart : valid d 0 := by
    have hKey : padComponents (Positions v) ∘ (atPad d 0).live = initial := by
      funext q
      exact (padComponents (Positions v)).apply_symm_apply _
    refine ⟨targetInitialLiveGeometry v depth lam C,?_,fun _ _ => rfl⟩
    rw [hKey]
    exact congrArg some hSeed
  have hValid : ∀ j, valid d j := Fin.induction hStart hGateMove
  have hPass := (targetOriginalPadTapePasses_iff_at R.π split tracks (book d) (p d)
    (targetCompiledLiteralGateCheck R.π split tracks cap (book d) native raw)).mpr (fun i => hLocal i (hValid i.castSucc))
  have hGuard (d : TargetStrictGateTape lam C) :=
    targetOriginalNativeReadPadTapeEquiv_literalGuard hOut R.π split tracks cap (book d) output native msg raw hFits (p d)
  refine ⟨d,(hGuard d).mpr ⟨hPass,?_⟩,?_⟩
  · intro j
    have hKey := hKeys d (Fin.last n) (hValid (Fin.last n))
    let s := atPad d (Fin.last n)
    have hFinal : s.live = (targetOriginalPadTapeEquiv (targetCompiledGatePadCut R.π split tracks (book d)) 0 n (p d)).1 :=
      TargetGatePadState.remaining_live_final s ▸ targetGatePadStateAt_remaining_live (p d) n le_rfl
    change MeasurementBasis.z.decode v R.π
      (padComponents _ ((targetOriginalPadTapeEquiv (targetCompiledGatePadCut R.π split tracks (book d)) 0 n (p d)).1
        (targetOutputSelection lam C hOut j))) _ = some (output j)
    rw [← hFinal,show padComponents _ (s.live (targetOutputSelection lam C hOut j)) =
      old (Fin.last n) (targetOutputSelection lam C hOut j) from congrFun hKey _]
    exact (hTerminal' j).2
  · intro e hE
    have hPassE := ((hGuard e).mp hE).1
    have hValidE (j : Fin (n+1)) : valid e j :=
      (targetSelectedActualReplay_onStrictTape hContext hSendContext hRoots hPrepare split tracks hHadamard hHStep hCCZ hCStep
        hCmd hSend V lam C tape tr ambient first offsetBits gates reports (book e) native raw (selected e) B R hJobs hDepth state initial
        hPerm hRoster hAt hOffset hBounds hSeed hLength hGates hReports hRaw hFits (hOrder e) (fun _ _ => rfl) hPassE).1 j.val
        (Nat.le_of_lt_succ j.isLt)
    have hTests (i : Fin n) : gateTest e i := targetOriginalPadTapePasses_at R.π split tracks (book e) (p e) _ hPassE i
    apply Prod.ext
    · funext i
      obtain ⟨q,hGate⟩ := hHGate i
      exact Option.some.inj (((hHCheck e i q hGate (hValidE i.val.castSucc)).mp (hTests i.val)).symm.trans (hHD i q hGate))
    · funext i
      obtain ⟨a,f,g,hGate⟩ := hCGate i
      exact (hCD i a f g hGate).2 (e.2 i) ((hCCheck e i a f g hGate (hValidE i.val.castSucc)).mp (hTests i.val))

end QSampVerif
