import Theorems.Lem_QSampVerif_ProtocolTargetCCZDecodeFromLayout
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardDecodeFromLayout
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadTrace

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Successful gate callbacks uniquely identify both the H and CCZ
gate records using the authenticated old table at each original cut. -/
theorem targetSuccessfulGateRecords_fromLayout
    {context bank retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hRoots : TargetCCZRootFromViewSpec roots)
    (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let order (i : TargetCCZIndex lam C) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C))
      (old : Fin (Last lam C) → RegisterKeys v (Width lam C))
      (chart : ∀ i : Fin (Last lam C),
        LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C)),
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let Bell (i : TargetHadamardIndex lam C) (q : Fin (Width lam C)) :=
        decodeBell v R.π (old i.val q) (padComponents _ (keys.hadamard i).1)
          (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).getD j.val false) 0)
      let CCZ (i : TargetCCZIndex lam C) (op : Fin 3 ↪ Fin (Width lam C)) (d : UseDecodedRecord) :=
        let k := targetReadGateStart lam C i.val.val
        let chosen := orderedNativeUseMembers (useDecodedBit d.2.2) (order i)
        let key := targetCCZOriginalUsePads tracks chosen (targetCCZSelectedGateKeys op (old i.val) (keys.ccz i))
        decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
          (targetCCZNativeRawTape v cap (fun s => (native (k+s.val)).outW.length) (fun s => raw (k+s.val)))
      R.roster = B.roster →
      R.stateAt split tracks first cap tr = some state →
      retained view = encOpt (some state.verifierState.code) →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ j < count, (tr.getD (start+j) ([],[])).2.take cap = (List.ofFn (raw j)).take cap) →
      (∀ i : Fin (Last lam C), let g := PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]
        (targetVerifierOption ((if g then cStep else hStep)
          (tup [tup [tup [context view,retained view],unary i.val],tup ((chart i).rows B.place (old i))]))).isSome = true) →
      (∀ (i : TargetHadamardIndex lam C) (q : Fin (Width lam C)), (compiledTargetWord lam C)[i.val] = .h q →
        (targetReadPadWidth v lam C (targetReadGateStart lam C i.val.val) ≤
          ((List.ofFn (raw (targetReadGateStart lam C i.val.val))).take cap).length) ∧ (Bell i q).isSome = true) ∧
      ∀ (i : TargetCCZIndex lam C) (op : Fin 3 ↪ Fin (Width lam C)),
        (compiledTargetWord lam C)[i.val] = .ccz (op 0) (op 1) (op 2) →
        (∀ s : Fin 10, let k := targetReadGateStart lam C i.val.val+s.val
          targetReadPadWidth v lam C k ≤ ((List.ofFn (raw k)).take cap).length) ∧
        ∃! d : UseDecodedRecord, CCZ i op d = some d := by
  intro x μ v depth view start cap count order B R hJobs hDepth state initial old chart keys Bell CCZ
    hRoster hState hRetained hBank hOffset hBounds hLength hGates hReports hRaw hAdvance
  have hBank' : bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] := by
    rw [← hRoster]
    exact hBank
  constructor
  · intro i q hGate
    let k := targetReadGateStart lam C i.val.val
    have hClock := targetReadRound_hadamard lam C i.val q hGate
    have hk : k < count := (List.getElem?_eq_some_iff.mp hClock).choose
    have hRound : start+k < tr.length := by rw [hLength]; exact Nat.add_lt_add_left hk _
    have hStep := hAdvance i.val
    dsimp only at hStep
    rw [hGate,PhysicalEmitter.gateTag] at hStep
    obtain ⟨hWidth,hDecode⟩ := targetHadamardDecode_onSuccessfulLayout hContext hHadamard hHStep
      V lam C tape tr ambient i q hGate (retained view) B R hJobs hDepth state initial (old i.val) (chart i.val) hBank' hRound hStep
    let reply := (tr[start+k]'hRound).2.take cap
    have hR : reply = (List.ofFn (raw k)).take cap := by
      have h := hRaw k hk
      rwa [List.getD_eq_getElem _ _ hRound] at h
    change 2*(3*7^v) ≤ reply.length at hWidth
    change (decodeBell v R.π (old i.val q) (padComponents _ (keys.hadamard i).1)
      (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0)).isSome = true at hDecode
    rw [hR] at hWidth hDecode
    exact ⟨by rw [targetReadPadWidth,hClock,targetRoundPadWidth]; simpa only [Nat.one_mul,two_mul] using hWidth,hDecode⟩
  · intro i op hGate
    let k := targetReadGateStart lam C i.val.val
    let reply (u : ℕ) := ((((tr[start+k+u]?).map Prod.snd).getD []).take cap)
    have hClock (u : Fin 10) := targetReadRound_ccz lam C i.val (op 0) (op 1) (op 2) u hGate
    have hStage (u : Fin 10) : k+u.val < count := (List.getElem?_eq_some_iff.mp (hClock u)).choose
    have hTime : start+k+10 ≤ tr.length := by
      have h := hStage 9
      change k+9 < count at h
      omega
    have hStep := hAdvance i.val
    dsimp only at hStep
    rw [hGate,PhysicalEmitter.gateTag,if_pos rfl,hRetained] at hStep
    obtain ⟨hWidth,hDecode⟩ := targetCCZDecode_onSuccessfulLayout hContext hRoots hPrepare split tracks hCCZ hCStep
      V lam C tape tr ambient first offsetBits gates reports i op hGate B R hJobs hDepth state initial (old i.val) (chart i.val)
      hRoster hState hBank hOffset hBounds hTime hGates hReports hStep
    have hR (u : Fin 10) : reply u = (List.ofFn (raw (k+u.val))).take cap := by
      have h := hRaw (k+u.val) (hStage u)
      rw [List.getD_eq_getElem?_getD] at h
      dsimp only [reply]
      rw [Nat.add_assoc]
      have hOption (a : Option (Str × Str)) :
          (a.map Prod.snd).getD [] = (a.getD ([],[])).2 := by cases a <;> rfl
      rw [hOption]
      exact h
    refine ⟨fun u => ?_,?_⟩
    · have h : (cczUseReadWord u).length*(3*7^v) ≤ (reply u).length := hWidth u
      rw [hR u,cczUseReadWord_width] at h
      change targetReadPadWidth v lam C (k+u.val) ≤ ((List.ofFn (raw (k+u.val))).take cap).length
      rw [targetReadPadWidth,hClock u,targetRoundPadWidth]
      exact h
    · let fits (d : UseDecodedRecord) :=
        let chosen := orderedNativeUseMembers (useDecodedBit d.2.2) (order i)
        let key := targetCCZOriginalUsePads tracks chosen (targetCCZSelectedGateKeys op (old i.val) (keys.ccz i))
        decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
          (useBankRawRecord (targetCCZClippedBankReports v (fun s => reply s))) = some d
      have hEq : fits = fun d => CCZ i op d = some d := by
        funext d
        unfold fits CCZ
        rw [show (fun s : Fin 10 => reply s) = fun s : Fin 10 => (List.ofFn (raw (k+s.val))).take cap from funext hR]
        rw [targetCCZClippedBankReports_decode]
      change ∃! d, fits d at hDecode
      rw [hEq] at hDecode
      exact hDecode

end QSampVerif
