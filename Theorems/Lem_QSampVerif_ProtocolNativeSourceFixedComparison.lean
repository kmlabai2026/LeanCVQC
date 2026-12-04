import Theorems.Lem_QSampVerif_ProtocolNativeSourceFixedWordCompiler
import Theorems.Lem_QSampVerif_NativeSourceOriginalClockCompiler
import Theorems.Lem_QSampVerif_NativeSourceOriginalCutBudget
import Theorems.Lem_QSampVerif_NativeSourceConfiguredClockReadout
import Theorems.Lem_QSampVerif_NativeSourceFixedClockTestSupport

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open MarkedSourcePrepass
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape protocolGroupedSourceEffect
attribute [local irreducible] nativeSourceClockModeHistory nativeSourceLabelKetDensity NativeSourceLoggedCall.labelStep

/-- Fix the original source setup and all unchallenged advice. The
physical IND-CPA experiment then has exactly the original stopped-word
observable, including all attempts, the Bell reply and the accepted suffix. -/
theorem protocolNativeSourceFixedComparison {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) :
    ∃ cost : Polynomial ℕ, ∀ (lam : ℕ) (C : TargetCircuit) (base : Str) (P : Prover)
      (D : QDistinguisher) (_hD : D.inW.Nodup) (outWidth B : ℕ),
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let κ := p.security
      let L := p.depth
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let cap := V.msgBound x
      let later := base.drop (N*rspAttemptCoinWidth S κ L p.bits)
      let after := V.rounds x-(2*N+1)
      ∀ (_A : RSPPreparedSourceAdvice S κ L cap) (_hCode : p.evalCode = sourceCircuit.code)
        {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S κ L packetSize data gates reports),
        reports ≤ cap → 9 ≤ cap → front.rounds x ≤ V.rounds x →
        (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ z,
          V.output (V.view x tape tr) = some z → z.length = outWidth) →
        κ+L+p.bits+2*P.size+p.evalCode.length ≤ B →
        max (max (max P.size D.size) cap) after ≤ B →
        max (max (max p.calibration p.defect) (max K N)) p.side ≤ B →
        max (max x.length later.length) (rspAttemptCoinWidth S κ L p.bits) ≤ B →
        ∀ (privateSetup : Fin N → RSPAttemptSetupCoins p.bits) (baseline : Fin N → RSPAttemptCipherCoins S κ L)
          (anchor : Fin N → Fin 9) (reference : Question 9),
        let coins := rspSourceSectionCoins privateSetup baseline
        let keep := rspIndexedChoice p.calibration K p.defect coins
        let W := rspSourceKeepWindows keep K N
        let request := rspIndexedRequest p.calibration p.defect p.modes coins
        let atAnchor := nativeSourceWindowKeptAnchor W anchor
        let atAxes (k : ℕ) := nativeSourceWindowKeptAxes W request k []
        ∀ (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
          (mode : Fin W.before.length → SourcePhysicalPhaseMode),
        let rank := nativeSourceAttemptRank W
        let index : Fin W.before.length := ⟨rank cut.val,nativeSourceAttemptRank_lt_of_kept W cut hTag⟩
        let amode := nativeSourceAttemptMode W mode
        let Advice := NativeSourceUnchallengedAdvice S κ L cut amode
        let effect (h : List NativeSourcePublicRecord) := protocolGroupedSourceEffect S p V x P
          (fun z => nativeOutputWord outWidth (some z)) (fun o => D.accept (some (nativeOutputBits outWidth o))) later
          (nativeSourceGroupedLog K request h)
        ∃ T : Advice → NativeSourceGuardedExperiment,
          (∀ rest key cipher, key ≤ B → cipher ≤ B → ∀ word, (T rest).cost key cipher word ≤ cost.eval B) ∧
          ∀ word q, nativeSourceWindowPhysicalWordValue P S κ L (zeroState P.n) W atAnchor (sourceFirstDecoder p.evalCode)
            (fun i _ => request i) reference atAxes effect index mode word q =
            ∑ rest : Advice, nativeSourceUnchallengedAdviceWeight S κ L cut amode * (T rest).value S κ L word q := by
  obtain ⟨stages,hStages⟩ := nativeSourceOriginalClockStages_compile hS
  obtain ⟨cuts,hCuts⟩ := nativeSourceOriginalCutResources_polynomial
  obtain ⟨terminal,hTerminal⟩ := protocolNativeSourceFixedWordCompiler hFront hSuffix hPost hV hCap hPrior hNext
  let pClock := stages+cuts
  let sizePoly := Polynomial.X*pClock+pClock+118*Polynomial.X
  refine ⟨terminal.comp sizePoly,?_⟩
  intro lam C base P D hD outWidth B x plans p κ L K N cap later after A hCode packetSize data gates reports hPackets
    hReports hNine hRounds hOutput hSource hExecutor hPublic hEncoded privateSetup baseline anchor reference coins keep W
    request atAnchor atAxes cut hTag mode rank index amode Advice effect
  have hN : W.tagged.length = N := by simp only [W,rspSourceKeepWindows_tagged,List.length_map,List.length_range]
  have hNB : N ≤ B := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hPublic).1).2).2
  have hKB : K ≤ B := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hPublic).1).2).1
  have hSize : P.size ≤ B := by omega
  obtain ⟨stage,hStageWidth,hVote,hUnretained,hRetained⟩ :=
    hStages P p.calibration p.defect p.modes p.evalCode reference anchor privateSetup baseline B hSource hKB mode
  let common := pClock.eval B
  have hCommon : common = stages.eval B+cuts.eval B := by simp only [common,pClock,Polynomial.eval_add]
  have hStageBound : stages.eval B ≤ common := by rw [hCommon]; omega
  have hCutBound : cuts.eval B ≤ common := by rw [hCommon]; omega
  let other (j : {j : Fin W.tagged.length // j ≠ cut}) := (stage j.val).withGateBound hStageBound
  let k := rank cut.val
  let first := nativeOriginalSourceStep P k cut.val false
  let next := nativeOriginalSourceStep P k cut.val true
  let ca := atAnchor k
  let cutWidth := nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next ca []).outW.length 0
  let width (i : Fin W.tagged.length) := if hi : i = cut then cutWidth else (other ⟨i,hi⟩).width
  have hTape : cutWidth = width cut := by simp only [width,dif_pos (show cut = cut from rfl)]
  have hWidth (i : {j : Fin W.tagged.length // j ≠ cut}) : (other i).width = width i.val := by
    simp only [width,dif_neg i.property]
  have hCutRank : k ≤ B := index.isLt.le.trans (by
    have h := congrArg List.length (rspSourceKeepWindows_spec keep K N).1
    rw [List.length_map,rspKeptIndices,List.length_take] at h
    exact (h.le.trans (Nat.min_le_left _ _)).trans hKB)
  obtain ⟨hCutWidth,hCutGate,hFirst,hSecond⟩ := hCuts P k cut.val ca B hSize hCutRank
  have hCutGate' : numInstr (nativeSourceRetainedWordLoggedCall first next [] ca [] 0).call.circuit ≤ common := hCutGate.trans hCutBound
  have hClock := nativeSourceFixedClockStages S κ L W cut hTag amode common first next ca 0 other hCutGate'
  let hOut : regularTagWidth (nativeSourceWidth P.n k) = nativeSourceWidth P.n (rank (cut.val+1)) :=
    congrArg (nativeSourceWidth P.n) (show k+1 = rank (cut.val+1) by dsimp only [k,rank]; rw [nativeSourceAttemptRank_succ,hTag]; rfl)
  let defaultCut := nativeSourceSelectedClockCall first next [] ca [] 0 hOut hTape
  let tail (j : {j : Fin W.tagged.length // j ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (amode j.val)) :=
    ((other j).run a).withTapeWidth (hWidth j)
  let Call (i : Fin W.tagged.length) := NativeSourceLoggedCall (nativeSourceWidth P.n (rank i.val))
    (nativeSourceWidth P.n (rank (i.val+1))) (width i)
  let calls (rest : Advice) := nativeSourceChallengeAdviceBase (A := Call) S κ L cut amode defaultCut tail rest
  let seed := (privateSetup (Fin.cast hN cut)).1.1.1
  let fixedSetup := privateSetup ∘ Fin.cast hN
  let fixedBase := baseline ∘ Fin.cast hN
  let dummy := fixedBase cut
  let placedCoins (rest : Advice) := rspSourceSectionCoins fixedSetup (nativeSourceUnchallengedCiphers S κ L cut amode rest dummy)
  have hCoins : rspSourceSectionCoins fixedSetup fixedBase = coins := nativeSourceSectionCoins_reindex hN privateSetup baseline
  have hReq (rest : Advice) : rspIndexedRequest p.calibration p.defect p.modes (placedCoins rest) = request :=
    (rspIndexedRequest_sections p.calibration p.defect p.modes fixedSetup
      (nativeSourceUnchallengedCiphers S κ L cut amode rest dummy) fixedBase).trans
      (congrArg (rspIndexedRequest p.calibration p.defect p.modes) hCoins)
  obtain ⟨axes,hPrepare⟩ := nativeSourceClockTag_prepare p.calibration p.defect N p.modes coins cut hTag
  have hSeed : rspChoosePreparation p.calibration K p.defect seed = true := by
    apply nativeSourceFixedClock_preparationSeed p.calibration p.defect p.modes fixedSetup fixedBase cut axes
    rw [hCoins]
    exact hPrepare
  have hVotes (rest : Advice) (j : Fin W.tagged.length) (trial : Trial 9) (hNot : j ≠ cut)
      (hTrial : rspIndexedRequest p.calibration p.defect p.modes (placedCoins rest) j.val = .test trial) :
      NativeSourceClockTestReport sourceCircuit.code trial (placedCoins rest j.val) (calls rest j) := by
    have hTest : NativeSourceClockTestReport p.evalCode trial (placedCoins rest j.val) (calls rest j) :=
      nativeSourceFixedClock_testReport S κ L W cut amode fixedSetup fixedBase dummy p.calibration p.defect
        p.modes p.evalCode other width hWidth rest (calls rest) (hClock.2.1 rest) (by
        intro i a u hu
        rw [hCoins] at hu
        exact hVote i.val a u hu) j trial hNot hTrial
    exact Eq.mp (congrArg (fun code => NativeSourceClockTestReport code trial (placedCoins rest j.val) (calls rest j)) hCode) hTest
  have hLocalWidth (i : Fin W.tagged.length) : width i ≤ common := by
    by_cases hi : i = cut
    · simp only [width,dif_pos hi]
      exact hCutWidth.trans hCutBound
    · simp only [width,dif_neg hi]
      exact (hStageWidth i).trans hStageBound
  let M := sizePoly.eval B
  have hM : M = B*common+common+118*B := by
    simp only [M,sizePoly,common,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  have hLarge : B ≤ M := by rw [hM]; omega
  have hCommonM : common ≤ M := by rw [hM]; omega
  have hTapeBound : Fintype.card (NativeSourceTapeCells width) ≤ M := by
    rw [nativeSourceTapeSlices_width,hM]
    calc
      (∑ i : Fin W.tagged.length, width i) ≤ ∑ _ : Fin W.tagged.length, common := Finset.sum_le_sum fun i _ => hLocalWidth i
      _ = N*common := by simp [Finset.sum_const,hN]
      _ ≤ B*common+common+118*B := (Nat.mul_le_mul_right common hNB).trans (by omega)
  have hLive : nativeSourceWidth P.n W.before.length ≤ M := by
    rw [nativeSourceLiveWidth_eq,hM]
    have hn : P.n ≤ P.size := Nat.le_add_right _ _
    have h := congrArg List.length (rspSourceKeepWindows_spec keep K N).1
    rw [List.length_map,rspKeptIndices,List.length_take] at h
    have hLen : W.before.length ≤ B := (h.le.trans (Nat.min_le_left _ _)).trans hKB
    omega
  -- The later circuit reads the physically compiled slots. Its literal request
  -- and its selected prepare seed are independent of the other ciphertexts.
  have hExperiment (rest : Advice) := by
    have hBudget : max (max (max (max P.size D.size) cap) after) (Fintype.card (NativeSourceTapeCells width)) ≤ M :=
      max_le (hExecutor.trans hLarge) hTapeBound
    have hPrep : ∃ a, rspIndexedRequest p.calibration p.defect p.modes (placedCoins rest) cut.val = .prepare a := by
      exact ⟨axes,(congrFun (hReq rest) cut.val).trans hPrepare⟩
    exact hTerminal lam C base P D hD outWidth M A seed (placedCoins rest) hCode hPackets hReports hNine hSeed hRounds hOutput
      (hPublic.trans hLarge) (hEncoded.trans hLarge) W hN width hBudget (calls rest) cut hTag first next ca (atAxes k) 0 hTape
      (hClock.2.2.1 rest) (hClock.1 rest) hPrep (hVotes rest)
      (fun i => (hClock.2.2.2.1 rest i).trans hCommonM) (hClock.2.2.2.2 rest)
      (fun i => (hLocalWidth i).trans hCommonM) hLive (hFirst.trans (hCutBound.trans hCommonM))
      (hSecond.trans (hCutBound.trans hCommonM))
  let experiment (rest : Advice) := Classical.choose (hExperiment rest)
  refine ⟨experiment,?_,?_⟩
  · intro rest key cipher hKey hCipher word
    rw [Polynomial.eval_comp]
    exact (Classical.choose_spec (hExperiment rest)).1 key cipher (hKey.trans hLarge) (hCipher.trans hLarge) word
  · intro word q
    let readUsing (requests : ℕ → RSPAttemptRequest) (labels : List (Qubits 9)) := protocolGroupedSourceEffect S p V x P
      (fun z => nativeOutputWord outWidth (some z)) (fun o => D.accept (some (nativeOutputBits outWidth o))) later
      (nativeSourceProtectedLog K labels.length requests (fun i => labels.getD i (fun _ => false)))
    let read := readUsing request
    have hRead : read ∘ nativeSourceLabels = effect := by
      funext h
      exact congrArg (protocolGroupedSourceEffect S p V x P (fun z => nativeOutputWord outWidth (some z))
        (fun o => D.accept (some (nativeOutputBits outWidth o))) later) (nativeSourceGroupedLog_labels K request h).symm
    let physical (E : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      nativeSourceWindowPhysicalWordValue P S κ L (zeroState P.n) W atAnchor (sourceFirstDecoder p.evalCode)
        (fun i _ => request i) reference atAxes E index mode word q
    refine (congrArg physical hRead.symm).trans ?_
    let chosen (cipher : RSPAttemptCipherCoins S κ L) := nativeSourceSelectedClockCall first next
      (nativeSourceSelectedMessage S κ L q cipher) ca (word.circuit (nativeSourceWidth P.n k) (atAxes k)) 0 hOut hTape
    let State := NativeSourceLabelState P.n
    let Row (j : Fin W.tagged.length) := State (rank j.val) →ₗ[ℝ] State (rank (j.val+1))
    let advice := nativeSourceChallengeAdviceCall (A := Row) S κ L cut amode
      (fun cipher => (chosen cipher).labelStep) (fun j a => (tail j a).labelStep)
    let average (j : Fin W.tagged.length) : Row j :=
      ∑ a, nativeSourceChallengeAdviceWeight S κ L cut amode j a • advice j a
    have hAverage : average cut = ∑ a, nativeSourceCipherWeight S κ L • (chosen a).labelStep :=
      nativeSourceChallengeAdviceCall_selected_average (A := Row) S κ L cut amode
        (fun a => (chosen a).labelStep) (fun j a => (tail j a).labelStep)
    have hWord := nativeSourceConfiguredClockWord_readout P S κ L (zeroState P.n) keep K N atAnchor
      (sourceFirstDecoder p.evalCode) (fun i _ => request i) reference atAxes read common W rfl cut hTag mode word q other width hWidth
      0 hTape
    refine (hWord ?_ ?_ ?_).trans ?_
    · intro i h history ψ
      exact hUnretained i.val h history ψ
    · intro i h
      let ki := rank i.val.val
      let j : Fin W.before.length := ⟨ki,nativeSourceAttemptRank_lt_of_kept W i.val h⟩
      let localStep := nativeSourceClockModeHistory P S κ L ki i.val.val atAnchor atAxes reference
        (sourceFirstDecoder p.evalCode) (mode j)
      have hOut' : ki+1 = rank (i.val.val+1) := by
        dsimp only [ki,rank]
        rw [nativeSourceAttemptRank_succ,h]
        rfl
      let weight := nativeSourceAttemptAdviceWeight S κ L (amode i.val)
      have hRow : (stage i.val).run = (other i).run := rfl
      have hStored : NativeSourceClockPureReplay (i := i.val) hOut' localStep (stage i.val).run weight := hRetained i.val h
      have hCompatible : NativeSourceClockPureReplay (i := i.val) hOut' localStep (other i).run weight :=
        Eq.mp (congrArg (fun run => NativeSourceClockPureReplay (i := i.val) hOut' localStep run weight) hRow) hStored
      exact nativeSourceFixedClockOther_intertwine_of_eq (n := P.n) (bound := common) (out := ki+1)
        S κ L W cut amode other width hWidth chosen i hOut' localStep localStep rfl hCompatible
    · let localStep := nativeSourceSelectedClockHistory k S κ L first next ca (atAxes k) word q
      exact nativeSourceSelectedClockAt_intertwine_of_eq (n := P.n) (tape := width cut) S κ L W cut hTag
        first next ca (atAxes k) word q 0 hTape average localStep rfl hAverage
    apply nativeSourceFixedClockValue S κ L keep K N (zeroState P.n) cut amode width chosen tail calls read
      (fun rest => (experiment rest).value S κ L word q) hClock.2.1
    intro rest
    let state := NativeSourceLabelState P.n
    let initial : state (rank 0) := Finsupp.single [] (Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n)))
    let testUsing (E : List (Qubits 9) → Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
        nativeSourceLabelObservable P.n (rank W.tagged.length) E (dependentChronologicalApply
          (fun j => state (rank j)) initial W.tagged.length
          (fun i => ((Function.update (calls rest) cut (chosen cipher)) i).labelStep))
    have hReplay := (Classical.choose_spec (hExperiment rest)).2 word q
    exact hReplay.trans (congrArg (testUsing ∘ readUsing) (hReq rest))

end QSampVerif.HNTest.NativeLabel
