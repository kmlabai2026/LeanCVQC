import Theorems.Lem_QSampVerif_NativeSourceHistoryTestWin
import Theorems.Lem_QSampVerif_NativeSourceFailureCoinAverage
import Theorems.Lem_QSampVerif_NativeSourcePhaseFormatter
import Theorems.Lem_QSampVerif_NativeSourceOriginalBranchPlacement

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript HonestSourceEval
open scoped BigOperators Classical Matrix

/-- The count's capped keep rank is the actual allocated position,
and the earlier marked count is exactly the number of consumed marks. -/
theorem NativeSourceHistoryInputs.counters_rank {rounds bits t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
    let c := x.counters S right decode C₀ d κ L clip modes p
    rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) t = min modes.length c.keeps.val ∧
      c.marks.val = SourceCounters.tapeCount x.tape.marks c.keeps.val := by
  intro c
  have hKeep := rspIndexedMarkedCounters_log decode C₀ d modes (x.coins S κ L) (scheduledHistoryReplies clip p) x.tape
    (scheduledHistoryBad p) (x.expected S right C₀ d κ L modes) t
  have hMark := rspIndexedMarkedCounters_tape decode C₀ d modes (x.coins S κ L) (scheduledHistoryReplies clip p) x.tape
    (scheduledHistoryBad p) (x.expected S right C₀ d κ L modes) t
  refine ⟨?_,hMark.1⟩
  unfold rspIndexedMarkedKept
  rw [rspKeptIndices_count]
  exact congrArg (min modes.length) hKeep.1.symm

/-- The physical active family used by the step is the one determined
by the observed strict prefix counter and the present retained entry. -/
theorem NativeSourceHistoryInputs.policy_counter {rounds bits t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) t)
    (hKeep : rspIndexedChoice C₀ modes.length d (x.coins S κ L) t = true) :
    let c := x.counters S right decode C₀ d κ L clip modes p
    c.keeps.val < modes.length →
    rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape t =
      sourceSubstitution c.marks.val d (SourceCounters.nextTapeMark x.tape.marks c.keeps.val) (x.tape.familyAt c.keeps.val) := by
  intro c hFit
  have hRank := x.counters_rank S right decode C₀ d κ L clip modes p
  rw [rspIndexedMarkedPolicy,if_pos hKeep,x.tape.substitution_online c _ hRank.1 hRank.2]
  simp [hFit,SourceCounters.nextTapeMark,RSPMarkedTape.familyAt]

theorem NativeSourceHistoryInputs.tag_keepFailure {rounds bits t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) (t+1)) :
    x.tag S right decode C₀ d κ L clip modes p = .keepFailure ↔
      (∃ family, rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape t = .paired family) ∧ p.2.2.1.1 = false := by
  let c := x.counters S right decode C₀ d κ L clip modes p.1
  let coins := x.coins S κ L
  let policy := rspIndexedMarkedPolicy C₀ d modes coins x.tape t
  have hRead : scheduledHistoryBad p t = !p.2.2.1.1 := by
    simp only [scheduledHistoryBad,dif_pos (Nat.lt_succ_self t),nativeArenaHistoryGet]
    rfl
  cases hKeep : rspIndexedChoice C₀ modes.length d coins t
  · have hPolicy : policy = .real := by simp [policy,rspIndexedMarkedPolicy,hKeep]
    change _ ↔ (∃ family, policy = .paired family) ∧ p.2.2.1.1 = false
    rw [hPolicy]
    have hTag : x.tag S right decode C₀ d κ L clip modes p =
        (SourceMarkedReport.test (rspIndexedWin decode C₀ d modes coins (scheduledHistoryReplies clip p) t)
          : SourceMarkedReport SourceDefectFamily).attempt c := by
      have h : rspIndexedChoice C₀ modes.length d (x.coins S κ L) t = false := hKeep
      simp only [NativeSourceHistoryInputs.tag,rspIndexedMarkedCounterReport,h,Bool.false_eq_true,if_false,c,coins]
    rw [hTag]
    cases rspIndexedWin decode C₀ d modes coins (scheduledHistoryReplies clip p) t <;> simp [SourceMarkedReport.attempt]
  · let report := SourceMarkedReport.keep (SourceCounters.nextTapeMark x.tape.marks c.keeps.val)
      (x.tape.familyAt c.keeps.val) (!p.2.2.1.1) (x.expected S right C₀ d κ L modes t)
    have hTag : x.tag S right decode C₀ d κ L clip modes p = report.attempt c := by
      dsimp only [NativeSourceHistoryInputs.tag,rspIndexedMarkedCounterReport]
      rw [if_pos (show rspIndexedChoice C₀ modes.length d (x.coins S κ L) t = true from hKeep),hRead]
    have hFail : report.attempt c = .keepFailure ↔ report.countedFailure c = true := by
      change (if report.countedFailure c then SourceAttempt.keepFailure else .keep) = .keepFailure ↔ _
      cases report.countedFailure c <;> simp
    rw [hTag,hFail]
    change _ ↔ (∃ family, policy = .paired family) ∧ p.2.2.1.1 = false
    simp only [report,SourceMarkedReport.countedFailure]
    by_cases hFit : c.keeps.val < modes.length
    · have he := x.policy_counter S right decode C₀ d κ L clip modes p.1 hKeep hFit
      change policy = _ at he
      rw [← he]
      cases policy <;> cases p.2.2.1.1 <;> simp
    · have hRank := (x.counters_rank S right decode C₀ d κ L clip modes p.1).1
      change rspIndexedMarkedKept C₀ modes.length d coins t = min modes.length c.keeps.val at hRank
      rw [min_eq_left (Nat.le_of_not_gt hFit)] at hRank
      have hNo : SourceCounters.nextTapeMark x.tape.marks c.keeps.val = false := by simp [SourceCounters.nextTapeMark,hFit]
      have hPolicy : policy = .real := by simp [policy,rspIndexedMarkedPolicy,hKeep,hRank,RSPMarkedTape.substitution]
      rw [hNo,hPolicy]
      by_cases hBelow : c.marks.val < d <;> simp [sourceSubstitution,hBelow]

/-- A paired attempt uses the actual forced preparation axes, the
original encrypted first response and the saved clipped diagnosis. -/
theorem NativeSourceHistoryInputs.pairedStep {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (family : SourceDefectFamily)
    (hPolicy : rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape i.val = .paired family)
    (r : ScheduledHistoryReport P i.val) (φ : QState (nativeSourceWidth P.n i.val)) :
    let core := nativeSourceLiveCore P.n i.val
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let coin := x.coins S κ L i.val
    let rank := rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) i.val
    let W := rspPreparationAxes (modes.getD rank .computational) (bitsEquivFin 2 coin.equatorial) (sampleRSPTagAxes bits coin.tags)
    let fresh := sampleRSPTagAxes bits (x.diagnostic i)
    let axes := independentMarkedAxes (markedPreparationChoice (.paired family)) W fresh
    let msg := rspAttemptFirstPacket (.prepare axes) coin
    let decoded := rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coin ((List.ofFn r.1).take clip)
    let selected := independentMarkedStaticContinuationSetting C₀ d i.val modes (x.coins S κ L) x.tape (x.twirl i) (x.phase i)
    x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ =
      nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) (axes,preparationBits decoded) true r.2.1.1
        selected (x.message S reference C₀ d κ L modes i true) r.2.1.2 (r.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
        (nativeChartResponse core first msg φ r.1) := by
  intro core first second coin rank W fresh axes msg decoded selected
  let coins := x.coins S κ L
  have hChoice : rspIndexedChoice C₀ modes.length d coins i.val = true := by
    change (if rspIndexedChoice C₀ modes.length d coins i.val then x.tape.substitution d rank else .real) = .paired family at hPolicy
    cases h : rspIndexedChoice C₀ modes.length d coins i.val
    · simp [h] at hPolicy
    · rfl
  have hKeep : rspChoosePreparation C₀ modes.length d coin.keep = true := hChoice
  have hPair : x.tape.substitution d rank = .paired family := by
    simpa only [rspIndexedMarkedPolicy,hChoice,if_true,coins] using hPolicy
  have hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val = .prepare W := by
    unfold rspIndexedRequest rspAttemptRequestAtCount
    change (if rspChoosePreparation C₀ modes.length d coin.keep then RSPAttemptRequest.prepare W else _) = _
    rw [if_pos hKeep]
  have hPacket : independentMarkedFirstPacket (.prepare W) reference (.paired family) fresh coin = msg :=
    (independentMarkedPhasePacket_label first W reference family fresh coin (sourceFirstDecoder code) r.1).1
  have hRead : x.message S reference C₀ d κ L modes i false = msg := by
    unfold NativeSourceHistoryInputs.message independentMarkedStaticMessage
    have hHalf : (2*i.val+false.toNat)/2 = i.val := by simp
    have hEven : (2*i.val+false.toNat)%2 = 0 := by simp
    simp only [hHalf,hEven,if_true,hRequest]
    change independentMarkedFirstPacket (.prepare W) reference (x.tape.substitution d rank) fresh coin = msg
    rw [hPair,hPacket]
  have hDecoded : independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
      reference code ((List.ofFn r.1).take clip) = (axes,preparationBits decoded) := by
    unfold independentMarkedStaticDiagnosisSetting
    simp only [hRequest]
    change (independentMarkedAxes (markedPreparationChoice (x.tape.substitution d rank)) W fresh,
      markedDefectLabels (decodeFirstReply S (S.gen κ L (List.ofFn coin.keygen)).1 code
        (independentMarkedFirstPacket (.prepare W) reference (x.tape.substitution d rank) fresh coin)
        ((List.ofFn r.1).take clip))) = _
    rw [hPair,hPacket]
    rfl
  let actual := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
    reference code ((List.ofFn r.1).take clip)
  have hActive : markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0 = true := by
    have h : rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val = .paired family := hPolicy
    rw [h]
    rfl
  have hUnfold : x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ =
      nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) actual
        (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0) r.2.1.1
        selected (x.message S reference C₀ d κ L modes i true) r.2.1.2 (r.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
        (nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) φ r.1) := dif_pos i.isLt
  rw [hUnfold,hActive,show actual = _ from hDecoded,hRead]

/-- Losing the current reconstruction bits and the second raw response
returns the exact failure projector mass at the original private coins. -/
theorem nativeBadMass_of_recordedStep {bits : ℕ} (S : QFHEScheme) (P : Prover) (t κ L : ℕ)
    (code : Str) (clip : ℕ) (anchor : Fin 9) (axes : Fin 9 → Axis) (coin : RSPAttemptCoins S κ L bits)
    (φ : QState (nativeSourceWidth P.n t)) (selected : MarkedContinuationSetting) (secondMsg : Str)
    (update : ScheduledHistoryReport P t → QState (nativeSourceWidth P.n (t+1))) :
    let first := markedOriginalStep P (2*t)
    let second := markedOriginalStep P (2*t+1)
    let core := nativeSourceLiveCore P.n t
    let req := RSPAttemptRequest.prepare axes
    let msg := rspAttemptFirstPacket req coin
    (∀ r, r.2.1.1 = false → update r =
      nativeMarkedRoundBranch (placeSourceRound core second) anchor
        (axes, preparationBits (rspAttemptDecode (sourceFirstDecoder code) req coin ((List.ofFn r.1).take clip))) true false
        selected secondMsg r.2.1.2 (r.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
        (nativeChartResponse core first msg φ r.1)) →
    (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip →
    (∑ r : ScheduledHistoryReport P t, if r.2.1.1 = false then bornWeight (update r) else 0) =
      nativeBadMassAtKeys S κ L (nativeOriginalSourceStep P t t false) (nativeOriginalSourceStep P t t true)
        (sourceFirstDecoder code) anchor axes φ coin.keygen coin.encrypt := by
  intro first second core req msg hUpdate hFit
  let e₀ : Qubits first.outW.length ≃ Qubits (placeSourceRound core first).outW.length := placedFirstReplyEquiv first.outW core
  let e₁ : Qubits second.outW.length ≃ Qubits (placeSourceRound core second).outW.length := placedFirstReplyEquiv second.outW core
  let lab (u : Qubits first.outW.length) := compiledCHSHFirstLabel S κ L (Question.frameWidth 9)
    (coin.keygen,coin.encrypt,e₀ u) (req.first.fixedCode (Question.frameWidth 9)) (sourceFirstDecoder code)
  let mass (u : Qubits first.outW.length) (b : Qubits 9) (v : Qubits second.outW.length) :=
    bornWeight (nativeMarkedRoundBranch (placeSourceRound core second) anchor (axes, preparationBits (lab u)) true false
      selected secondMsg b (e₁ v) (nativeChartResponse core first msg φ u))
  have hWord (u : Qubits first.outW.length) : rspAttemptDecode (sourceFirstDecoder code) req coin ((List.ofFn u).take clip) = lab u := by
    have hClip := sourceFirstDecoder_take clip (S.gen κ L (List.ofFn coin.keygen)).1 code
      (req.first.fixedCode (Question.frameWidth 9)) msg (List.ofFn u) hFit
    exact hClip.trans ((congrArg (rspAttemptDecode (sourceFirstDecoder code) req coin)
      (placedFirstReplyEquiv_word first.outW core u).symm).trans
      (rspAttemptDecode_eq_original (sourceFirstDecoder code) req coin (e₀ u)))
  have hTerm (r : ScheduledHistoryReport P t) : (if r.2.1.1 = false then bornWeight (update r) else 0) =
      if r.2.1.1 = false then mass r.1 r.2.1.2 r.2.2 else 0 := by
    by_cases h : r.2.1.1 = false
    · simp only [if_pos h,hUpdate r h,hWord]
      rfl
    · simp only [if_neg h]
  have hFixed (u : Qubits first.outW.length) :
      (∑ b : Qubits 9, ∑ v : Qubits second.outW.length, mass u b v) =
        bornWeight ((1 - canonicalPreparationProjector (Qubits (nativeSourceWidth P.n t)) axes (lab u)) *ᵥ
          (sourceSignedDilation (placeSourceRound core second) anchor *ᵥ nativeChartResponse core first msg φ u)) := by
    calc
      _ = ∑ b : Qubits 9, ∑ v : Qubits (placeSourceRound core second).outW.length,
            bornWeight (nativeMarkedRoundBranch (placeSourceRound core second) anchor (axes,preparationBits (lab u)) true false
              selected secondMsg b v (nativeChartResponse core first msg φ u)) :=
        Finset.sum_congr rfl (fun b _ => e₁.sum_comp _)
      _ = _ := nativeMarkedRoundBranch_bad_bornWeight (placeSourceRound core second) anchor axes (lab u) selected secondMsg _
  calc
    _ = ∑ r : ScheduledHistoryReport P t, if r.2.1.1 = false then mass r.1 r.2.1.2 r.2.2 else 0 :=
      Finset.sum_congr rfl (fun r _ => hTerm r)
    _ = ∑ u : Qubits first.outW.length, ∑ b : Qubits 9, ∑ v : Qubits second.outW.length, mass u b v := by
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,if_true,Bool.true_eq_false,if_false,Finset.sum_const_zero,zero_add]
      rfl
    _ = _ := by
      let bad (v : Qubits (placeSourceRound core first).outW.length) :=
        let decoded := compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (coin.keygen,coin.encrypt,v)
          (req.first.fixedCode (Question.frameWidth 9)) (sourceFirstDecoder code)
        bornWeight ((1 - canonicalPreparationProjector (Qubits (nativeSourceWidth P.n t)) axes decoded) *ᵥ
          (sourceSignedDilation (placeSourceRound core second) anchor *ᵥ response (some (placeSourceRound core first)) msg φ
            (show Outcome (some (placeSourceRound core first)) from v)))
      refine Eq.trans (Finset.sum_congr rfl (fun u _ => (hFixed u).trans ?_)) (e₀.sum_comp bad)
      rw [nativeChartResponse_eq_placedResponse core (nativeSourceLiveCore_strictMono P.n t) first]
      rfl

/-- The next failure has the fixed-coin bad weight exactly when the
current retained entry selects an active family. All other tags have
zero counted failure, including calls after the retained bank is full. -/
theorem NativeSourceHistoryInputs.keepFailureMass {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds)
    (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) (φ : QState (nativeSourceWidth P.n i.val)) :
    let coin := x.coins S κ L i.val
    let rank := rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) i.val
    let W := rspPreparationAxes (modes.getD rank .computational) (bitsEquivFin 2 coin.equatorial) (sampleRSPTagAxes bits coin.tags)
    let fresh := sampleRSPTagAxes bits (x.diagnostic i)
    let policy := rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape i.val
    (∀ axes : Fin 9 → Axis,
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∑ r : ScheduledHistoryReport P i.val,
        if x.tag S right (sourceFirstDecoder code) C₀ d κ L clip modes (p,r) = .keepFailure then
          bornWeight (x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ) else 0) =
      match policy with
      | .paired family =>
        let axes := independentMarkedAxes (markedPreparationChoice (.paired family)) W fresh
        nativeBadMassAtKeys S κ L (nativeOriginalSourceStep P i.val i.val false) (nativeOriginalSourceStep P i.val i.val true)
          (sourceFirstDecoder code) (anchor i) axes φ coin.keygen coin.encrypt
      | _ => 0 := by
  intro coin rank W fresh policy hFit
  have hTag (r : ScheduledHistoryReport P i.val) :
      x.tag S right (sourceFirstDecoder code) C₀ d κ L clip modes (p,r) = .keepFailure ↔
        (∃ family, policy = .paired family) ∧ r.2.1.1 = false :=
    x.tag_keepFailure S right (sourceFirstDecoder code) C₀ d κ L clip modes (p,r)
  cases hPolicy : policy
  case paired family =>
    let axes := independentMarkedAxes (markedPreparationChoice (.paired family)) W fresh
    let selected := independentMarkedStaticContinuationSetting C₀ d i.val modes (x.coins S κ L) x.tape (x.twirl i) (x.phase i)
    have hMass := nativeBadMass_of_recordedStep S P i.val κ L code clip (anchor i) axes coin φ selected
      (x.message S reference C₀ d κ L modes i true) (fun r => x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ)
      (fun r hr => by
        have hStep := x.pairedStep S reference right P C₀ d κ L modes code clip anchor i family hPolicy r φ
        dsimp only at hStep
        simpa only [hr] using hStep) (hFit axes)
    refine Eq.trans (Finset.sum_congr rfl (fun r _ => ?_)) hMass
    exact if_congr (by simpa [hPolicy] using hTag r) rfl rfl
  all_goals
    apply Finset.sum_eq_zero
    intro r _
    apply if_neg
    intro h
    obtain ⟨⟨family,hf⟩,_⟩ := (hTag r).mp h
    rw [hPolicy] at hf
    cases hf

noncomputable def sourceFailureAtCoins {rounds bits t : ℕ} (S : QFHEScheme) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters t modes.length d) (φ : QState (nativeSourceWidth P.n i.val))
    (coin : RSPAttemptCoins S κ L bits) (fresh : Qubits (tagSampleBits bits)) (entry : Bool × Option SourceDefectFamily) : ℝ :=
  let W := rspPreparationAxes (modes.getD c.keeps.val .computational) (bitsEquivFin 2 coin.equatorial) (sampleRSPTagAxes bits coin.tags)
  if rspChoosePreparation C₀ modes.length d coin.keep ∧ c.keeps.val < modes.length ∧ c.marks.val < d ∧ entry.1 then
    match entry.2 with
    | none => 0
    | some family =>
      let axes := independentMarkedAxes (markedPreparationChoice (.paired family)) W (sampleRSPTagAxes bits fresh)
      nativeBadMassAtKeys S κ L (nativeOriginalSourceStep P i.val i.val false) (nativeOriginalSourceStep P i.val i.val true)
        (sourceFirstDecoder code) (anchor i) axes φ coin.keygen coin.encrypt
  else 0

/-- Holding the prefix counter fixed also fixes the retained rank and
stopping condition used by the next failure law. -/
theorem NativeSourceHistoryInputs.keepFailureMass_counter {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds)
    (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) (φ : QState (nativeSourceWidth P.n i.val))
    (c : SourceCounters i.val modes.length d)
    (hCount : x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p = c) :
    let coin := x.coins S κ L i.val
    (∀ axes : Fin 9 → Axis,
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∑ r : ScheduledHistoryReport P i.val,
        if x.tag S right (sourceFirstDecoder code) C₀ d κ L clip modes (p,r) = .keepFailure then
          bornWeight (x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ) else 0) =
      sourceFailureAtCoins S P C₀ d κ L modes code anchor i c φ coin (x.diagnostic i)
        (SourceCounters.nextTapeMark x.tape.marks c.keeps.val,x.tape.familyAt c.keeps.val) := by
  intro coin hFit
  refine (x.keepFailureMass S reference right P C₀ d κ L modes code clip anchor i p φ hFit).trans ?_
  dsimp only
  let rank := rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) i.val
  have hRank : rank = min modes.length c.keeps.val := by
    have hRank := (x.counters_rank S right (sourceFirstDecoder code) C₀ d κ L clip modes p).1
    exact hRank.trans (congrArg (fun c : SourceCounters i.val modes.length d => min modes.length c.keeps.val) hCount)
  let policy := rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape i.val
  unfold sourceFailureAtCoins
  cases hp : rspIndexedChoice C₀ modes.length d (x.coins S κ L) i.val
  · have hc : rspChoosePreparation C₀ modes.length d coin.keep = false := hp
    simp [rspIndexedMarkedPolicy,hp,hc]
  · have hc : rspChoosePreparation C₀ modes.length d coin.keep = true := hp
    by_cases hSmall : c.keeps.val < modes.length
    · have hPolicy : policy = sourceSubstitution c.marks.val d (SourceCounters.nextTapeMark x.tape.marks c.keeps.val)
          (x.tape.familyAt c.keeps.val) := by
        have hSmall' : (x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p).keeps.val < modes.length := by rw [hCount]; exact hSmall
        exact (x.policy_counter S right (sourceFirstDecoder code) C₀ d κ L clip modes p hp hSmall').trans
          (congrArg (fun k : SourceCounters i.val modes.length d => sourceSubstitution k.marks.val d
            (SourceCounters.nextTapeMark x.tape.marks k.keeps.val) (x.tape.familyAt k.keeps.val)) hCount)
      have hRank' := hRank.trans (min_eq_right hSmall.le)
      have hRankEq : rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) i.val = c.keeps.val := hRank'
      have hPolicyEq : rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape i.val = _ := hPolicy
      simp only [hPolicyEq,hRankEq,hc,hSmall,true_and]
      by_cases hBelow : c.marks.val < d
      · cases hMark : SourceCounters.nextTapeMark x.tape.marks c.keeps.val <;>
          cases hFamily : x.tape.familyAt c.keeps.val <;> simp [sourceSubstitution,hBelow,hMark,hFamily] <;> rfl
      · simp [sourceSubstitution,hBelow]
    · have hRankEq : rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) i.val = modes.length :=
        hRank.trans (min_eq_left (Nat.le_of_not_gt hSmall))
      simp [rspIndexedMarkedPolicy,hp,hc,hSmall,hRankEq,RSPMarkedTape.substitution]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
