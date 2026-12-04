import Theorems.Lem_QSampVerif_NativeSourceHistoryStoppedPayoff

set_option autoImplicit false
set_option maxRecDepth 9600
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

private theorem substitution_family_congr {K : ℕ} {a b : RSPMarkedTape K}
    (hMarks : a.marks = b.marks) (hFamily : ∀ i, a.marks i = true → a.families i = b.families i)
    (d k : ℕ) : a.substitution d k = b.substitution d k := by
  by_cases hk : k < K
  · have hM : ∀ j, a.marks j = b.marks j := congrFun hMarks
    simp only [RSPMarkedTape.substitution,if_pos hk,RSPMarkedTape.familyAt,dif_pos hk,SourceCounters.nextTapeMark,hMarks]
    cases h : b.marks ⟨k,hk⟩ with
    | false => simp only [sourceSubstitution,if_false,Bool.false_eq_true]
    | true => rw [hFamily ⟨k,hk⟩ ((hM _).trans h)]
  · simp only [RSPMarkedTape.substitution,if_neg hk]

private theorem advance_family_congr {n K d : ℕ} (c : SourceCounters n K d)
    (mark bad expected : Bool) (a b : Option SourceDefectFamily) (h : mark = true → a = b) :
    (SourceMarkedReport.keep mark a bad expected).advance c = (SourceMarkedReport.keep mark b bad expected).advance c := by
  cases mark
  · simp only [SourceMarkedReport.advance,SourceMarkedReport.countedFailure,SourceMarkedReport.newAbort,
      SourceMarkedReport.marked,sourceSubstitution,Bool.false_eq_true,if_false]
  · rw [h rfl]

private theorem markedCounters_family_congr {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (bad expected : ℕ → Bool)
    (a b : RSPMarkedTape modes.length) (hMarks : a.marks = b.marks)
    (hFamily : ∀ i, a.marks i = true → a.families i = b.families i) (n : ℕ) :
    rspIndexedMarkedCounters decode C₀ d modes coins reply a bad expected n =
      rspIndexedMarkedCounters decode C₀ d modes coins reply b bad expected n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let k := (rspIndexedMarkedCounters decode C₀ d modes coins reply b bad expected n).keeps.val
    simp only [rspIndexedMarkedCounters,ih,rspIndexedMarkedCounterReport,hMarks]
    by_cases h : rspIndexedChoice C₀ modes.length d coins n = true
    · simp only [if_pos h]
      apply advance_family_congr
      change SourceCounters.nextTapeMark b.marks k = true → a.familyAt k = b.familyAt k
      by_cases hk : k < modes.length
      · intro hm
        simp only [RSPMarkedTape.familyAt,dif_pos hk]
        exact hFamily ⟨k,hk⟩ ((congrFun hMarks _).trans (by simpa only [SourceCounters.nextTapeMark,dif_pos hk] using hm))
      · simp only [RSPMarkedTape.familyAt,dif_neg hk,implies_true]
    · simp only [if_neg h]

attribute [local irreducible] nativeMarkedRoundBranch nativeChartResponse

private theorem historyStep_family_congr {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (tape : RSPMarkedTape modes.length)
    (hMarks : x.tape.marks = tape.marks) (hFamily : ∀ i, x.tape.marks i = true → x.tape.families i = tape.families i) :
    x.step S reference right P C₀ d κ L modes code clip anchor =
      ({x with tape := tape}).step S reference right P C₀ d κ L modes code clip anchor := by
  let y : NativeSourceHistoryInputs rounds modes.length bits := {x with tape := tape}
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  have hSub (j : ℕ) : x.tape.substitution d j = y.tape.substitution d j := substitution_family_congr hMarks hFamily d j
  have hPolicy (j : ℕ) : rspIndexedMarkedPolicy C₀ d modes coins x.tape j = rspIndexedMarkedPolicy C₀ d modes coins y.tape j := by
    simp only [rspIndexedMarkedPolicy,hSub]
  funext j report ψ
  by_cases hj : j < rounds
  · let i : Fin rounds := ⟨j,hj⟩
    have hMsg (b : Bool) : x.message S reference C₀ d κ L modes i b = y.message S reference C₀ d κ L modes i b := by
      simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,y]
      have hs := hSub (rspIndexedMarkedKept C₀ modes.length d coins ((2*i.val+b.toNat)/2))
      change x.tape.substitution d _ = tape.substitution d _ at hs
      rw [hs]
    let diagnosis (v : NativeSourceHistoryInputs rounds modes.length bits) :=
      independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes v.original v.tape (v.diagnostic i) reference code
        ((List.ofFn report.1).take clip)
    have hDiag : diagnosis x = diagnosis y := by
      simp only [diagnosis,independentMarkedStaticDiagnosisSetting,y]
      have hs := hSub (rspIndexedMarkedKept C₀ modes.length d coins j)
      change x.tape.substitution d _ = tape.substitution d _ at hs
      rw [hs]
    let continuation (v : NativeSourceHistoryInputs rounds modes.length bits) :=
      independentMarkedStaticContinuationSetting C₀ d j modes coins v.tape (v.twirl i) (v.phase i)
    have hCont : continuation x = continuation y := by
      simp only [continuation,independentMarkedStaticContinuationSetting]
      rw [hPolicy]
    simp only [NativeSourceHistoryInputs.step,dif_pos hj]
    have ha : markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape j) 0 =
        markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins y.tape j) 0 := congrArg (fun p => markedPolicyRecord right p 0) (hPolicy j)
    let actual (args : DefectSetting × MarkedContinuationSetting × Bool × Str × Str) :=
      nativeMarkedRoundBranch (placeSourceRound (nativeSourceLiveCore P.n j) (markedOriginalStep P (2*j+1))) (anchor i)
        args.1 args.2.2.1 report.2.1.1 args.2.1 args.2.2.2.2 report.2.1.2
        (report.2.2 ∘ Fin.cast (placeSourceRound_report_length (nativeSourceLiveCore P.n j) (markedOriginalStep P (2*j+1))))
        (nativeChartResponse (nativeSourceLiveCore P.n j) (markedOriginalStep P (2*j)) args.2.2.2.1 ψ report.1)
    let args (v : NativeSourceHistoryInputs rounds modes.length bits) :
        DefectSetting × MarkedContinuationSetting × Bool × Str × Str :=
      (diagnosis v, continuation v, markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins v.tape j) 0,
        v.message S reference C₀ d κ L modes i false, v.message S reference C₀ d κ L modes i true)
    have hArgs : args x = args y := Prod.ext hDiag (Prod.ext hCont (Prod.ext ha (Prod.ext (hMsg false) (hMsg true))))
    change actual (args x) = actual (args y)
    exact congrArg actual hArgs
  · simp only [NativeSourceHistoryInputs.step,dif_neg hj]

/-- Changing family tickets at unmarked ranks leaves every original
raw branch and its final original counters unchanged. -/
theorem nativeSourceHistoryCounterPayoff_unmarkedFamily_congr {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (pay : SourceCounters rounds modes.length d → ℝ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (tape : RSPMarkedTape modes.length)
    (hMarks : x.tape.marks = tape.marks) (hFamily : ∀ i, x.tape.marks i = true → x.tape.families i = tape.families i) :
    nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay x =
      nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay {x with tape := tape} := by
  let y : NativeSourceHistoryInputs rounds modes.length bits := {x with tape := tape}
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  have hSub (j : ℕ) : x.tape.substitution d j = y.tape.substitution d j := substitution_family_congr hMarks hFamily d j
  have hPolicy (j : ℕ) : rspIndexedMarkedPolicy C₀ d modes coins x.tape j = rspIndexedMarkedPolicy C₀ d modes coins y.tape j := by
    simp only [rspIndexedMarkedPolicy,hSub]
  let step (v : NativeSourceHistoryInputs rounds modes.length bits) := v.step S reference right P C₀ d κ L modes code clip anchor
  have hStep : step x = step y :=
    historyStep_family_congr S reference right P C₀ d κ L modes code clip anchor x tape hMarks hFamily
  have hExpected : x.expected S right C₀ d κ L modes = y.expected S right C₀ d κ L modes := by
    funext j
    by_cases hj : j < rounds
    · simp only [NativeSourceHistoryInputs.expected,dif_pos hj]
      exact congrArg (fun p => markedPolicyRecord right p 2) (hPolicy j)
    · simp only [NativeSourceHistoryInputs.expected,dif_neg hj]
  change _ = nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay y
  unfold nativeSourceHistoryCounterPayoff
  apply Finset.sum_congr rfl
  intro p _
  have hCount : x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p =
      y.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p := by
    unfold NativeSourceHistoryInputs.counters
    rw [← hExpected]
    exact markedCounters_family_congr (sourceFirstDecoder code) C₀ d modes coins (scheduledHistoryReplies clip p)
      (scheduledHistoryBad p) (x.expected S right C₀ d κ L modes) x.tape tape hMarks hFamily rounds
  have hMass : bornWeight (nativeArenaHistoryKet (step x) (zeroState P.n) rounds p) =
      bornWeight (nativeArenaHistoryKet (step y) (zeroState P.n) rounds p) := by rw [hStep]
  exact congrArg₂ (· * ·) (congrArg pay hCount) hMass

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
