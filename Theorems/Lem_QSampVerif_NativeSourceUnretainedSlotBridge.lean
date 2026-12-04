import Theorems.Lem_QSampVerif_NativeSourcePositiveSideSlotBound
import Theorems.Lem_QSampVerif_NativeSourceSparseUnretainedSlot

set_option autoImplicit false
set_option maxRecDepth 12600
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix

/-- The actual stationary slots of the native side chronology satisfy
the guarded original raw-reply equation for the exact advice law. -/
theorem nativeSourceUnretainedSlotBridge {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (R : ∀ k, ℕ → NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1)) :
    let A := NativeSourceMarkedAdvice S κ L
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length rounds
    let keep := fixed.retain S C₀ κ L d modes
    let rank := nativeSparseChartCount keep
    let policy := rspIndexedMarkedPolicy C₀ d modes coins tape
    let request := rspIndexedRequest C₀ d modes coins
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    let grow := fixed.sparseWindowGrowth S C₀ d κ L modes
    let U (k i : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) (sourceFirstDecoder code) (fun _ => request i)
    let hLength : windows.tagged.length = rounds := by simp [windows,rspSourceKeepWindows_tagged]
    ∀ (j : Fin windows.tagged.length) (_hTag : (windows.tagged.get j).2 = false)
      (_hFit : ∀ a : A, let msg := (draw a).message S reference C₀ d κ L modes (Fin.cast hLength j) false
        (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
      (_hSecond : match request j.val with
        | .test trial => trial.second.answerBits ≤ clip
        | .prepare _ => True)
      (h : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth P.n (rank j.val))),
      nativeSourceWindowSlotLinearOn windows rank grow U R j (nativeSourceRecordDyad (n := P.n) h ψ) =
        ∑ p : A × ScheduledHistoryReport P j.val,
          (nativeSourceMarkedAdviceWeight S κ L p.1 * (if nativeSourceSelectedReport right (policy j.val) p.2 then 1 else 0)) •
          nativeSourceRecordDyad (n := P.n) (h ++ [(draw p.1).rawPublicRecord S reference C₀ d κ L modes code clip j.val p.2])
            ((draw p.1).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j.val p.2 ψ) := by
  intro A fixed coins windows keep rank policy request draw grow U hLength j hTag hFit hSecond h ψ
  let i := Fin.cast hLength j
  have hTags := fixed.sparseWindowTag S C₀ d κ L modes j
  have hKeep : keep i.val = false := (congrArg Prod.snd hTags).symm.trans hTag
  have hIndex : (windows.tagged.get j).1 = j.val := congrArg Prod.fst hTags
  have hRank : rank j.val = rank (j.val+1) := by
    have hp := grow j
    rw [hTag] at hp
    exact hp.symm
  have hReal : policy j.val = .real := fixed.retain_false_policy S C₀ κ L d modes i.val
    (fun hh => Bool.noConfusion (hKeep.symm.trans hh))
  have hStart := nativeSourceWindowSlotLinearOn_stationary windows rank grow U R j hTag hRank
    (nativeSourceRecordDyad (n := P.n) h ψ)
  rw [hIndex] at hStart
  have hRaw := nativeSourceSparseUnretainedSlot_average S reference right P C₀ d κ L modes code clip anchor setup tape baseline i h
    hKeep hFit hSecond ψ
  refine hStart.trans (hRaw.trans ?_)
  let value (a : A) (p : ScheduledHistoryReport P j.val) :=
    nativeSourceRecordDyad (n := P.n) (h ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
      ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j.val p ψ)
  have hRecord (a : A) (p : ScheduledHistoryReport P j.val) :
      (draw a).rawPublicRecord S reference C₀ d κ L modes code clip j.val p =
        (draw a).publicRecordAt S reference C₀ d κ L modes code clip i p := dif_pos i.isLt
  change (∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ p : ScheduledHistoryReport P j.val, value a p) = _
  calc
    _ = ∑ a : A, ∑ p : ScheduledHistoryReport P j.val, nativeSourceMarkedAdviceWeight S κ L a • value a p := by
      simp only [Finset.smul_sum]
    _ = ∑ p : A × ScheduledHistoryReport P j.val, nativeSourceMarkedAdviceWeight S κ L p.1 • value p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : A × ScheduledHistoryReport P j.val =>
        nativeSourceMarkedAdviceWeight S κ L p.1 • value p.1 p.2)).symm
    _ = _ := by simp only [hReal,nativeSourceSelectedReport,if_true,mul_one,hRecord,value]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
