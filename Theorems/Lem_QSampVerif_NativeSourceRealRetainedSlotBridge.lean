import Theorems.Lem_QSampVerif_NativeSourcePositiveSideSlotBound
import Theorems.Lem_QSampVerif_NativeSourceSparseRealRetainedSlot

set_option autoImplicit false
set_option maxRecDepth 12600
set_option maxHeartbeats 4800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix

/-- At a real retained original position the native side window uses
the exact full guarded density of the two independently sampled raw
replies and the saved original label. -/
theorem nativeSourceRealRetainedSlotBridge {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (keptAnchor : ℕ → Fin 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) :
    let A := NativeSourceMarkedAdvice S κ L
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length rounds
    let keep := fixed.retain S C₀ κ L d modes
    let rank := nativeSparseChartCount keep
    let policy := rspIndexedMarkedPolicy C₀ d modes coins tape
    let request := rspIndexedRequest C₀ d modes coins
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    let grow := fixed.sparseWindowGrowth S C₀ d κ L modes
    let decode := sourceFirstDecoder code
    let choose := nativeWindowChoice reference decode keptAnchor axes
    let U (k i : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) decode (fun _ => request i)
    let hLength : windows.tagged.length = rounds := by simp [windows,rspSourceKeepWindows_tagged]
    ∀ (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily),
    let R := nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right
    ∀ (j : Fin windows.tagged.length) (hTag : (windows.tagged.get j).2 = true) (W : SourceAxisRequest)
      (_hMode : mode ⟨nativeSourceAttemptRank windows j.val,nativeSourceAttemptRank_lt_of_kept windows j hTag⟩ = .inl false)
      (_hRequest : request j.val = .prepare W) (_hReal : policy j.val = .real)
      (_hFit : ∀ a : A, let msg := (draw a).message S reference C₀ d κ L modes (Fin.cast hLength j) false
        (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
      (h : List NativeSourcePublicRecord) (_hAxes : axes (rank j.val) h = W)
      (ψ : QState (nativeSourceWidth P.n (rank j.val))),
      nativeSourceWindowSlotLinearOn windows rank grow U R j (nativeSourceRecordDyad (n := P.n) h ψ) =
        ∑ p : A × ScheduledHistoryReport P j.val,
          (nativeSourceMarkedAdviceWeight S κ L p.1 * (if nativeSourceSelectedReport right (policy j.val) p.2 then 1 else 0)) •
          nativeSourceRecordDyad (n := P.n) (h ++ [(draw p.1).rawPublicRecord S reference C₀ d κ L modes code clip j.val p.2])
            ((draw p.1).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j.val p.2 ψ) := by
  intro A fixed coins pick windows keep rank policy request draw grow decode choose U hLength mode R j hTag W hMode hReq hReal hFit h hAxes ψ
  let i := Fin.cast hLength j
  let k := rank j.val
  have hTags := fixed.sparseWindowTag S C₀ d κ L modes j
  have hKeep : keep i.val = true := (congrArg Prod.snd hTags).symm.trans hTag
  have hIndex : (windows.tagged.get j).1 = j.val := congrArg Prod.fst hTags
  have hRank : k+1 = rank (j.val+1) := by
    have hp := grow j
    rw [hTag] at hp
    exact hp.symm
  have hNow : k = nativeSourceAttemptRank windows j.val := fixed.sparseRank_eq_windowRank S C₀ d κ L modes i.val i.isLt.le
  have hk : k < windows.before.length := hNow.symm ▸ nativeSourceAttemptRank_lt_of_kept windows j hTag
  let retained : Fin windows.before.length := ⟨k,hk⟩
  have hMode' : mode retained = .inl false := (congrArg mode (Fin.ext hNow)).trans hMode
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  have hFirst : first k = nativeOriginalSourceStep P k i.val false := by
    change nativeOriginalRetainedStep P windows false k = nativeOriginalSourceStep P k i.val false
    rw [hNow]
    exact nativeSourceOriginalRetainedStep_atClock P pick modes.length rounds j hTag false
  have hNext : next k = nativeOriginalSourceStep P k i.val true := by
    change nativeOriginalRetainedStep P windows true k = nativeOriginalSourceStep P k i.val true
    rw [hNow]
    exact nativeSourceOriginalRetainedStep_atClock P pick modes.length rounds j hTag true
  have hStart := nativeSourceWindowSlotLinearOn_growing windows rank grow U R j hTag hRank
    (nativeSourceRecordDyad (n := P.n) h ψ)
  rw [hIndex] at hStart
  have hR : R k j.val (nativeSourceRecordDyad (n := P.n) h ψ) =
      nativeRetainedSecondTransform k (next k) (keptAnchor k)
        (nativeSourcePublicTransform S κ L first next choose k (nativeSourceRecordDyad (n := P.n) h ψ)) := by
    let X := nativeSourceRecordDyad (n := P.n) h ψ
    let B := nativeRetainedSecondTransform k (next k) (keptAnchor k)
    let transfer (m : Bool ⊕ SourceDefectFamily) := nativeSourceMarkedSideRetainedDensity S κ L first next choose right k m
    have hSlot : R k j.val = B.comp (transfer (mode retained)) := dif_pos hk
    have hFirstStep : R k j.val X = B (transfer (mode retained) X) :=
      congrArg (fun F : NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1) => F X) hSlot
    have hChoose : (fun j h => {choose j h with ideal := false}) = choose := by
      funext j h
      rfl
    have hModeEval : B (transfer (mode retained) X) = B (transfer (.inl false) X) := congrArg (fun m => B (transfer m X)) hMode'
    have hApply : transfer (.inl false) X = nativeSourcePublicTransform S κ L first next choose k X :=
      congrArg (fun c => nativeSourcePublicTransform S κ L first next c k X) hChoose
    exact hFirstStep.trans (hModeEval.trans (congrArg B hApply))
  have hWindow := nativeSourceRealWindow_fixedCipher S κ L k first next keptAnchor axes reference decode h ψ
  let drawDensity (a b : RoundStep (nativeSourceWidth P.n k)) (w : SourceAxisRequest) : NativeSourcePublicState P.n (k+1) :=
    ∑ c : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L •
      ∑ u : Qubits a.outW.length, ∑ v : Qubits b.outW.length,
        nativeSourceRealRetainedFixedReport k S κ L a b w decode h ψ (c.1,c.2,u) v
  have hWindow' : R k j.val (nativeSourceRecordDyad (n := P.n) h ψ) = drawDensity (first k) (next k) (axes k h) :=
    hR.trans hWindow
  let transport := cast (congrArg (NativeSourcePublicState P.n) hRank)
  have hNormal : (R k j.val) (nativeSourceRecordDyad (n := P.n) h ψ) =
      drawDensity (nativeOriginalSourceStep P k i.val false) (nativeOriginalSourceStep P k i.val true) W :=
    hWindow'.trans ((congrArg (drawDensity (first k) (next k)) hAxes).trans
      (congrArg₂ (fun a b => drawDensity a b W) hFirst hNext))
  have hRaw := nativeSourceSparseRealRetainedSlot_average S reference right P C₀ d κ L modes code clip anchor setup tape baseline i W h
    hKeep hReq hReal hFit ψ
  refine hStart.trans ((congrArg transport hNormal).trans (hRaw.trans ?_))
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
