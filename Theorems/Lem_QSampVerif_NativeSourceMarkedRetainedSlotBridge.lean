import Theorems.Lem_QSampVerif_NativeSourcePositiveSideSlotBound
import Theorems.Lem_QSampVerif_NativeSourceSparseMarkedSlot

set_option autoImplicit false
set_option maxRecDepth 13200
set_option maxHeartbeats 5200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativePacket
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeSourceMarkedSideFirstDensity nativeSourceMarkedReportDensity
  nativeRetainedSecondTransform nativeSourceRecordDyad

private theorem sourceMarkedRetainedSlot_apply (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (keptAnchor : ℕ → Fin 9)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) (k j : ℕ)
    (hk : k < windows.before.length) (f : SourceDefectFamily) (hMode : mode ⟨k,hk⟩ = .inr f)
    (h : List NativeSourcePublicRecord) (hAnchor : keptAnchor k = (choose k h).anchor)
    (X : NativeSourcePublicState P.n k) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right k j X =
      nativeSourceMarkedCompletedSide k S κ L (first k) (next k) (choose k h).anchor (choose k) f right X := by
  intro first next
  let B (a : Fin 9) := nativeRetainedSecondTransform (n := P.n) k (next k) a
  let transfer (m : Bool ⊕ SourceDefectFamily) := nativeSourceMarkedSideRetainedDensity (n := P.n) S κ L first next choose right k m
  have hSlot : nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right k j =
      (B (keptAnchor k)).comp (transfer (mode ⟨k,hk⟩)) := dif_pos hk
  have hStart := congrArg (fun F : NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1) => F X) hSlot
  have hSwitch := congrArg (fun m => B (keptAnchor k) (transfer m X)) hMode
  have hMove := congrArg (fun a => B a (transfer (.inr f) X)) hAnchor
  unfold nativeSourceMarkedCompletedSide
  exact hStart.trans (hSwitch.trans hMove)

private theorem sourceMarkedRetainedSlot_rawSum {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (keep : ℕ → Bool) (policy : ℕ → SourceSubstitution SourceDefectFamily) (i : Fin rounds) (h : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount keep i.val))) :
    let A := NativeSourceMarkedAdvice S κ L
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    (∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ p : ScheduledHistoryReport P i.val,
      (if nativeSourceSelectedReport right (policy i.val) p then 1 else 0 : ℝ) •
      nativeSourceRecordDyad (n := P.n) (h ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
        ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
    ∑ p : A × ScheduledHistoryReport P i.val,
      (nativeSourceMarkedAdviceWeight S κ L p.1 * (if nativeSourceSelectedReport right (policy i.val) p.2 then 1 else 0)) •
      nativeSourceRecordDyad (n := P.n) (h ++ [(draw p.1).rawPublicRecord S reference C₀ d κ L modes code clip i.val p.2])
        ((draw p.1).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p.2 ψ) := by
  intro A draw
  let value (a : A) (p : ScheduledHistoryReport P i.val) :=
    (if nativeSourceSelectedReport right (policy i.val) p then 1 else 0 : ℝ) •
      nativeSourceRecordDyad (n := P.n) (h ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
        ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)
  have hRecord (a : A) (p : ScheduledHistoryReport P i.val) :
      (draw a).rawPublicRecord S reference C₀ d κ L modes code clip i.val p =
        (draw a).publicRecordAt S reference C₀ d κ L modes code clip i p := dif_pos i.isLt
  change (∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ p : ScheduledHistoryReport P i.val, value a p) = _
  calc
    _ = ∑ a : A, ∑ p : ScheduledHistoryReport P i.val, nativeSourceMarkedAdviceWeight S κ L a • value a p := by
      simp only [Finset.smul_sum]
    _ = ∑ p : A × ScheduledHistoryReport P i.val, nativeSourceMarkedAdviceWeight S κ L p.1 • value p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : A × ScheduledHistoryReport P i.val =>
        nativeSourceMarkedAdviceWeight S κ L p.1 • value p.1 p.2)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [hRecord p.1 p.2,value,smul_smul]

private theorem sourceMarkedReservedSlot_drawAverage (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (keptAnchor : ℕ → Fin 9)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) (k j : ℕ)
    (hk : k < windows.before.length) (f : SourceDefectFamily) (hMode : mode ⟨k,hk⟩ = .inr f)
    (h : List NativeSourcePublicRecord) (hAnchor : keptAnchor k = (choose k h).anchor)
    (ψ : QState (nativeSourceWidth P.n k)) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let X : NativeSourcePublicState P.n k := Finsupp.single h (Matrix.vecMulVec ψ (star ψ))
    nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right k j X =
      nativeSourceMarkedDrawAverage k S κ L (first k) (next k) (choose k h) f right h ψ := by
  intro first next X
  have hSlot : nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right k j X =
      nativeSourceMarkedCompletedSide k S κ L (first k) (next k) (choose k h).anchor (choose k) f right X :=
    sourceMarkedRetainedSlot_apply P S κ L windows keptAnchor choose mode right k j hk f hMode h hAnchor X
  have hAverage : nativeSourceMarkedCompletedSide k S κ L (first k) (next k) (choose k h).anchor (choose k) f right X =
      nativeSourceMarkedDrawAverage k S κ L (first k) (next k) (choose k h) f right h ψ :=
    nativeSourceMarkedCompletedSide_adviceAverage (n := P.n) k S κ L (first k) (next k) (choose k) f right h ψ
  exact hSlot.trans hAverage

/-- At a paired retained original slot the native side transfer is the
exact guarded sum of the original marked raw replies and private advice. -/
theorem nativeSourceMarkedRetainedSlotBridge {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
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
    ∀ (j : Fin windows.tagged.length) (hTag : (windows.tagged.get j).2 = true) (W : SourceAxisRequest) (f : SourceDefectFamily)
      (_hMode : mode ⟨nativeSourceAttemptRank windows j.val,nativeSourceAttemptRank_lt_of_kept windows j hTag⟩ = .inr f)
      (_hRequest : request j.val = .prepare W) (_hPolicy : policy j.val = .paired f)
      (_hFit : ∀ a : A, let msg := (draw a).message S reference C₀ d κ L modes (Fin.cast hLength j) false
        (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
      (h : List NativeSourcePublicRecord) (_hAxes : axes (rank j.val) h = W)
      (_hAnchor : keptAnchor (rank j.val) = anchor (Fin.cast hLength j))
      (ψ : QState (nativeSourceWidth P.n (rank j.val))),
      nativeSourceWindowSlotLinearOn windows rank grow U R j (nativeSourceRecordDyad (n := P.n) h ψ) =
        ∑ p : A × ScheduledHistoryReport P j.val,
          (nativeSourceMarkedAdviceWeight S κ L p.1 * (if nativeSourceSelectedReport right (policy j.val) p.2 then 1 else 0)) •
          nativeSourceRecordDyad (n := P.n) (h ++ [(draw p.1).rawPublicRecord S reference C₀ d κ L modes code clip j.val p.2])
            ((draw p.1).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j.val p.2 ψ) := by
  intro A fixed coins pick windows keep rank policy request draw grow decode choose U hLength mode R j hTag W f hMode hReq hPolicy hFit h hAxes hAnchor ψ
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
  have hMode' : mode retained = .inr f := (congrArg mode (Fin.ext hNow)).trans hMode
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
  let X := nativeSourceRecordDyad (n := P.n) h ψ
  let transport := cast (congrArg (NativeSourcePublicState P.n) hRank)
  have hStart : nativeSourceWindowSlotLinearOn windows rank grow U R j X = transport (R k j.val X) := by
    exact (nativeSourceWindowSlotLinearOn_growing windows rank grow U R j hTag hRank X).trans
      (congrArg (fun j' => transport (R k j' X)) hIndex)
  let c : NativeSourceChoice := ⟨false,anchor i,W,reference,decode⟩
  have hChoice : choose k h = c := by
    change (⟨false,keptAnchor k,axes k h,reference,decode⟩ : NativeSourceChoice) = c
    rw [hAxes,hAnchor]
  let obs (a b : RoundStep (nativeSourceWidth P.n k)) (choice : NativeSourceChoice) : NativeSourcePublicState P.n (k+1) :=
    nativeSourceMarkedDrawAverage k S κ L a b choice f right h ψ
  have hWindow : R k j.val X = obs (first k) (next k) (choose k h) := by
    have hEq : X = Finsupp.single h (Matrix.vecMulVec ψ (star ψ)) := by simp only [X,nativeSourceRecordDyad]
    refine (congrArg (R k j.val) hEq).trans ?_
    exact sourceMarkedReservedSlot_drawAverage P S κ L windows keptAnchor choose mode right k j.val hk f hMode' h rfl ψ
  have hNormal : R k j.val X =
      obs (nativeOriginalSourceStep P k i.val false) (nativeOriginalSourceStep P k i.val true) c :=
    hWindow.trans ((congrArg (obs (first k) (next k)) hChoice).trans (congrArg₂ (fun a b => obs a b c) hFirst hNext))
  have hRaw := nativeSourceSparseMarkedSlot_average S reference right P C₀ d κ L modes code clip anchor setup tape baseline i W f h
    hKeep hReq hPolicy hFit ψ
  let pSum := ∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ p : ScheduledHistoryReport P i.val,
    (if nativeSourceSelectedReport right (policy i.val) p then 1 else 0 : ℝ) •
      nativeSourceRecordDyad (n := P.n) (h ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
        ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)
  let Y := obs (nativeOriginalSourceStep P k i.val false) (nativeOriginalSourceStep P k i.val true) c
  have hRaw' : transport Y = pSum := hRaw
  have hTarget := sourceMarkedRetainedSlot_rawSum S reference right P C₀ d κ L modes code clip anchor setup tape keep policy i h ψ
  calc
    _ = transport (R k j.val X) := hStart
    _ = transport Y := congrArg transport hNormal
    _ = pSum := hRaw'
    _ = _ := hTarget

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
