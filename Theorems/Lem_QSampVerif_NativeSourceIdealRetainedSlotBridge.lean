import Theorems.Lem_QSampVerif_NativeSourcePositiveSideSlotBound
import Theorems.Lem_QSampVerif_NativeSourceSparseIdealSlot
import Theorems.Lem_QSampVerif_NativeSourceIdealFixedSlotDensity
import Theorems.Lem_QSampVerif_NativeSourceIdealFixedSlotDensity

set_option autoImplicit false
set_option maxRecDepth 12600
set_option maxHeartbeats 4800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix
attribute [local irreducible] nativeSourcePublicTransform nativeRetainedSecondTransform nativeSourceIdealDrawAverage nativeSourceRecordDyad

private theorem sourceIdealRetainedSlot_normalized (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (keptAnchor : ℕ → Fin 9)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) (k i : ℕ)
    (hk : k < windows.before.length) (hMode : mode ⟨k,hk⟩ = .inl true)
    (h : List NativeSourcePublicRecord) (hAnchor : (choose k h).anchor = keptAnchor k)
    (ψ : QState (nativeSourceWidth P.n k)) :
    let ideal j h := {choose j h with ideal := true}
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right k i
        (nativeSourceRecordDyad (n := P.n) (k := k) h ψ) =
      nativeSourceIdealDrawAverage (n := P.n) k S κ L (first k) (next k) (ideal k h) h ψ := by
  intro ideal first next
  let X := nativeSourceRecordDyad (n := P.n) (k := k) h ψ
  let R := nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right k i
  let B (a : Fin 9) := nativeRetainedSecondTransform (n := P.n) k (next k) a
  let transfer (m : Bool ⊕ SourceDefectFamily) := nativeSourceMarkedSideRetainedDensity (n := P.n) S κ L first next choose right k m
  have hSlot : R = (B (keptAnchor k)).comp (transfer (mode ⟨k,hk⟩)) := dif_pos hk
  have hStart : R X = (B (keptAnchor k)) (transfer (mode ⟨k,hk⟩) X) :=
    congrArg (fun F : NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1) => F X) hSlot
  have hModeEval : (B (keptAnchor k)) (transfer (mode ⟨k,hk⟩) X) = (B (keptAnchor k)) (transfer (.inl true) X) :=
    congrArg (fun m => (B (keptAnchor k)) (transfer m X)) hMode
  have hSlotAnchor : (B (keptAnchor k)) (transfer (.inl true) X) = (B (ideal k h).anchor) (transfer (.inl true) X) :=
    congrArg (fun a => (B a) (transfer (.inl true) X)) hAnchor.symm
  have hApply : transfer (.inl true) X = nativeSourcePublicTransform (n := P.n) S κ L first next ideal k X := rfl
  exact hStart.trans (hModeEval.trans (hSlotAnchor.trans ((congrArg (B (ideal k h).anchor) hApply).trans
    (nativeSourceIdealWindow_fixedDensity (n := P.n) k S κ L first next ideal h rfl ψ))))

/-- At an ideal retained original position, the original window
uses the full raw replies for its genuine independent ideal draw. -/
theorem nativeSourceIdealRetainedSlotBridge {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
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
      (_hMode : mode ⟨nativeSourceAttemptRank windows j.val,nativeSourceAttemptRank_lt_of_kept windows j hTag⟩ = .inl true)
      (_hRequest : request j.val = .prepare W) (_hIdeal : policy j.val = .ideal)
      (_hAnchor : keptAnchor (rank j.val) = anchor (Fin.cast hLength j))
      (h : List NativeSourcePublicRecord) (_hAxes : axes (rank j.val) h = W)
      (ψ : QState (nativeSourceWidth P.n (rank j.val))),
      nativeSourceWindowSlotLinearOn windows rank grow U R j (nativeSourceRecordDyad (n := P.n) h ψ) =
        ∑ p : A × ScheduledHistoryReport P j.val,
          (nativeSourceMarkedAdviceWeight S κ L p.1 * (if nativeSourceSelectedReport right (policy j.val) p.2 then 1 else 0)) •
          nativeSourceRecordDyad (n := P.n) (h ++ [(draw p.1).rawPublicRecord S reference C₀ d κ L modes code clip j.val p.2])
            ((draw p.1).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j.val p.2 ψ) := by
  intro A fixed coins pick windows keep rank policy request draw grow decode choose U hLength mode R j hTag W hMode hReq hIdeal hAnchor h hAxes ψ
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
  have hMode' : mode retained = .inl true := (congrArg mode (Fin.ext hNow)).trans hMode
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
  let X := nativeSourceRecordDyad (n := P.n) (k := k) h ψ
  let transport := cast (congrArg (NativeSourcePublicState P.n) hRank)
  have hStart := (nativeSourceWindowSlotLinearOn_growing windows rank grow U R j hTag hRank X).trans
    (congrArg (fun i' => transport (R k i' X)) hIndex)
  let ideal j h := {choose j h with ideal := true}
  let c := ideal k h
  let drawDensity (a b : RoundStep (nativeSourceWidth P.n k)) (c' : NativeSourceChoice) : NativeSourcePublicState P.n (k+1) :=
    nativeSourceIdealDrawAverage (n := P.n) k S κ L a b c' h ψ
  have hWindow : R k j.val (nativeSourceRecordDyad (n := P.n) h ψ) = drawDensity (first k) (next k) c :=
    sourceIdealRetainedSlot_normalized P S κ L windows keptAnchor choose mode right k j.val hk hMode' h rfl ψ
  let c' : NativeSourceChoice := ⟨true,anchor i,W,reference,decode⟩
  have hChoice : c = c' := congrArg₂ (fun a w => (⟨true,a,w,reference,decode⟩ : NativeSourceChoice)) hAnchor hAxes
  have hNormal : R k j.val (nativeSourceRecordDyad (n := P.n) h ψ) =
      drawDensity (nativeOriginalSourceStep P k i.val false) (nativeOriginalSourceStep P k i.val true) c' :=
    hWindow.trans ((congrArg₂ (fun a b => drawDensity a b c) hFirst hNext).trans (congrArg (drawDensity _ _) hChoice))
  have hRaw := nativeSourceSparseIdealSlot_average S reference right P C₀ d κ L modes code clip anchor setup tape baseline i W h
    hKeep hReq hIdeal ψ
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
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      have hSelect : nativeSourceSelectedReport right (policy j.val) p.2 = true :=
        congrArg (fun v => nativeSourceSelectedReport right v p.2) hIdeal
      have hWeight : nativeSourceMarkedAdviceWeight S κ L p.1 *
          (if nativeSourceSelectedReport right (policy j.val) p.2 then 1 else 0) =
          nativeSourceMarkedAdviceWeight S κ L p.1 := by simp only [hSelect,if_true,mul_one]
      let ket := (draw p.1).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j.val p.2 ψ
      have hDensity := congrArg (fun r => nativeSourceRecordDyad (n := P.n) (h ++ [r]) ket) (hRecord p.1 p.2)
      exact congrArg₂ (· • ·) hWeight.symm hDensity.symm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
