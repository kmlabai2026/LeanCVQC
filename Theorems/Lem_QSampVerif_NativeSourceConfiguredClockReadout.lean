import Theorems.Lem_QSampVerif_NativeSourceSelectedClockReplay
import Theorems.Lem_QSampVerif_NativeSourceWindowWordReadout
import Theorems.Lem_QSampVerif_NativeSourceClockStageRead

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 9300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhysicalModeKet nativeSourceWordKetStep nativeSourceSecondKetStep
  nativeSourceLabelKetDensity nativeUnretainedKetStep

private theorem configuredOriginalStep (P : Prover) (keep : ℕ → Bool) (K N : ℕ)
    (W : RSPKeepWindows) (hW : W = rspSourceKeepWindows keep K N)
    (i : Fin W.tagged.length) (flag : (W.tagged.get i).2 = true) (second : Bool) :
    nativeOriginalRetainedStep P W second (nativeSourceAttemptRank W i.val) =
      nativeOriginalSourceStep P (nativeSourceAttemptRank W i.val) i.val second := by
  subst W
  exact nativeSourceOriginalRetainedStep_atClock P keep K N i flag second

private theorem configuredOriginalIndex (keep : ℕ → Bool) (K N : ℕ)
    (W : RSPKeepWindows) (hW : W = rspSourceKeepWindows keep K N)
    (i : Fin W.tagged.length) (flag : (W.tagged.get i).2 = true) :
    (W.before.get ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i flag⟩).2 = i.val := by
  subst W
  exact nativeSourceAttemptRank_windowIndex keep K N i flag

/-- Once the original local rows have been compiled, replacing the selected
retained row by the literal encrypted word yields the complete word observable
on the same chronological comparison clock. -/
theorem nativeSourceConfiguredClockWord_readout (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (keep : ℕ → Bool) (K N : ℕ) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (reference : Question 9)
    (axes : ℕ → SourceAxisRequest) (effect : List (Qubits 9) → Matrix (Qubits P.n) (Qubits P.n) ℂ) (bound : ℕ)
    (W : RSPKeepWindows) (hW : W = rspSourceKeepWindows keep K N) :
    let rank := nativeSourceAttemptRank W
    let live j := nativeSourceWidth P.n (rank j)
    let V := NativeSourceLabelState P.n
    ∀ (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
      (mode : Fin W.before.length → SourcePhysicalPhaseMode) (word : PublicSourceResidualWord) (q : Question 9),
    let index : Fin W.before.length := ⟨rank cut.val,nativeSourceAttemptRank_lt_of_kept W cut hTag⟩
    let amode := nativeSourceAttemptMode W mode
    let otherTy (j : Fin W.tagged.length) := NativeSourceAttemptAdvice S κ L (amode j)
    ∀ (stage : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, NativeSourceClockStageFamily P.n W i.val (otherTy i.val) bound)
      (width : Fin W.tagged.length → ℕ) (hWidth : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, (stage i).width = width i.val),
    let first j := nativeOriginalSourceStep P (rank j) j false
    let next j := nativeOriginalSourceStep P (rank j) j true
    let c := anchor (rank cut.val)
    let cutOut : rank cut.val+1 = rank (cut.val+1) := by dsimp only [rank]; rw [nativeSourceAttemptRank_succ,hTag]; rfl
    ∀ (work : ℕ) (hTape : nativeSourceAttemptTapeWidth (first cut.val).outW.length
      (reentryResponseStep (next cut.val) c []).outW.length work = width cut),
    let chosen (a : RSPAttemptCipherCoins S κ L) := nativeSourceSelectedClockCall (first cut.val) (next cut.val)
      (nativeSourceSelectedMessage S κ L q a) c (word.circuit (live cut.val) (axes index.val)) work
      (congrArg (nativeSourceWidth P.n) cutOut) hTape
    let other (j : {j : Fin W.tagged.length // j ≠ cut}) (a : otherTy j.val) := ((stage j).run a).withTapeWidth (hWidth j)
    let A (j : Fin W.tagged.length) := V (rank j.val) →ₗ[ℝ] V (rank (j.val+1))
    let call := nativeSourceChallengeAdviceCall (A := A) S κ L cut amode (fun a => (chosen a).labelStep) (fun j a => (other j a).labelStep)
    let average (j : Fin W.tagged.length) : A j := ∑ a, nativeSourceChallengeAdviceWeight S κ L cut amode j a • call j a
    let prep (i : Fin W.tagged.length) := nativeUnretainedKetStep (rank i.val) S κ L (first i.val) (next i.val) decode (request i.val)
    let grow (i : Fin W.tagged.length) (h : (W.tagged.get i).2 = true) :=
      nativeSourceClockModeHistory P S κ L (rank i.val) i.val anchor axes reference decode
        (mode ⟨rank i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩)
    let read := nativeSourceLabelKetDensity P.n
    (∀ (i : {i : Fin W.tagged.length // i ≠ cut}) (h : (W.tagged.get i.val).2 = false)
      (history : List NativeSourcePublicRecord) (φ : QState (live i.val.val)),
      let hOut : rank i.val.val = rank (i.val.val+1) := by dsimp only [rank]; rw [nativeSourceAttemptRank_succ,h]; rfl
      let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec φ (star φ))
      cast (congrArg V hOut) (nativeSourceLabelKetDensity P.n (rank i.val.val) (prep i.val (Finsupp.single (history,φ) 1))) =
        ∑ a : otherTy i.val, nativeSourceAttemptAdviceWeight S κ L (amode i.val) • ((stage i).run a).labelStep ρ) →
    (∀ (i : {i : Fin W.tagged.length // i ≠ cut}) (h : (W.tagged.get i.val).2 = true),
      let k := rank i.val.val
      (read (k+1)).comp (grow i.val h) = (nativeSourceClockChannel W average i.val.val k (k+1)).comp (read k)) →
    ((read (rank cut.val+1)).comp (nativeSourceSelectedClockHistory (rank cut.val) S κ L (first cut.val) (next cut.val)
      c (axes index.val) word q) = (nativeSourceClockChannel W average cut.val (rank cut.val) (rank cut.val+1)).comp
        (read (rank cut.val))) →
    let U (k j : ℕ) := nativeSourceClockChannel (V := V) W average j k k
    let R (k j : ℕ) := nativeSourceClockChannel (V := V) W average j k (k+1)
    let initial : V 0 := Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))
    nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request reference axes (effect ∘ nativeSourceLabels)
      index mode word q =
      nativeSourceLabelObservable P.n W.before.length effect (nativeAttemptWindow (U W.before.length) W.after
        (dependentChronologicalApply V initial W.before.length (fun i =>
          (R i.val (W.before.get i).2).comp (nativeAttemptWindow (U i.val) (W.before.get i).1)))) := by
  intro rank live V cut hTag mode word q index amode otherTy stage width hWidth first next c cutOut work hTape
    chosen other A call average prep grow read hStationary hGrowing hSelected U R initial
  let initialFirst := nativeOriginalRetainedStep P W false
  let initialNext := nativeOriginalRetainedStep P W true
  let choice := nativeWindowChoice reference decode anchor (fun k _ => axes k)
  let paths (j : Fin W.before.length) :=
    nativeSourcePhysicalModeKet j.val S κ L (initialFirst j.val) (initialNext j.val) (choice j.val) (mode j)
  let selected := nativeSourceWordKetStep index.val S κ L (initialFirst index.val) (initialNext index.val)
    (anchor index.val) (axes index.val) word q
  let kept := Function.update paths index selected
  let H := NativeSourceKetHistory P.n
  let retained (i : Fin W.tagged.length) :=
    nativeSourceWindowWordRetained P S κ L W anchor decode reference axes index mode word q (rank i.val) i.val
  have hStationaryReplay (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = false) :
      ∀ x, nativeSourceLabelKetDensity P.n (rank i.val) (prep i x) = U (rank i.val) i.val
        (nativeSourceLabelKetDensity P.n (rank i.val) x) := by
    have hDifferent : i ≠ cut := by
      intro h
      subst i
      rw [hTag] at hFlag
      contradiction
    let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hDifferent⟩
    have hOut : rank i.val = rank (i.val+1) := by dsimp only [rank]; rw [nativeSourceAttemptRank_succ,hFlag]; rfl
    exact nativeSourceFixedClockOther_intertwine S κ L W cut amode stage width hWidth chosen j hOut (prep i) (hStationary j hFlag)
  let Replays (i : Fin W.tagged.length) : Prop :=
    ∀ x : H (rank i.val), nativeSourceLabelKetDensity P.n (rank i.val+1) (retained i x) = R (rank i.val) i.val
      (nativeSourceLabelKetDensity P.n (rank i.val) x)
  have hSelectedReplay : Replays cut := by
    let k := rank cut.val
    let reserve := nativeSourceSecondKetStep k (next cut.val) c
    let wordStep := nativeSourceWordKetStep k S κ L (first cut.val) (next cut.val) c (axes index.val) word q
    let actual := nativeSourceSelectedClockHistory k S κ L (first cut.val) (next cut.val) c (axes index.val) word q
    have hFirst := configuredOriginalStep P keep K N W hW cut hTag false
    have hNext := configuredOriginalStep P keep K N W hW cut hTag true
    have hRetain : retained cut = reserve.comp (kept index) := by
      unfold retained nativeSourceWindowWordRetained
      dsimp only
      exact dif_pos index.isLt
    have hKeep : kept index = selected := by simp only [kept,Function.update_self]
    have hWord : selected = wordStep :=
      congrArg₂ (fun first next => nativeSourceWordKetStep k S κ L first next c (axes index.val) word q) hFirst hNext
    have hMap : retained cut = actual := hRetain.trans (congrArg reserve.comp (hKeep.trans hWord))
    have hReplay := (congrArg (read (k+1)).comp hMap).trans hSelected
    intro x
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hReplay x
  have hRetainedReplay (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true) : Replays i := by
    by_cases hSame : i = cut
    · exact Eq.mp (congrArg Replays hSame.symm) hSelectedReplay
    let k := rank i.val
    let j : Fin W.before.length := ⟨k,nativeSourceAttemptRank_lt_of_kept W i hFlag⟩
    have hFirst := configuredOriginalStep P keep K N W hW i hFlag false
    have hNext := configuredOriginalStep P keep K N W hW i hFlag true
    have hRetain : retained i = (nativeSourceSecondKetStep k (next i.val) (anchor k)).comp (kept j) := by
      unfold retained nativeSourceWindowWordRetained
      dsimp only
      exact dif_pos j.isLt
    have hDifferent : j ≠ index := by
      intro e
      have hI := configuredOriginalIndex keep K N W hW i hFlag
      have hC := configuredOriginalIndex keep K N W hW cut hTag
      exact hSame (Fin.ext (hI.symm.trans ((congrArg (fun r => (W.before.get r).2) e).trans hC)))
    have hKeep : kept j = paths j := Function.update_of_ne hDifferent _ _
    let reserve := nativeSourceSecondKetStep k (next i.val) (anchor k)
    let physical := nativeSourcePhysicalModeKet k S κ L (first i.val) (next i.val) (choice k) (mode j)
    have hPath : paths j = physical :=
      congrArg₂ (fun first next => nativeSourcePhysicalModeKet k S κ L first next (choice k) (mode j)) hFirst hNext
    have hMap : retained i = grow i hFlag := hRetain.trans (congrArg reserve.comp (hKeep.trans hPath))
    let side : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hSame⟩
    have hReplay := (congrArg (read (k+1)).comp hMap).trans (hGrowing side hFlag)
    intro x
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hReplay x
  subst W
  exact nativeSourceWindowWordReadout P S κ L ψ keep K N anchor decode request reference axes effect index mode word q average
    hStationaryReplay hRetainedReplay

end QSampVerif.HNTest.NativeLabel
