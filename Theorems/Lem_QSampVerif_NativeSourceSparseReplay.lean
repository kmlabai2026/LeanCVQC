import Theorems.Lem_QSampVerif_NativeSourceSparseChart
import Theorems.Lem_QSampVerif_NativeSourceSparseRealStep

set_option autoImplicit false
set_option maxRecDepth 15700
set_option maxHeartbeats 5100000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- Replay the same original raw attempt using only the charts retained
so far. A skipped attempt contributes the original replies and no chart. -/
noncomputable def NativeSourceHistoryInputs.sparseStep {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits) (retain : ℕ → Bool)
    (j : ℕ) (p : ScheduledHistoryReport P j) (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount retain j))) :
    QState (nativeSourceWidth P.n (nativeSparseChartCount retain (j+1))) :=
  if hj : j < rounds then
    let i : Fin rounds := ⟨j,hj⟩
    let k := nativeSparseChartCount retain j
    let first := markedOriginalStep P (2*j)
    let second := markedOriginalStep P (2*j+1)
    let core := nativeSourceLiveCore P.n k
    let msg₀ := x.message S reference C₀ d κ L modes i false
    let msg₁ := x.message S reference C₀ d κ L modes i true
    let afterFirst := nativeChartResponse core first msg₀ ψ p.1
    if h : retain j then
      let coins := fun t => rspAttemptCoinsAt S κ L bits t x.original
      let decoded := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes x.original x.tape (x.diagnostic i)
        reference code ((List.ofFn p.1).take clip)
      let selected := independentMarkedStaticContinuationSetting C₀ d j modes coins x.tape (x.twirl i) (x.phase i)
      let active := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape j) 0
      let hCount : k+1 = nativeSparseChartCount retain (j+1) := by simp [k,nativeSparseChartCount,h]
      let cast := (finCongr (congrArg (nativeSourceWidth P.n) hCount)).toEmbedding
      Steane.onRegister cast (nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) decoded active p.2.1.1
        selected msg₁ p.2.1.2 (p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second)) afterFirst)
    else
      let hCount : k = nativeSparseChartCount retain (j+1) := by simp [k,nativeSparseChartCount,h]
      let cast := (finCongr (congrArg (nativeSourceWidth P.n) hCount)).toEmbedding
      if p.2.1.1 = false ∧ p.2.1.2 = (fun _ => false) then
        Steane.onRegister cast (nativeChartResponse core second msg₁ afterFirst p.2.2)
      else 0
  else 0

/-- The actual attempt kets agree after padding each skipped chart with
zeros, including arbitrary past entanglement and the exact raw reports. -/
theorem NativeSourceHistoryInputs.step_eq_sparse {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits) (retain : ℕ → Bool)
    (j : ℕ) (hj : j < rounds) (p : ScheduledHistoryReport P j) (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount retain j)))
    (hReal : ¬retain j = true →
      rspIndexedMarkedPolicy C₀ d modes (fun t => rspAttemptCoinsAt S κ L bits t x.original) x.tape j = .real) :
    x.step S reference right P C₀ d κ L modes code clip anchor j p (Steane.onRegister (nativeSparseHistoryChart P.n retain j) ψ) =
      Steane.onRegister (nativeSparseHistoryChart P.n retain (j+1))
        (x.sparseStep S reference right P C₀ d κ L modes code clip anchor retain j p ψ) := by
  let k := nativeSparseChartCount retain j
  let e := nativeSparseHistoryChart P.n retain j
  let core := nativeSourceLiveCore P.n k
  let i : Fin rounds := ⟨j,hj⟩
  let first := markedOriginalStep P (2*j)
  let second := markedOriginalStep P (2*j+1)
  let firstMsg := x.message S reference C₀ d κ L modes i false
  let secondMsg := x.message S reference C₀ d κ L modes i true
  let afterFirst := nativeChartResponse core first firstMsg ψ p.1
  have hCore : core.trans e = nativeSourceLiveCore P.n j := nativeSparseHistoryChart_core P.n retain j
  have hFirst : nativeChartResponse (nativeSourceLiveCore P.n j) first firstMsg (Steane.onRegister e ψ) p.1 =
      Steane.onRegister e afterFirst := by rw [← hCore,nativeChartResponse_lift]
  by_cases h : retain j = true
  · let coins := fun t => rspAttemptCoinsAt S κ L bits t x.original
    let decoded := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes x.original x.tape (x.diagnostic i)
      reference code ((List.ofFn p.1).take clip)
    let selected := independentMarkedStaticContinuationSetting C₀ d j modes coins x.tape (x.twirl i) (x.phase i)
    let active := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape j) 0
    simp only [NativeSourceHistoryInputs.step,NativeSourceHistoryInputs.sparseStep,dif_pos hj,dif_pos h]
    let hCount : k+1 = nativeSparseChartCount retain (j+1) := by simp [k,nativeSparseChartCount,h]
    let cast := (finCongr (congrArg (nativeSourceWidth P.n) hCount)).toEmbedding
    let small := nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) decoded active p.2.1.1
      selected secondMsg p.2.1.2 (p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second)) afterFirst
    change nativeMarkedRoundBranch (placeSourceRound (nativeSourceLiveCore P.n j) second) (anchor i) decoded active
      p.2.1.1 selected secondMsg p.2.1.2 _ (nativeChartResponse _ first firstMsg (Steane.onRegister e ψ) p.1) =
        Steane.onRegister (nativeSparseHistoryChart P.n retain (j+1)) (Steane.onRegister cast small)
    rw [hFirst,Steane.onRegister_comp]
    rw [show cast.trans (nativeSparseHistoryChart P.n retain (j+1)) = retainedChartPlacement e from
      nativeSparseHistoryChart_growing P.n retain j h]
    have hLift (big : Fin P.n ↪ Fin (nativeSourceWidth P.n j)) (hBig : big = core.trans e) :
        nativeMarkedRoundBranch (placeSourceRound big second) (anchor i) decoded active p.2.1.1
          selected secondMsg p.2.1.2 (p.2.2 ∘ Fin.cast (placeSourceRound_report_length big second))
          (Steane.onRegister e afterFirst) = Steane.onRegister (retainedChartPlacement e) small := by
      subst big
      exact nativeMarkedRoundBranch_lift_original e (nativeSparseHistoryChart_strictMono P.n retain j)
        core (nativeSourceLiveCore_strictMono P.n k) second (anchor i) decoded active p.2.1.1
        selected secondMsg p.2.1.2 afterFirst p.2.2
    exact hLift _ hCore.symm
  · rw [x.step_of_real S reference right P C₀ d κ L modes code clip anchor i p _ (hReal h)]
    simp only [NativeSourceHistoryInputs.sparseStep,dif_pos hj,dif_neg h]
    change (if p.2.1.1 = false ∧ p.2.1.2 = (fun _ => false) then
      Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n j))
        (nativeChartResponse (nativeSourceLiveCore P.n j) second secondMsg
          (nativeChartResponse (nativeSourceLiveCore P.n j) first firstMsg (Steane.onRegister e ψ) p.1) p.2.2) else 0) = _
    split
    · rename_i hBlank
      rw [hFirst,← hCore,nativeChartResponse_lift,Steane.onRegister_comp,Steane.onRegister_comp]
      exact congrArg (fun a => Steane.onRegister a (nativeChartResponse core second secondMsg afterFirst p.2.2))
        (nativeSparseHistoryChart_stationary P.n retain j h).symm
    · rename_i hBlank
      funext z
      simp [Steane.onRegister]

/-- The sparse chart is valid throughout the original history, not just
at the next response or on accepted branches. -/
theorem NativeSourceHistoryInputs.history_eq_sparse {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits) (retain : ℕ → Bool)
    (hReal : ∀ j < rounds, ¬retain j = true →
      rspIndexedMarkedPolicy C₀ d modes (fun t => rspAttemptCoinsAt S κ L bits t x.original) x.tape j = .real)
    (t : ℕ) (ht : t ≤ rounds) (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
    nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t p =
      Steane.onRegister (nativeSparseHistoryChart P.n retain t)
        (nativeArenaHistoryKet (x.sparseStep S reference right P C₀ d κ L modes code clip anchor retain) (zeroState P.n) t p) := by
  induction t with
  | zero => exact (Steane.onRegister_zero _).symm
  | succ j ih =>
    simp only [nativeArenaHistoryKet]
    rw [ih (Nat.le_of_succ_le ht) p.1]
    exact x.step_eq_sparse S reference right P C₀ d κ L modes code clip anchor retain j ht p.2 _ (hReal j ht)

/-- The sparse chart grows exactly when a selected preparation still
occupies an original retained position. -/
def NativeSourceHistoryInputs.retain {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ κ L d : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits) (j : ℕ) : Bool :=
  let coins := fun t => rspAttemptCoinsAt S κ L bits t x.original
  rspIndexedChoice C₀ modes.length d coins j && decide (rspIndexedMarkedKept C₀ modes.length d coins j < modes.length)

theorem NativeSourceHistoryInputs.retain_count {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ κ L d : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits) (j : ℕ) :
    nativeSparseChartCount (x.retain S C₀ κ L d modes) j =
      rspIndexedMarkedKept C₀ modes.length d (fun t => rspAttemptCoinsAt S κ L bits t x.original) j := by
  let coins := fun t => rspAttemptCoinsAt S κ L bits t x.original
  let choice := rspIndexedChoice C₀ modes.length d coins
  let keep := x.retain S C₀ κ L d modes
  induction j with
  | zero => simp [nativeSparseChartCount,rspIndexedMarkedKept,rspKeptIndices]
  | succ j ih =>
    change (if keep j then nativeSparseChartCount keep j+1 else nativeSparseChartCount keep j) =
      (rspKeptIndices choice modes.length (j+1)).length
    rw [ih,rspKeptIndices_succ]
    change _ = (if keep j then rspKeptIndices choice modes.length j ++ [j] else rspKeptIndices choice modes.length j).length
    split <;> simp [rspIndexedMarkedKept,choice,coins]

theorem NativeSourceHistoryInputs.retain_false_policy {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ κ L d : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits) (j : ℕ)
    (h : ¬x.retain S C₀ κ L d modes j = true) :
    rspIndexedMarkedPolicy C₀ d modes (fun t => rspAttemptCoinsAt S κ L bits t x.original) x.tape j = .real := by
  let coins := fun t => rspAttemptCoinsAt S κ L bits t x.original
  let choice := rspIndexedChoice C₀ modes.length d coins j
  let k := rspIndexedMarkedKept C₀ modes.length d coins j
  by_cases hc : choice = true
  · have hk : ¬k < modes.length := fun hk => h (by simp [NativeSourceHistoryInputs.retain,coins,choice,k,hc,hk])
    exact (if_pos hc).trans (if_neg hk)
  · exact if_neg hc

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
