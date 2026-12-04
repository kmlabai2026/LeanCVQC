import Theorems.Lem_QSampVerif_NativeSourceHistoryFailureMass
import Theorems.Lem_QSampVerif_NativeSourceHistoryTestAverage
import Theorems.Lem_QSampVerif_NativeSourceHistoryObservedTest

set_option autoImplicit false
set_option maxRecDepth 10800
set_option maxHeartbeats 3100000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped BigOperators Classical Matrix

theorem rspChoosePreparation_keepAverage (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) (a : ℝ) :
    (rspFairAverage fun keep : Qubits bits => if rspChoosePreparation C₀ K d keep then a else 0) =
      (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits * a := by
  have hPoint (keep : Qubits bits) :
      (if rspChoosePreparation C₀ K d keep then a else 0) = a - (if rspChoosePreparation C₀ K d keep then 0 else a) := by
    cases rspChoosePreparation C₀ K d keep <;> simp
  simp_rw [hPoint]
  rw [rspFairAverage_sub,rspFairAverage_const,rspChoosePreparation_testAverage C₀ K d bits hC hd hdK]
  ring

noncomputable def sourceFailureAxes {bits t K d : ℕ} (modes : List RSPComputationMode) (c : SourceCounters t K d)
    (fresh tags : Qubits (tagSampleBits bits)) (equatorial : Qubits 2) (family : SourceDefectFamily) : Fin 9 → Axis :=
  let W := rspPreparationAxes (modes.getD c.keeps.val .computational) (bitsEquivFin 2 equatorial) (sampleRSPTagAxes bits tags)
  independentMarkedAxes (markedPreparationChoice (.paired family)) W (sampleRSPTagAxes bits fresh)

noncomputable def sourceFailureAtEntry {rounds bits t : ℕ} (S : QFHEScheme) (P : Prover) (d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters t modes.length d) (φ : QState (nativeSourceWidth P.n i.val))
    (fresh : Qubits (tagSampleBits bits)) (entry : Bool × Option SourceDefectFamily) : ℝ :=
  if c.keeps.val < modes.length ∧ c.marks.val < d ∧ entry.1 then
    match entry.2 with
    | none => 0
    | some family => rspFairAverage fun tags => rspFairAverage fun equatorial =>
      let first := markedOriginalStep P (2*i.val)
      let second := markedOriginalStep P (2*i.val+1)
      let axes := sourceFailureAxes modes c fresh tags equatorial family
      let E := physicalSourceBadEffect S κ L first second (sourceFirstDecoder code) (anchor i) axes
      sourceEffectValue (embedOp E (nativeSourceLiveCore P.n i.val)) φ
  else 0

/-- Averaging the current original keep branch, axes and encryption
recovers the physical failure observables at each fixed rounded entry. -/
theorem sourceFailureAtCoins_average {rounds bits t : ℕ} (S : QFHEScheme) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (c : SourceCounters t modes.length d) (φ : QState (nativeSourceWidth P.n i.val))
    (fresh : Qubits (tagSampleBits bits)) (entry : Bool × Option SourceDefectFamily) :
    (rspFairAverage fun keep : Qubits bits => rspFairAverage fun test => rspFairAverage fun tags => rspFairAverage fun equatorial =>
      rspFairAverage fun g => rspFairAverage fun e =>
        sourceFailureAtCoins S P C₀ d κ L modes code anchor i c φ ⟨keep,test,tags,equatorial,g,e⟩ fresh entry) =
      (rspKeepThreshold C₀ modes.length d bits : ℝ)/(2 : ℝ)^bits * sourceFailureAtEntry S P d κ L modes code anchor i c φ fresh entry := by
  let first := markedOriginalStep P (2*i.val)
  let second := markedOriginalStep P (2*i.val+1)
  let core := nativeSourceLiveCore P.n i.val
  let F := sourceFailureAtEntry S P d κ L modes code anchor i c φ fresh entry
  have hInner (keep : Qubits bits) :
      (rspFairAverage fun test => rspFairAverage fun tags => rspFairAverage fun equatorial =>
        rspFairAverage fun g => rspFairAverage fun e =>
          sourceFailureAtCoins S P C₀ d κ L modes code anchor i c φ ⟨keep,test,tags,equatorial,g,e⟩ fresh entry) =
      if rspChoosePreparation C₀ modes.length d keep then F else 0 := by
    by_cases hk : rspChoosePreparation C₀ modes.length d keep = true
    · rw [if_pos hk]
      unfold F sourceFailureAtEntry
      by_cases hActive : c.keeps.val < modes.length ∧ c.marks.val < d ∧ entry.1 = true
      · rw [if_pos hActive]
        cases hf : entry.2 with
        | none => simp [sourceFailureAtCoins,hk,hActive,hf]
        | some family =>
          simp only [sourceFailureAtCoins,hk,true_and,hActive,if_true,hf,rspFairAverage_const]
          apply congrArg rspFairAverage
          funext tags
          apply congrArg rspFairAverage
          funext equatorial
          let axes := sourceFailureAxes modes c fresh tags equatorial family
          have hPhysical : sourceEffectValue (physicalSourceBadEffect S κ L (placeSourceRound core first)
              (placeSourceRound core second) (sourceFirstDecoder code) (anchor i) axes) φ =
              sourceEffectValue (embedOp (physicalSourceBadEffect S κ L first second (sourceFirstDecoder code) (anchor i) axes) core) φ := by
            rw [physicalSourceBadEffect_value,physicalSourceFailure_place,sourceEffectValue_embed]
            simp only [physicalSourceBadEffect_value]
          exact (nativeBadMassAtKeys_average S κ L (placeSourceRound core first) (placeSourceRound core second)
            (sourceFirstDecoder code) (anchor i) axes φ).trans hPhysical
      · rw [if_neg hActive]
        simp [sourceFailureAtCoins,hActive]
    · simp [sourceFailureAtCoins,hk]
  simp_rw [hInner]
  exact rspChoosePreparation_keepAverage C₀ modes.length d bits hC hd hdK F

noncomputable def sourceHistoryFailureValueAt {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str)
    (clip : ℕ) (anchor : Fin rounds → Fin 9) (i : Fin rounds) (c : SourceCounters i.val modes.length d)
    (entry : Bool × Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits))
    (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val,
    if x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p = c then
      sourceFailureAtEntry S P d κ L modes code anchor i c
        (nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val p)
        fresh entry else 0

noncomputable def sourceHistoryFailureValue {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str)
    (clip : ℕ) (anchor : Fin rounds → Fin 9) (i : Fin rounds) (c : SourceCounters i.val modes.length d)
    (entry : Bool × Option SourceDefectFamily) (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  sourceHistoryFailureValueAt S reference right P C₀ d κ L modes code clip anchor i c entry (x.diagnostic i) x

/-- The observed counted failure at a fixed mark tape integrates over
the current original coin block with the preceding history held fixed. -/
theorem sourceHistory_keepFailure_average {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (z : Fin modes.length → Bool × Option SourceDefectFamily)
    (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) (c : SourceCounters i.val modes.length d)
    (hFit : ∀ (coin : RSPAttemptCoins S κ L bits) (axes : Fin 9 → Axis),
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) :
    let W := rspAttemptCoinWidth S κ L bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let x := fun blocks => sourceHistoryOfBlocks S κ L blocks z aux
    let decode := sourceFirstDecoder code
    let entry := if h : c.keeps.val < modes.length then z ⟨c.keeps.val,h⟩ else (false,none)
    (∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
        (x blocks).tagWeight S reference right P C₀ d κ L modes decode code clip anchor c .keepFailure) =
      (rspKeepThreshold C₀ modes.length d bits : ℝ)/(2 : ℝ)^bits *
        ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
          sourceHistoryFailureValue S reference right P C₀ d κ L modes code clip anchor i c entry (x blocks) := by
  intro W μ x decode entry
  let count (blocks : Fin rounds → Qubits W) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    (x blocks).counters S right decode C₀ d κ L clip modes p
  let state (blocks : Fin rounds → Qubits W) := nativeArenaHistoryKet
    ((x blocks).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n)
  let fresh := (x (fun _ _ => false)).diagnostic i
  let score (k : SourceCounters i.val modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) (coin : RSPAttemptCoins S κ L bits) :=
    if k = c then sourceFailureAtCoins S P C₀ d κ L modes code anchor i c φ coin fresh entry else 0
  let q := (rspKeepThreshold C₀ modes.length d bits : ℝ)/(2 : ℝ)^bits
  let effect (blocks : Fin rounds → Qubits W) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    if count blocks p = c then sourceFailureAtEntry S P d κ L modes code anchor i c (state blocks i.val p) fresh entry else 0
  have hEntry (blocks : Fin rounds → Qubits W) :
      (SourceCounters.nextTapeMark (x blocks).tape.marks c.keeps.val,(x blocks).tape.familyAt c.keeps.val) = entry := by
    unfold SourceCounters.nextTapeMark RSPMarkedTape.familyAt
    dsimp only [entry]
    split <;> rfl
  have hRecorded (blocks : Fin rounds → Qubits W) :
      (x blocks).tagWeight S reference right P C₀ d κ L modes decode code clip anchor c .keepFailure =
        ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val,
          score (count blocks p) (state blocks i.val p) ((x blocks).coins S κ L i.val) := by
    unfold NativeSourceHistoryInputs.tagWeight
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hCount : count blocks p = c
    · have hCount' : (x blocks).counters S right decode C₀ d κ L clip modes p = c := hCount
      simp only [hCount',hCount,true_and,score,if_true]
      have hMass := (x blocks).keepFailureMass_counter S reference right P C₀ d κ L modes code clip anchor i p (state blocks i.val p) c
        hCount' (hFit ((x blocks).coins S κ L i.val))
      rw [hEntry blocks] at hMass
      exact hMass
    · have hCount' : ¬(x blocks).counters S right decode C₀ d κ L clip modes p = c := hCount
      simp only [hCount',hCount,false_and,score,if_false,Finset.sum_const_zero]
  have hScore (k : SourceCounters i.val modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) :
      (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags => rspFairAverage fun equatorial =>
        rspFairAverage fun g => rspFairAverage fun e => score k φ ⟨keep,test,tags,equatorial,g,e⟩) =
      q * (if k = c then sourceFailureAtEntry S P d κ L modes code anchor i c φ fresh entry else 0) := by
    by_cases hk : k = c
    · simp only [score,hk,if_true,q]
      exact sourceFailureAtCoins_average S P C₀ d κ L modes code anchor i hC hd hdK c φ fresh entry
    · simp [score,hk]
  calc
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) *
        score (count blocks p) (state blocks i.val p) ((x blocks).coins S κ L i.val) := by
      simp_rw [hRecorded,Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ blocks : Fin rounds → Qubits W, (∏ j, μ (blocks j)) * (q * effect blocks p) := by
      apply Finset.sum_congr rfl
      intro p _
      have hAvg := sourceHistory_currentBlock_average S reference right P C₀ d κ L modes decode code clip anchor i z aux p score
      refine hAvg.trans (Finset.sum_congr rfl (fun blocks _ => ?_))
      exact congrArg ((∏ j, μ (blocks j)) * ·) (hScore (count blocks p) (state blocks i.val p))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [sourceHistoryFailureValue,sourceHistoryFailureValueAt,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro blocks _
      apply Finset.sum_congr rfl
      intro p _
      change (∏ j, μ (blocks j)) * (q * effect blocks p) = q * ((∏ j, μ (blocks j)) * effect blocks p)
      ring

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
