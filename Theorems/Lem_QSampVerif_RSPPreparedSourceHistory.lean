import Theorems.Lem_QSampVerif_RSPPreparedLabelSupport
import Theorems.Lem_QSampVerif_RSPSyntheticPreparedLog

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement

/-- A canonical retained bank can be represented by an actual source
transcript with the same later private tape. All attempts in the
representative choose preparation, so its score check passes with zero
tests and its remaining decision is the original Bell test. -/
theorem rspPreparedSourceHistory_of_correct {S : QFHEScheme} (κ L bits C₀ d r cap : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (later : Str)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε) (hε : ε < (1/512 : ℝ))
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (hAttempts : modes.length ≤ rspAttemptCount C₀ modes.length d)
    (hKeep : ∃ coin : Qubits bits, rspChoosePreparation C₀ modes.length d coin = true)
    (hMode : ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0)
    (hCap : ∀ (W : Fin 9 → Axis) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      (S.eval keys.2 sourceCircuit.code ct).outW.length ≤ cap) :
    let N := rspAttemptCount C₀ modes.length d
    let decode := sourceFirstDecoder sourceCircuit.code
    ∃ tape raw, tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ raw.length = 2*N ∧
      (∀ w ∈ raw, w.length ≤ cap) ∧
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) ∧
      ∀ bell, rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw++[bell]) =
        rspTagReplyAccepted r log bell := by
  intro N decode
  obtain ⟨keep,hKeepTrue⟩ := hKeep
  choose θ hθ using hMode
  choose tags hTags using (fun i : Fin modes.length => sampleRSPTagAxes_surjective bits (fun j => axes i j.succ))
  choose keygen encrypt response hResponse using (fun i : Fin modes.length =>
    sourcePreparedLabel_realized κ L cap σ ε hCorrect hε hDepth hSize (axes i) (labels i) (hCap (axes i)))
  let chosen (i : Fin modes.length) : RSPAttemptCoins S κ L bits :=
    ⟨keep,fun _ => false,tags i,(bitsEquivFin 2).symm (θ i),keygen i,encrypt i⟩
  let fallback : RSPAttemptCoins S κ L bits :=
    ⟨keep,fun _ => false,fun _ => false,fun _ => false,fun _ => false,fun _ => false⟩
  let coins (i : Fin N) := if hi : i.val < modes.length then chosen ⟨i.val,hi⟩ else fallback
  let reports (i : Fin N) := if hi : i.val < modes.length then response ⟨i.val,hi⟩ else []
  have hCoin (i : Fin modes.length) : coins (Fin.castLE hAttempts i) = chosen i := dif_pos i.isLt
  have hReport (i : Fin modes.length) : reports (Fin.castLE hAttempts i) = response i := dif_pos i.isLt
  have hAll : ∀ i, rspChoosePreparation C₀ modes.length d (coins i).keep = true := by
    intro i
    unfold coins
    split <;> exact hKeepTrue
  have hShort : ∀ i, (reports i).length ≤ cap := by
    intro i
    unfold reports
    split
    · rename_i hi
      exact (hResponse ⟨i.val,hi⟩).1
    · exact Nat.zero_le _
  have hAxes (i : Fin modes.length) :
      rspPreparationAxes modes[i] (bitsEquivFin 2 (coins (Fin.castLE hAttempts i)).equatorial)
        (sampleRSPTagAxes bits (coins (Fin.castLE hAttempts i)).tags) = axes i := by
    rw [hCoin i]
    change rspPreparationAxes modes[i] (bitsEquivFin 2 ((bitsEquivFin 2).symm (θ i)))
      (sampleRSPTagAxes bits (tags i)) = axes i
    rw [Equiv.apply_symm_apply,hTags i]
    funext j
    exact Fin.cases (hθ i) (fun _ => rfl) j
  have hDecode (i : Fin modes.length) : rspAttemptDecode decode (.prepare (axes i))
      (coins (Fin.castLE hAttempts i)) (reports (Fin.castLE hAttempts i)) = List.ofFn (labels i) := by
    rw [hCoin i,hReport i]
    exact (hResponse i).2
  obtain ⟨tape,raw,hTape,hLen,hWidth,hTests,hWins,hLabels⟩ :=
    rspPreparedPrefix_allKeeps κ L bits C₀ d N cap modes decode later coins reports axes labels hAttempts
      hAll hShort hAxes hDecode
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
  have hRetained : log.retained.length = modes.length := by
    have h := congrArg List.length hLabels
    simpa only [RSPAttemptLog.retainedLabels,List.length_map,List.length_reverse,List.length_ofFn] using h
  refine ⟨tape,raw,hTape,hLen,hWidth,hLabels,?_⟩
  intro bell
  have hTake : (raw++[bell]).take (2*N) = raw := by
    rw [← hLen,List.take_append_length]
  have hGet : (raw++[bell]).getD (2*N) [] = bell := by
    rw [← hLen,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hLength' : (raw++[bell]).length = 2*N+1 := by simp only [List.length_append,hLen,List.length_singleton]
  have hChecks : rspAttemptChecks C₀ d modes.length log = true := by
    unfold rspAttemptChecks
    rw [hRetained,show log.tests = 0 from hTests,show log.wins = 0 from hWins]
    simp [rspScoreAccepted,rspScoreDecisionOfCounts]
  change (decide ((raw++[bell]).length = 2*N+1) &&
      rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N))) &&
      rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N)))
        ((raw++[bell]).getD (2*N) [])) = _
  rw [hTake,hGet,hLength',show rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw) = true from hChecks]
  simp only [decide_true,Bool.true_and]

end QSampVerif.HNTest
