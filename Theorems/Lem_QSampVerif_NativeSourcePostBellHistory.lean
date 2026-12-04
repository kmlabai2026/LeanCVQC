import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_RSPSyntheticPostBellHistory
import Theorems.Lem_QSampVerif_RSPHonestTagSelection

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement

/-- The fixed source setup specifies the real preparation basis at each
retained rank. Substituting the measured label preserves compatibility
with the original mode, including in the challenge experiments. -/
theorem nativeSourceProtectedLog_modes {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (label : ℕ → Qubits 9) :
    let request := rspIndexedRequest C₀ d modes coins
    let log := nativeSourceProtectedLog modes.length N request label
    rspAttemptChecks C₀ d modes.length log = true →
    ∃ axes : Fin modes.length → SourceAxisRequest, ∃ labels : Fin modes.length → Qubits 9,
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) ∧
      ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0 := by
  intro request log hPass
  let choose := rspIndexedChoice C₀ modes.length d coins
  have hChoose : sourceRequestPrepares request = choose := by
    funext i
    change sourceRequestPrepares (rspIndexedRequest C₀ d modes coins) i = _
    unfold sourceRequestPrepares rspIndexedRequest rspAttemptRequestAtCount choose
    cases h : rspChoosePreparation C₀ modes.length d (coins i).keep <;> simp [rspIndexedChoice,h]
  let kept := rspKeptIndices choose modes.length N
  have hRetained : log.retained.length = kept.length := by
    simp only [log,nativeSourceProtectedLog,List.length_reverse,List.length_map,hChoose,kept]
  have hKept : kept.length = modes.length := by
    have hFull : modes.length ≤ log.retained.length := by
      simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hPass
      exact hPass.1
    have hShort : kept.length ≤ modes.length := by
      rw [show kept.length = min modes.length ((List.range N).filter choose).length from rspKeptIndices_count _ _ _]
      exact Nat.min_le_left _ _
    omega
  let attempt (i : Fin modes.length) : ℕ := kept[i.val]'(hKept.symm ▸ i.isLt)
  let axes (i : Fin modes.length) := sourceRequestAxes (request (attempt i))
  let labels (i : Fin modes.length) := label (attempt i)
  refine ⟨axes,labels,?_,?_⟩
  · simp only [log,nativeSourceProtectedLog,RSPAttemptLog.retainedLabels,List.reverse_reverse,List.map_map,
      Function.comp_def,hChoose]
    change kept.map (fun i => (sourceRequestAxes (request i),label i)) = _
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn,hKept]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_ofFn]
  · intro i
    let j := attempt i
    let θ := bitsEquivFin 2 (coins j).equatorial
    have hRank := rspKeptIndices_rank choose modes.length N i.val (hKept.symm ▸ i.isLt)
    have hCoin : rspChoosePreparation C₀ modes.length d (coins j).keep = true := hRank.2.1
    have hRank' : (rspKeptIndices choose modes.length j).length = i.val := hRank.2.2
    have hReq : request j = .prepare (rspPreparationAxes modes[i] θ (sampleRSPTagAxes bits (coins j).tags)) := by
      unfold request rspIndexedRequest rspAttemptRequestAtCount
      rw [if_pos hCoin,hRank',List.getD_eq_getElem _ _ i.isLt]
      rfl
    refine ⟨θ,?_⟩
    change _ = sourceRequestAxes (request j) 0
    rw [hReq]
    rfl

/-- For every score-passing protected history, the original verifier
can be run after the genuine Bell reply using the independent prepared
advice. The synthetic prefix has the original clock and later tape, and
its source acceptance is precisely the Bell predicate of the actual log. -/
theorem nativeSourceProtectedSyntheticPrefix {S : QFHEScheme} {κ L bits cap : ℕ}
    (C₀ d r : ℕ) [NeZero r] (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (label : ℕ → Qubits 9)
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (later bell : Str)
    (hSeed : rspChoosePreparation C₀ modes.length d seed = true)
    (hBell : bell.length ≤ cap) :
    let N := rspAttemptCount C₀ modes.length d
    let log := nativeSourceProtectedLog modes.length N (rspIndexedRequest C₀ d modes coins) label
    let rows := (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label)++A.attemptPadding seed (N-modes.length)
    let tape := rows.flatMap Prod.fst++later
    let history := rspSyntheticPrefix rows bell
    let raw := history.map (fun row => row.2.take cap)
    let decode := sourceFirstDecoder sourceCircuit.code
    rspAttemptChecks C₀ d modes.length log = true →
    history.length = 2*N+1 ∧ tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧
      (∀ row ∈ rows, row.2.length ≤ cap) ∧
      (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw).retainedLabels = log.retainedLabels ∧
      rspVerifierAccepted S κ L bits C₀ d r modes decode tape raw = rspTagReplyAccepted r log bell := by
  intro N log rows tape history raw decode hChecks
  have hK : modes.length ≤ N := by
    have hFull := hChecks
    simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hFull
    apply hFull.1.trans
    simp only [log,nativeSourceProtectedLog,List.length_reverse,List.length_map,rspKeptIndices,List.length_take]
    exact (Nat.min_le_right _ _).trans (by simpa only [List.length_range] using List.length_filter_le _ (List.range N))
  obtain ⟨axes,labels,hLabels,hMode⟩ := nativeSourceProtectedLog_modes C₀ d N modes coins label hChecks
  have hRows : A.attemptRows (N := N) seed modes axes labels = rows :=
    A.attemptRows_eq_lookup seed modes axes labels log hK hLabels
  obtain ⟨hHist,hTape,hBound,hRealized,hRealizedBell⟩ :=
    A.syntheticPrefix_exact (C₀ := C₀) (d := d) (r := r) seed modes axes labels later bell hK hSeed hMode hBell
  rw [hRows] at hHist hTape hBound hRealized hRealizedBell
  have hSame : (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw).retainedLabels = log.retainedLabels :=
    hRealized.trans hLabels.symm
  refine ⟨hHist,hTape,hBound,hSame,hRealizedBell.trans ?_⟩
  exact rspTagReplyAccepted_eq_of_retainedLabels r _ _ bell hSame

end QSampVerif.HNTest.NativeLabel
