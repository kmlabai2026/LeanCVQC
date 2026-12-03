import Theorems.Lem_QSampVerif_RSPHonestTagSelection
import Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence
import Theorems.Lem_QSampVerif_RSPAcceptedPrefixKeys

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Each retained bank's axes are compatible with the prescribed mode
of its chronological rank, regardless of the first encrypted reply. -/
theorem rspIndexedLog_retainedLabels_mode {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) :
    let log := rspIndexedLog decode C₀ d modes coins reply N
    ∀ (i : Fin modes.length) (hi : i.val < log.retainedLabels.length),
      ∃ θ : Fin 4, modes[i].axis θ = (log.retainedLabels[i.val]'hi).1 0 := by
  intro log i hi
  let choose := rspIndexedChoice C₀ modes.length d coins
  let selected := rspKeptIndices choose modes.length N
  have hLen : i.val < selected.length := by
    simpa only [log,RSPAttemptLog.retainedLabels,rspIndexedLog,List.length_map,List.length_reverse] using hi
  let j := selected[i.val]
  let θ := bitsEquivFin 2 (coins j).equatorial
  let axes := rspPreparationAxes modes[i] θ (sampleRSPTagAxes bits (coins j).tags)
  have hRank := rspKeptIndices_rank choose modes.length N i.val hLen
  have hReq : rspIndexedRequest C₀ d modes coins j = .prepare axes := by
    have hCoin : rspChoosePreparation C₀ modes.length d (coins j).keep = true := hRank.2.1
    unfold rspIndexedRequest rspAttemptRequestAtCount
    rw [if_pos hCoin]
    change RSPAttemptRequest.prepare
      (rspPreparationAxes (modes.getD (rspKeptIndices choose modes.length j).length .computational)
        θ (sampleRSPTagAxes bits (coins j).tags)) = _
    rw [show (rspKeptIndices choose modes.length j).length = i.val from hRank.2.2,List.getD_eq_getElem _ _ i.isLt]
    rfl
  refine ⟨θ,?_⟩
  simp only [log,RSPAttemptLog.retainedLabels,rspIndexedLog,List.reverse_reverse,List.getElem_map]
  change modes[i].axis θ = (rspIndexedRetained decode C₀ d modes coins reply j).axes 0
  unfold rspIndexedRetained
  rw [hReq]
  rfl

/-- The compatibility required by a synthetic history comes from the
literal accepted log itself, with no extra restriction on the prover. -/
theorem rspVerifierAccepted_retainedLabels_mode (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (h : rspVerifierAccepted S κ L bits C₀ d r modes decode coins raw = true) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    ∃ axes : Fin modes.length → Fin 9 → Axis, ∃ labels : Fin modes.length → Qubits 9,
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) ∧
      ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0 := by
  intro log
  have hLen : log.retainedLabels.length = modes.length := by
    have h := rspVerifierAccepted_fullRetained S κ L bits C₀ d r modes decode coins raw h
    simpa only [RSPAttemptLog.retainedLabels,List.length_map,List.length_reverse] using h
  let pair (i : Fin modes.length) : (Fin 9 → Axis) × Qubits 9 := log.retainedLabels[i.val]'(hLen.symm ▸ i.isLt)
  refine ⟨fun i => (pair i).1,fun i => (pair i).2,?_,?_⟩
  · apply List.ext_getElem
    · simp only [List.length_ofFn,hLen]
    · intro i hi hRight
      rw [List.getElem_ofFn]
  · intro i
    let property (l : RSPAttemptLog) :=
      ∀ hi : i.val < l.retainedLabels.length, ∃ θ : Fin 4, modes[i].axis θ = (l.retainedLabels[i.val]'hi).1 0
    have hForm : log = rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j coins)
        (fun j => (rspCompletedReplies raw).getD j ([],[])) (raw.length/2) := by
      unfold log
      rw [rspVerifierPrefixLog_eq_indexed]
    exact (congrArg property hForm).mpr
      (rspIndexedLog_retainedLabels_mode decode C₀ d (raw.length/2) modes _ _ i) (hLen.symm ▸ i.isLt)

end QSampVerif.HNTest
