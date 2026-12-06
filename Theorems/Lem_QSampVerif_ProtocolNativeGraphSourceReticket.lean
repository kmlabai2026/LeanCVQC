import Theorems.Lem_QSampVerif_NativeSourcePristineClockRequests
import Theorems.Lem_QSampVerif_ProtocolNativeProtectedPostBell
import Theorems.Lem_QSampVerif_RSPHonestTagSelection
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphSeedInverse

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11900

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel MarkedSourcePrepass
open scoped Classical

noncomputable section

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- The actual first graph slots are distinct original retained attempts.
The indices come from the unchanged keep/test tape. -/
def originalGraphRetainedAttemptEmbedding (pick : ℕ → Bool) (K N m : ℕ)
    (h : m ≤ (rspKeptIndices pick K N).length) : Fin m ↪ ℕ where
  toFun j := (rspKeptIndices pick K N)[j.val]'(j.isLt.trans_le h)
  inj' := by
    intro a b he
    have hUnique : (rspKeptIndices pick K N).Nodup := (List.nodup_range.filter _).take
    have hf : Fin.castLE h a = Fin.castLE h b := hUnique.get_inj_iff.mp he
    exact Fin.ext (congrArg (fun j : Fin (rspKeptIndices pick K N).length => j.val) hf)

/-- Change just the original computation basis coin at each prescribed
kept attempt. The retained indices and test coins stay fixed. -/
def originalGraphReticketCoins {S : QFHEScheme} {κ L bits m : ℕ}
    (site : Fin m ↪ ℕ) (q : Fin m → Ticket) (coins : ℕ → RSPAttemptCoins S κ L bits) :
    ℕ → RSPAttemptCoins S κ L bits := fun j =>
  {coins j with equatorial := Function.extend site (fun i => (q i).1.1) (fun i => (coins i).equatorial) j}

/-- Change the first computation answer at the same original attempts.
Every tag answer and every test answer stays fixed. -/
def originalGraphReticketLabels {m : ℕ} (site : Fin m ↪ ℕ) (q : Fin m → Ticket)
    (label : ℕ → Qubits 9) : ℕ → Qubits 9 := fun j =>
  Fin.cons (Function.extend site (fun i => (q i).1.2) (fun i => label i 0) j) (Fin.tail (label j))

/-- Changing the original computation coin retains every tag basis and
all test requests. The one computation basis uses the new private coin. -/
theorem originalGraphReticket_request {S : QFHEScheme} {κ L bits m : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (site : Fin m ↪ ℕ) (q : Fin m → Ticket)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) :
    let coins' := originalGraphReticketCoins site q coins
    let old := rspIndexedRequest C₀ d modes coins
    rspIndexedRequest C₀ d modes coins' i = match old i with
      | .test trial => .test trial
      | .prepare axes => .prepare (Fin.cons
          ((modes.getD (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length
            .computational).axis (bitsEquivFin 2 (coins' i).equatorial)) (Fin.tail axes)) := by
  intro coins' old
  have hChoice : rspIndexedChoice C₀ modes.length d coins' = rspIndexedChoice C₀ modes.length d coins := rfl
  have hCoin : (coins' i).keep = (coins i).keep := rfl
  unfold old rspIndexedRequest rspAttemptRequestAtCount
  rw [hChoice,hCoin]
  by_cases hk : rspChoosePreparation C₀ modes.length d (coins i).keep = true
  · simp only [if_pos hk]; rfl
  · simp only [if_neg hk]; rfl

theorem originalGraphReticket_request_off {S : QFHEScheme} {κ L bits m : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (site : Fin m ↪ ℕ) (q : Fin m → Ticket)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) (hi : i ∉ Set.range site) :
    rspIndexedRequest C₀ d modes (originalGraphReticketCoins site q coins) i = rspIndexedRequest C₀ d modes coins i := by
  let fresh := originalGraphReticketCoins site q coins
  have hChoice : rspIndexedChoice C₀ modes.length d fresh = rspIndexedChoice C₀ modes.length d coins := rfl
  have hCoins : fresh i = coins i := by
    unfold fresh originalGraphReticketCoins
    rw [Function.extend_apply' _ _ _ hi]
  unfold rspIndexedRequest
  rw [show originalGraphReticketCoins site q coins = fresh from rfl,hChoice,hCoins]

/-- A replayed first-axis ticket goes to the corresponding physical
kept attempt and uses that attempt's original mode and tag axes. -/
theorem originalGraphReticket_request_at {S : QFHEScheme} {κ L bits m N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (q : Fin m → Ticket)
    (hM : m ≤ (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length N).length) (j : Fin m) :
    let pick := rspIndexedChoice C₀ modes.length d coins
    let site := originalGraphRetainedAttemptEmbedding pick modes.length N m hM
    let fresh := originalGraphReticketCoins site q coins
    let i := site j
    rspIndexedRequest C₀ d modes fresh i = .prepare (Fin.cons
      ((modes.getD j.val .computational).axis (bitsEquivFin 2 (q j).1.1))
      (sampleRSPTagAxes bits (coins i).tags)) := by
  intro pick site fresh i
  let kept := rspKeptIndices pick modes.length N
  have hj : j.val < kept.length := j.isLt.trans_le hM
  have hPick : rspIndexedChoice C₀ modes.length d fresh = pick := rfl
  have hRank := rspKeptIndices_rank pick modes.length N j.val hj
  have hChosen : rspChoosePreparation C₀ modes.length d (fresh i).keep = true := hRank.2.1
  have hOrdinal : (rspKeptIndices (rspIndexedChoice C₀ modes.length d fresh) modes.length i).length = j.val := by
    rw [hPick,show i = kept[j.val] from rfl]
    exact hRank.2.2
  have hAxis : (fresh i).equatorial = (q j).1.1 :=
    site.injective.extend_apply (fun k => (q k).1.1) (fun k => (coins k).equatorial) j
  have hTags : (fresh i).tags = (coins i).tags := rfl
  unfold rspIndexedRequest rspAttemptRequestAtCount
  rw [if_pos hChosen,hOrdinal,hAxis,hTags]
  rfl

/-- The original retained log after changing graph tickets uses the
prescribed original computation mode and the inverse graph label. -/
theorem originalGraphReticket_log_labels {S : QFHEScheme} {κ L bits m N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (label : ℕ → Qubits 9) (q : Fin m → Ticket)
    (hM : m ≤ (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length N).length) (j : Fin m) :
    let pick := rspIndexedChoice C₀ modes.length d coins
    let site := originalGraphRetainedAttemptEmbedding pick modes.length N m hM
    let coins' := originalGraphReticketCoins site q coins
    let log := nativeSourceProtectedLog modes.length N (rspIndexedRequest C₀ d modes coins') (originalGraphReticketLabels site q label)
    let computational := decide (modes.getD j.val .computational = .computational)
    (log.retained.reverse.map rspComputationLabel).getD j.val (.computational false) =
      nativeSourceComputationTicketLabel computational (q j) := by
  intro pick site coins' log computational
  let req := rspIndexedRequest C₀ d modes coins'
  let kept := rspKeptIndices pick modes.length N
  have hj : j.val < kept.length := j.isLt.trans_le hM
  have hPick : rspIndexedChoice C₀ modes.length d coins' = pick := rfl
  have hPrepares : sourceRequestPrepares req = pick := (nativeSourceIndexedRequest_prepares C₀ d modes coins').trans hPick
  have hLog : log.retained.reverse.map rspComputationLabel = kept.map (fun i =>
      rspComputationLabel ⟨i,sourceRequestAxes (req i),originalGraphReticketLabels site q label i⟩) := by
    simp only [log,nativeSourceProtectedLog,List.reverse_reverse,List.map_map,Function.comp_def,req,kept,hPrepares]
  have hRank := rspKeptIndices_rank pick modes.length N j.val hj
  let i := site j
  have hRetained : i = kept[j.val] := rfl
  have hChosen : rspChoosePreparation C₀ modes.length d (coins' i).keep = true := hRank.2.1
  have hOrdinal : (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins') modes.length i).length = j.val := by
    rw [hPick,hRetained]
    exact hRank.2.2
  have hAxis : (coins' i).equatorial = (q j).1.1 := by
    change Function.extend site (fun k => (q k).1.1) (fun k => (coins k).equatorial) (site j) = _
    exact site.injective.extend_apply (fun k => (q k).1.1) (fun k => (coins k).equatorial) j
  have hAnswer : originalGraphReticketLabels site q label i 0 = (q j).1.2 := by
    change Function.extend site (fun k => (q k).1.2) (fun k => label k 0) (site j) = _
    exact site.injective.extend_apply (fun k => (q k).1.2) (fun k => label k 0) j
  have hRequest : sourceRequestAxes (req i) 0 = (modes.getD j.val .computational).axis (bitsEquivFin 2 (q j).1.1) := by
    unfold req rspIndexedRequest rspAttemptRequestAtCount
    rw [if_pos hChosen]
    simp only [sourceRequestAxes,rspPreparationAxes_computation,hOrdinal,hAxis]
  rw [hLog,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hj),List.getElem_map,← hRetained]
  rw [← computationSiteLabel_record]
  change computationSiteLabel (sourceRequestAxes (req i) 0) (originalGraphReticketLabels site q label i 0) = _
  rw [hRequest,hAnswer,← nativeSourceComputationTicketLabel_request]
  cases hm : modes.getD j.val .computational <;>
    rw [show computational = _ from congrArg (fun mode => decide (mode = .computational)) hm] <;> rfl

end

end QSampVerif.HNTest.NativeMeasurement
