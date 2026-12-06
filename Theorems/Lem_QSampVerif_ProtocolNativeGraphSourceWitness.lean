import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReticket
import Theorems.Lem_QSampVerif_NativeSourceProtectedRelabelRealized

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel MarkedSourcePrepass MBQCPadWord
open scoped Classical

noncomputable section

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem sourceProtectedLog_sameGuards {K N r : ℕ} [NeZero r] (C₀ d : ℕ)
    (old fresh : ℕ → RSPAttemptRequest) (left right : ℕ → Qubits 9)
    (hKeep : sourceRequestPrepares fresh = sourceRequestPrepares old)
    (hTest : ∀ i, sourceRequestPrepares old i = false → right i 0 = left i 0)
    (hTag : ∀ i (j : Fin 8), sourceRequestAxes (fresh i) j.succ = sourceRequestAxes (old i) j.succ ∧
      right i j.succ = left i j.succ) :
    let L := nativeSourceProtectedLog K N old left
    let R := nativeSourceProtectedLog K N fresh right
    R.retained.length = L.retained.length ∧ rspAttemptChecks C₀ d K R = rspAttemptChecks C₀ d K L ∧
      rspVerifierTagMessage r R = rspVerifierTagMessage r L ∧ rspTagPrivateLabel r R = rspTagPrivateLabel r L := by
  intro L R
  let tests := (List.range N).filter (fun i => !sourceRequestPrepares old i)
  have hTests : (List.range N).filter (fun i => !sourceRequestPrepares fresh i) = tests := by
    rw [hKeep]
  have hVotes : tests.map (fun j => right j 0) = tests.map (fun j => left j 0) := by
    apply List.map_congr_left
    intro i hi
    have h := (List.mem_filter.mp hi).2
    exact hTest i (by cases hs : sourceRequestPrepares old i <;> simp_all)
  have hLen : R.retained.length = L.retained.length := by
    simp only [R,L,nativeSourceProtectedLog,List.length_reverse,List.length_map,hKeep]
  refine ⟨hLen,?_,?_,?_⟩
  · have hCount : R.tests = L.tests := congrArg List.length hTests
    have hWin : R.wins = L.wins := by
      change ((List.range N).filter (fun i => !sourceRequestPrepares fresh i) |>.map (fun j => right j 0)).count true = _
      rw [hTests,hVotes]
      rfl
    rw [rspAttemptChecks,rspAttemptChecks,hLen,hCount,hWin]
  · simp only [rspVerifierTagMessage,R,L,nativeSourceProtectedLog,List.reverse_reverse,List.map_map,Function.comp_def,hKeep]
  ·
    funext ⟨v,j⟩
    simp only [rspTagPrivateLabel,R,L,nativeSourceProtectedLog,List.reverse_reverse,List.getElem?_map,hKeep]
    cases hx : (rspKeptIndices (sourceRequestPrepares old) K N)[v.1.val*r+v.2.val]? with
    | none => rfl
    | some u => exact Prod.ext (hTag u j).1 (hTag u j).2

/-- Any prescribed original full graph seed has a realizing original
source tape and log, provided the original kept graph slots exist and
the test openings agree with the protected source labels. The same
scores and physical Bell replies are accepted after the replacement. -/
theorem originalRSPGraphSeed_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side] (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9)
    (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (seed : Seed plans) (after : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let choice := rspIndexedChoice p.calibration p.modes.length p.defect coins
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let capRaw (j : ℕ) := ((raw j).1.take cap,(raw j).2.take cap)
    let prior := (nativeSourceProtectedLog p.modes.length N request label).withCheckedTags p.side marks tags
    let mode (i : Fin (mbqcPlanVertices plans)) := decide (p.modes.getD i.val .computational = .computational)
    let later := originalRSPGraphSeedLater plans mode seed after
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    mbqcPlanVertices plans ≤ (rspKeptIndices choice p.modes.length N).length →
    p.side*p.side ≤ (rspKeptIndices choice p.modes.length N).length →
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins capRaw i) →
    ∃ log w, ProtocolSourceLogRealized S p cap later log w ∧
      w.1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after ∧
      originalRSPGraphSeed plans log w.1 bits = seed ∧
      log.retained.length = prior.retained.length ∧
      rspAttemptChecks p.calibration p.defect p.modes.length log = rspAttemptChecks p.calibration p.defect p.modes.length prior ∧
      rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side prior ∧
      ∀ reply, rspTagReplyAccepted p.side log reply = rspTagReplyAccepted p.side prior reply := by
  intro N choice request capRaw prior mode later bits hM hFull hTest
  let site := originalGraphRetainedAttemptEmbedding choice p.modes.length N (mbqcPlanVertices plans) hM
  let q := originalRSPGraphSeedTickets mode seed.1
  let coins' := originalGraphReticketCoins site q coins
  let label' := originalGraphReticketLabels site q label
  let request' := rspIndexedRequest p.calibration p.defect p.modes coins'
  let changed := nativeSourceProtectedLog p.modes.length N request' label'
  let previous := nativeSourceProtectedLog p.modes.length N request label
  let log := changed.withCheckedTags p.side marks tags
  let keep := rspKeptIndices choice p.modes.length N
  have hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins' = choice := rfl
  have hKeep0 : sourceRequestPrepares request = choice := nativeSourceIndexedRequest_prepares _ _ _ _
  have hKeep : sourceRequestPrepares request' = sourceRequestPrepares request :=
    (nativeSourceIndexedRequest_prepares _ _ _ _).trans (hPick.trans hKeep0.symm)
  have hAvoid (i : ℕ) (hi : sourceRequestPrepares request i = false) : ¬∃ j, site j = i := by
    rintro ⟨j,rfl⟩
    have hMem : site j ∈ keep := List.getElem_mem (j.isLt.trans_le hM)
    have ht : choice (site j) = true := (List.mem_filter.mp (List.mem_of_mem_take hMem)).2
    rw [hKeep0,ht] at hi
    contradiction
  have hLabelOff (i : ℕ) (hi : sourceRequestPrepares request i = false) : label' i 0 = label i 0 := by
    change Function.extend site (fun j => (q j).1.2) (fun j => label j 0) i = _
    exact Function.extend_apply' _ _ _ (hAvoid i hi)
  have hNewTest (i : ℕ) (hi : i < N) (ht : sourceRequestPrepares request' i = false) :
      label' i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins' capRaw i := by
    have ht₀ : sourceRequestPrepares request i = false := congrFun hKeep i ▸ ht
    have hCoin : coins' i = coins i := by
      unfold coins' originalGraphReticketCoins
      rw [Function.extend_apply' _ _ _ (hAvoid i ht₀)]
    have hReq : request' i = request i := by
      unfold request' request rspIndexedRequest
      rw [hPick,hCoin]
    unfold rspIndexedWin
    rw [show rspIndexedRequest p.calibration p.defect p.modes coins' i = request i from hReq,hCoin]
    exact (hLabelOff i ht₀).trans (hTest i hi ht₀)
  have hTag (i : ℕ) (j : Fin 8) : sourceRequestAxes (request' i) j.succ = sourceRequestAxes (request i) j.succ ∧
      label' i j.succ = label i j.succ := by
    refine ⟨?_,rfl⟩
    have hReq := originalGraphReticket_request p.calibration p.defect p.modes site q coins i
    change request' i = (match request i with
      | .test trial => .test trial
      | .prepare axes => .prepare (Fin.cons
        ((p.modes.getD (rspKeptIndices choice p.modes.length i).length .computational).axis
          (bitsEquivFin 2 (coins' i).equatorial)) (Fin.tail axes))) at hReq
    rw [hReq]
    cases h : request i <;> rfl
  obtain ⟨hLen,hScore,hBell,hPrivate⟩ := sourceProtectedLog_sameGuards (K := p.modes.length) (N := N) (r := p.side)
    p.calibration p.defect request request' label label' hKeep hLabelOff hTag
  have hFullPrev : p.side*p.side ≤ previous.retained.length := by
    simpa only [previous,nativeSourceProtectedLog,List.length_reverse,List.length_map,hKeep0] using hFull
  have hFullNow : p.side*p.side ≤ changed.retained.length := hLen.symm ▸ hFullPrev
  have hLen' : log.retained.length = prior.retained.length := by
    simpa only [log,prior,RSPAttemptLog.withCheckedTags,List.length_mapIdx,List.length_reverse] using hLen
  have hScore' : rspAttemptChecks p.calibration p.defect p.modes.length log =
      rspAttemptChecks p.calibration p.defect p.modes.length prior := by
    rw [show log = changed.withCheckedTags p.side marks tags from rfl,
      show prior = previous.withCheckedTags p.side marks tags from rfl,
      RSPAttemptLog.withCheckedTags_score,RSPAttemptLog.withCheckedTags_score]
    exact hScore
  have hBell' : rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side prior := by
    rw [show log = changed.withCheckedTags p.side marks tags from rfl,
      show prior = previous.withCheckedTags p.side marks tags from rfl,
      RSPAttemptLog.withCheckedTags_question,RSPAttemptLog.withCheckedTags_question]
    exact hBell
  have hTag' : rspTagPrivateLabel p.side log = rspTagPrivateLabel p.side prior := by
    funext i
    rw [show log = changed.withCheckedTags p.side marks tags from rfl,
      show prior = previous.withCheckedTags p.side marks tags from rfl,
      RSPAttemptLog.withCheckedTags_tag p.side marks changed tags hFullNow,
      RSPAttemptLog.withCheckedTags_tag p.side marks previous tags hFullPrev,congrFun hPrivate i]
  obtain ⟨w,hReal⟩ := nativeSourceProtectedCheckedTags_realized p cap A hCode coins' raw label' later marks tags hNewTest
  let pre := w.1.take bits
  have hTape : pre++later = w.1 := by
    change w.1.take bits++later = w.1
    rw [← hReal.2.1,List.take_append_drop]
  have hKeyOut : originalRSPGraphSeed plans log w.1 bits = seed := by
    by_cases hm : mbqcPlanVertices plans = 0
    · apply Prod.ext <;> funext j <;> exact False.elim (Nat.not_lt_zero j.val (j.isLt.trans_eq hm))
    · have hLater : bits ≤ w.1.length := by
        have hSource := hReal.2.1
        by_contra hShort
        have hZero : (w.1.drop bits).length = 0 := by simp only [List.length_drop]; omega
        have hLen : (w.1.drop bits).length = later.length := congrArg List.length hSource
        have hPad : 0 < later.length := by
          unfold later originalRSPGraphSeedLater
          simp only [List.length_append,List.length_ofFn]
          omega
        omega
      have hPre : pre.length = bits := by simp only [pre,List.length_take,Nat.min_eq_left hLater]
      have hLabels (j : Fin (mbqcPlanVertices plans)) :
          log.computationLabels.getD j.val (.computational false) = nativeSourceComputationTicketLabel (mode j) (q j) := by
        rw [show log = changed.withCheckedTags p.side marks tags from rfl,RSPAttemptLog.withCheckedTags_computation]
        exact originalGraphReticket_log_labels p.calibration p.defect p.modes coins label q hM j
      have hKey := originalRSPGraphSeed_inverse plans mode seed pre after log hLabels
      change originalRSPGraphSeed plans log (pre++later) pre.length = seed at hKey
      rw [hPre,hTape] at hKey
      exact hKey
  have hAfter : w.1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after := by
    rw [← List.drop_drop,hReal.2.1]
    exact originalRSPGraphSeedLater_drop plans mode seed after
  exact ⟨log,w,hReal,hAfter,hKeyOut,hLen',hScore',hBell',fun reply => by simp only [rspTagReplyAccepted,hTag']⟩

end

end QSampVerif.HNTest.NativeMeasurement
