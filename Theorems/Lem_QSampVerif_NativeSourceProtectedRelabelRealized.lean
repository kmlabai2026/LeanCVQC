import Theorems.Lem_QSampVerif_ProtocolNativeProtectedPostBell
import Theorems.Lem_QSampVerif_NativeSourceOriginalTagSetup
import Theorems.Lem_QSampVerif_RSPCheckedTagLog

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval MarkedSourcePrepass
open scoped Classical

private theorem rspIndexedRequest_prepares {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) :
    sourceRequestPrepares (rspIndexedRequest C₀ d modes coins) = rspIndexedChoice C₀ modes.length d coins := by
  funext i
  unfold sourceRequestPrepares rspIndexedRequest rspAttemptRequestAtCount rspIndexedChoice
  cases rspChoosePreparation C₀ modes.length d (coins i).keep <;> simp only [if_true,if_false,Bool.false_eq_true]

private theorem rspIndexedRequest_relabel {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (new : ℕ → Qubits (tagSampleBits bits)) (i : ℕ) :
    let changed (j : ℕ) := {coins j with tags := new j}
    let request := rspIndexedRequest C₀ d modes coins
    rspIndexedRequest C₀ d modes changed i = match request i with
      | .test trial => .test trial
      | .prepare axes => .prepare (Fin.cons (axes 0) (sampleRSPTagAxes bits (new i))) := by
  intro changed request
  have hChoice : rspIndexedChoice C₀ modes.length d changed = rspIndexedChoice C₀ modes.length d coins := rfl
  unfold request rspIndexedRequest rspAttemptRequestAtCount
  rw [hChoice]
  by_cases h : rspChoosePreparation C₀ modes.length d (coins i).keep = true
  · simp only [show rspChoosePreparation C₀ modes.length d (changed i).keep = true from h,h,if_true]
    rfl
  · simp only [show ¬rspChoosePreparation C₀ modes.length d (changed i).keep = true from h,h]
    rfl

/-- Replace any retained tag register and its reported label while
keeping the original attempted locations, computation bases, and
individual test verdicts. The resulting protected log is a genuine
history in the original verifier's tape and reply format. -/
theorem nativeSourceProtectedRelabel_realized {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) (rows : List RSPRetainedPreparation) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let clipped (i : ℕ) := ((raw i).1.take cap,(raw i).2.take cap)
    let log := nativeSourceProtectedLog p.modes.length N request label
    let kept := rspKeptIndices (sourceRequestPrepares request) p.modes.length N
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped i) →
    rows.map RSPRetainedPreparation.attempt = kept →
    (∀ i : Fin rows.length, (rows.get i).axes 0 = sourceRequestAxes (request (rows.get i).attempt) 0) →
    ∃ w, ProtocolSourceLogRealized S p cap later {log with retained := rows.reverse} w := by
  intro N request clipped log kept hTests hRows hComputed
  have hLength : rows.length = kept.length := by rw [← hRows,List.length_map]
  let atRow (i : ℕ) (hi : i ∈ kept) : Fin rows.length :=
    ⟨kept.idxOf i,by rw [hLength]; exact List.idxOf_lt_length_of_mem hi⟩
  let newTags (i : ℕ) : Qubits (tagSampleBits p.bits) :=
    if hi : i ∈ kept then sourceDiagnosticRepresentative p.bits (fun j => (rows.get (atRow i hi)).axes j.succ)
    else (coins i).tags
  let newCoins (i : ℕ) := {coins i with tags := newTags i}
  let newLabels (i : ℕ) : Qubits 9 :=
    if hi : i ∈ kept then (rows.get (atRow i hi)).label else label i
  let newRequest := rspIndexedRequest p.calibration p.defect p.modes newCoins
  let newLog := nativeSourceProtectedLog p.modes.length N newRequest newLabels
  have hChoice : rspIndexedChoice p.calibration p.modes.length p.defect newCoins =
      rspIndexedChoice p.calibration p.modes.length p.defect coins := rfl
  have hPrep : sourceRequestPrepares newRequest = sourceRequestPrepares request := by
    rw [rspIndexedRequest_prepares p.calibration p.defect p.modes newCoins,
      rspIndexedRequest_prepares p.calibration p.defect p.modes coins,hChoice]
  have hKept (i : ℕ) (hi : i ∈ kept) : sourceRequestPrepares request i = true :=
    (List.mem_filter.mp (List.mem_of_mem_take hi)).2
  have hOff (i : ℕ) (hi : i ∉ kept) : newCoins i = coins i := by
    unfold newCoins newTags
    rw [dif_neg hi]
  have hNewTest (i : ℕ) (hi : i < N) (ht : sourceRequestPrepares newRequest i = false) :
      newLabels i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes newCoins clipped i := by
    have ht' : sourceRequestPrepares request i = false := congrFun hPrep i ▸ ht
    have hn : i ∉ kept := fun hk => Bool.false_ne_true (ht'.symm.trans (hKept i hk))
    have hr : newRequest i = request i := by
      unfold newRequest request rspIndexedRequest
      rw [hChoice,hOff i hn]
    change (if hk : i ∈ kept then (rows.get (atRow i hk)).label else label i) 0 = _
    rw [dif_neg hn]
    unfold rspIndexedWin
    rw [show rspIndexedRequest p.calibration p.defect p.modes newCoins i = request i from hr,hOff i hn]
    exact hTests i hi ht'
  have hTestRows : protectedTestIndices newRequest N = protectedTestIndices request N := by
    unfold protectedTestIndices
    rw [hPrep]
  have hVotes : (protectedTestIndices request N).map (fun i => newLabels i 0) =
      (protectedTestIndices request N).map (fun i => label i 0) := by
    apply List.map_congr_left
    intro i hi
    have hTest : (!sourceRequestPrepares request i) = true := (List.mem_filter.mp hi).2
    have hNo : i ∉ kept := by
      intro hk
      rw [hKept i hk] at hTest
      contradiction
    simp only [newLabels,dif_neg hNo]
  have hRetained : kept.map (fun i => RSPRetainedPreparation.mk i (sourceRequestAxes (newRequest i)) (newLabels i)) = rows := by
    have hNoDup : kept.Nodup := (List.nodup_range.filter _).take
    apply List.ext_getElem
    · simpa only [List.length_map] using hLength.symm
    · intro j hj hj'
      rw [List.getElem_map]
      have hIndex : (rows.get ⟨j,hj'⟩).attempt = kept[j] := by
        have h := congrArg (fun list : List ℕ => list[j]?) hRows
        simpa only [List.getElem?_map,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem
          (by simpa only [List.length_map] using hj : j < kept.length),Option.map_some,Option.some.injEq,List.get_eq_getElem] using h
      let i := (rows.get ⟨j,hj'⟩).attempt
      have hi : i ∈ kept := by
        change (rows.get ⟨j,hj'⟩).attempt ∈ kept
        rw [hIndex]
        exact List.getElem_mem (by simpa only [List.length_map] using hj : j < kept.length)
      have hRow : atRow i hi = ⟨j,hj'⟩ := by
        apply Fin.ext
        change kept.idxOf (rows.get ⟨j,hj'⟩).attempt = j
        rw [hIndex,hNoDup.idxOf_getElem]
      have hAxes : sourceRequestAxes (newRequest i) = (rows.get ⟨j,hj'⟩).axes := by
        have hReq := rspIndexedRequest_relabel p.calibration p.defect p.modes coins newTags i
        change newRequest i = _ at hReq
        cases hOrig : request i with
        | test trial =>
          have hf := hKept i hi
          simp only [sourceRequestPrepares,hOrig,Bool.false_eq_true] at hf
        | prepare axes =>
          change newRequest i = (match request i with
            | .test trial => .test trial
            | .prepare a => .prepare (Fin.cons (a 0) (sampleRSPTagAxes p.bits (newTags i)))) at hReq
          rw [hOrig] at hReq
          have hc := hComputed ⟨j,hj'⟩
          change (rows.get ⟨j,hj'⟩).axes 0 = sourceRequestAxes (request i) 0 at hc
          rw [hOrig] at hc
          rw [hReq]
          simp only [sourceRequestAxes,newTags,dif_pos hi,hRow,sourceDiagnosticRepresentative_sample]
          funext q
          refine Fin.cases ?_ (fun u => ?_) q
          · exact hc.symm
          · rfl
      have hLabel : newLabels i = (rows.get ⟨j,hj'⟩).label := by
        simp only [newLabels,dif_pos hi,hRow]
      change RSPRetainedPreparation.mk kept[j] (sourceRequestAxes (newRequest kept[j])) (newLabels kept[j]) = rows.get ⟨j,hj'⟩
      rw [← hIndex]
      change RSPRetainedPreparation.mk i (sourceRequestAxes (newRequest i)) (newLabels i) = rows.get ⟨j,hj'⟩
      rw [hAxes,hLabel]
  have hLog : newLog = {log with retained := rows.reverse} := by
    simp only [newLog,log,nativeSourceProtectedLog,hTestRows,hVotes,hPrep,← show kept = rspKeptIndices
      (sourceRequestPrepares request) p.modes.length N from rfl,hRetained]
  rw [← hLog]
  exact protocolNativeProtectedSourceLog_realized p cap A hCode newCoins raw newLabels later hNewTest

/-- All assignments summed in the checked Bell comparison produce
realized logs with the original physical Bell command. -/
theorem nativeSourceProtectedCheckedTags_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side] (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let clipped (i : ℕ) := ((raw i).1.take cap,(raw i).2.take cap)
    let log := nativeSourceProtectedLog p.modes.length N request label
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped i) →
    ∃ w, ProtocolSourceLogRealized S p cap later (log.withCheckedTags p.side marks tags) w := by
  intro N request clipped log hTests
  let tagged := log.withCheckedTags p.side marks tags
  let rows := tagged.retained.reverse
  let kept := rspKeptIndices (sourceRequestPrepares request) p.modes.length N
  have hBase : log.retained.reverse = kept.map (fun i => ⟨i,sourceRequestAxes (request i),label i⟩) := by
    simp only [log,nativeSourceProtectedLog,List.reverse_reverse,kept]
  have hRowsLen : rows.length = log.retained.reverse.length := by
    simp only [rows,tagged,RSPAttemptLog.withCheckedTags,List.reverse_reverse,List.length_mapIdx]
  have hRow (i : ℕ) (hi : i < rows.length) :
      let j := show i < log.retained.reverse.length from hRowsLen ▸ hi
      (rows[i]'hi).attempt = (log.retained.reverse[i]'j).attempt ∧
        (rows[i]'hi).axes 0 = (log.retained.reverse[i]'j).axes 0 := by
    simp only [rows,tagged,RSPAttemptLog.withCheckedTags,List.reverse_reverse,List.getElem_mapIdx]
    exact ⟨rfl,rfl⟩
  have hAttempts : rows.map RSPRetainedPreparation.attempt = kept := by
    have hAttempts' : rows.map RSPRetainedPreparation.attempt = log.retained.reverse.map RSPRetainedPreparation.attempt := by
      apply List.ext_getElem
      · simpa only [List.length_map] using hRowsLen
      · intro i hi hj
        simp only [List.getElem_map]
        exact (hRow i (by simpa only [List.length_map] using hi)).1
    rw [hAttempts',hBase,List.map_map]
    exact List.map_id kept
  have hAxes (i : Fin rows.length) : (rows.get i).axes 0 = sourceRequestAxes (request (rows.get i).attempt) 0 := by
    obtain ⟨ha,hc⟩ := hRow i.val i.isLt
    rw [List.get_eq_getElem,ha,hc]
    simp only [hBase,List.getElem_map]
  have hLog : tagged = {log with retained := rows.reverse} := by
    simp only [tagged,RSPAttemptLog.withCheckedTags,rows,List.reverse_reverse]
  change ∃ w, ProtocolSourceLogRealized S p cap later tagged w
  rw [hLog]
  exact nativeSourceProtectedRelabel_realized p cap A hCode coins raw label later rows hTests hAttempts hAxes

end QSampVerif.HNTest.NativeLabel
