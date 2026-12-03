import Theorems.Lem_QSampVerif_NativeSourceIndexedAttemptPath
import Theorems.Lem_QSampVerif_RSPAttemptReplies

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval NativeMeasurement

/-- Parse the source's grouped record list into the exact verifier log. -/
def nativeSourceGroupedLog (K : ℕ) (request : ℕ → RSPAttemptRequest) (records : List NativeSourcePublicRecord) : RSPAttemptLog :=
  nativeSourceWindowPrefixLog K request (fun i => records.getD i ([],[],fun _ => false)) records.length

private theorem windowLog_congr_prefix (K N : ℕ) (req : ℕ → RSPAttemptRequest)
    (f g : ℕ → NativeSourcePublicRecord) (h : ∀ i < N, f i = g i) :
    nativeSourceWindowPrefixLog K req f N = nativeSourceWindowPrefixLog K req g N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [nativeSourceWindowPrefixLog,nativeSourceWindowPrefixLog,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem indexedLog_congr_prefix {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (coins other : ℕ → RSPAttemptCoins S κ L bits)
    (f g : ℕ → Str × Str) (hCoins : ∀ i < N, coins i = other i) (hRaw : ∀ i < N, f i = g i) :
    rspIndexedLog decode C₀ d modes coins f N = rspIndexedLog decode C₀ d modes other g N := by
  induction N with
  | zero => simp [rspIndexedLog,rspKeptIndices]
  | succ n ih =>
    rw [rspIndexedLog_succ,rspIndexedLog_succ,ih (fun i hi => hCoins i (by omega)) (fun i hi => hRaw i (by omega)),
      hCoins n (by omega),hRaw n (by omega)]

private theorem completedReplies_flatMap {A : Type*} (indices : List A) (raw : A → Str × Str) (cap : ℕ) :
    rspCompletedReplies (indices.flatMap (fun i => [(raw i).1.take cap,(raw i).2.take cap])) =
      indices.map (fun i => ((raw i).1.take cap,(raw i).2.take cap)) := by
  induction indices with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append,rspCompletedReplies,ih]

/-- The original two raw reply fibers remain in the verifier path after
any outer clipping. The measured path uses the entire reply words. -/
theorem nativeSourceRawArray_replies (P : Prover) (msg : ℕ → Str) (N cap : ℕ)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (i : Fin N) :
    let tr := attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)
    (rspCompletedReplies (tr.map fun row => row.2.take cap)).getD i.val ([],[]) =
      ((nativeSourceRawArray P out i.val).1.take cap,(nativeSourceRawArray P out i.val).2.take cap) := by
  intro tr
  let raw (j : Fin N) := nativeSourceRawArray P out j.val
  have h (j : Fin N) : raw j = (reply P.steps[2*j.val]? (out j).1, reply P.steps[2*j.val+1]? (out j).2) := by
    simp [raw,nativeSourceRawArray]
  rw [show tr = _ from attemptPathTranscript_eq_initialArray P msg N out]
  simp only [List.map_flatMap,List.map_cons,List.map_nil]
  have hFlat : (List.finRange N).flatMap (fun j =>
      [(reply P.steps[2*j.val]? (out j).1).take cap,(reply P.steps[2*j.val+1]? (out j).2).take cap]) =
      (List.finRange N).flatMap (fun j => [(raw j).1.take cap,(raw j).2.take cap]) := by
    apply List.flatMap_congr
    intro j _
    rw [h]
  rw [hFlat,completedReplies_flatMap (List.finRange N) raw cap]
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_finRange]
  rfl

/-- The chronological record list computes exactly its indexed source
log, including the verdict and retained labels. -/
theorem nativeSourceGroupedLog_eq_indexed {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) :
    let req := rspIndexedRequest C₀ d modes coins
    let indexed := nativeSourceIndexedRecord decode C₀ d modes coins raw
    let records := (List.finRange N).map (fun i => indexed i.val)
    nativeSourceGroupedLog modes.length req records = rspIndexedLog decode C₀ d modes coins raw N := by
  intro req indexed records
  have hRecords : records.length = N := by simp [records]
  have hAt (i : ℕ) (hi : i < N) : records.getD i ([],[],fun _ => false) = indexed i := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [records,List.getElem_map,List.getElem_finRange]
    rfl
  unfold nativeSourceGroupedLog
  rw [hRecords,windowLog_congr_prefix modes.length N req _ indexed hAt]
  exact nativeSourceWindowPrefixLog_indexed decode C₀ d modes coins raw N

/-- The actual clipped trajectory replay uses the same indexed coin and
raw reply arrays as the exact split physical source experiment. -/
theorem rspVerifierPrefixLog_eq_sourceSections {S : QFHEScheme} {κ L bits N : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d cap : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (suffix : Str) (msg : ℕ → Str) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) ++ suffix
    let coins := rspSourceSectionCoins setup cipher
    let tr := attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)
    let raw := nativeSourceRawArray P out
    rspIndexedLog decode C₀ d modes coins (fun i => ((raw i).1.take cap,(raw i).2.take cap)) N =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map fun row => row.2.take cap) := by
  intro tape coins tr raw
  have hTr : tr.length = 2*N := by
    change (attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)).length = _
    rw [attemptPathTranscript_eq_initialArray]
    simp [List.length_flatMap,List.sum_replicate,mul_comm]
  rw [rspVerifierPrefixLog_eq_indexed]
  simp only [List.length_map,hTr,show 2*N/2 = N by omega]
  exact indexedLog_congr_prefix decode C₀ d N modes coins (fun i => rspAttemptCoinsAt S κ L bits i tape)
    (fun i => ((raw i).1.take cap,(raw i).2.take cap))
    (fun i => (rspCompletedReplies (tr.map fun row => row.2.take cap)).getD i ([],[]))
    (fun i hi => (rspSourceSectionCoins_parse setup cipher suffix ⟨i,hi⟩).symm)
    (fun i hi => (nativeSourceRawArray_replies P msg N cap out ⟨i,hi⟩).symm)

/-- Exact original verifier log from the native recorded source path.
The chart stores full original raw words but the verifier reads the
same fields under its actual message cap. -/
theorem nativeSourceGroupedLog_eq_literal {S : QFHEScheme} {κ L bits N packetSize data gates reports cap : ℕ}
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (out : ∀ i : Fin N, NativeSourceAttemptRaw P i.val) (suffix : Str) (msg : ℕ → Str)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCap : reports ≤ cap) (hNine : 9 ≤ cap) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) ++ suffix
    let coins := rspSourceSectionCoins setup cipher
    let req := rspIndexedRequest C₀ d modes coins
    let decode := sourceFirstDecoder sourceCircuit.code
    let records := (List.finRange N).map (fun i => nativeSourceIndexedRecord decode C₀ d modes coins (nativeSourceRawArray P out) i.val)
    let tr := attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N out)
    nativeSourceGroupedLog modes.length req records =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map fun row => row.2.take cap) := by
  intro tape coins req decode records tr
  let raw := nativeSourceRawArray P out
  let clipped i := ((raw i).1.take cap,(raw i).2.take cap)
  have hLeft : nativeSourceGroupedLog modes.length req records = rspIndexedLog decode C₀ d modes coins raw N :=
    nativeSourceGroupedLog_eq_indexed decode C₀ d N modes coins raw
  have hFit (i : ℕ) := rspIndexedRequest_report_fit hPackets hCap hNine C₀ d modes coins i
  have hClip : rspIndexedLog decode C₀ d modes coins clipped N = rspIndexedLog decode C₀ d modes coins raw N :=
    rspIndexedLog_clip sourceCircuit.code C₀ d cap N modes coins raw (fun i _ => (hFit i).1) (fun i _ => (hFit i).2)
  exact hLeft.trans (hClip.symm.trans (rspVerifierPrefixLog_eq_sourceSections P decode C₀ d cap modes setup cipher out suffix msg))

end QSampVerif.HNTest.NativeLabel
