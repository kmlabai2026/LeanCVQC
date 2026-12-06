import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- A fixed actual transcript prefix can be removed from the message
policy while keeping each original prover clock and reported row, and
its complete matrix product on arbitrary entangled inputs. -/
theorem adaptiveRecordsKraus_prefixShift (P : Prover) (original retained : Transcript → Str)
    (initial : Transcript) (countLimit : ℕ)
    (hNext : ∀ tail : Transcript, tail.length < countLimit → original (initial++tail) = retained tail)
    (start count : ℕ) (path : Path P start count) (past : Transcript) (hTime : past.length + count ≤ countLimit) :
    adaptiveRecords P original start count path (initial++past) = adaptiveRecords P retained start count path past ∧
      adaptivePathKraus P original start count path (initial++past) = adaptivePathKraus P retained start count path past := by
  induction count generalizing start past with
  | zero => exact ⟨rfl,rfl⟩
  | succ count ih =>
    obtain ⟨a,tail⟩ := path
    let msg := retained past
    let row := (msg,reply P.steps[start]? a)
    have hLen : past.length < countLimit := by omega
    have hMsg : original (initial++past) = msg := hNext past hLen
    have hTime' : (past++[row]).length + count ≤ countLimit := by
      simp only [List.length_append,List.length_singleton]
      omega
    obtain ⟨hr,hK⟩ := ih (start+1) tail (past++[row]) hTime'
    constructor
    · simp only [adaptiveRecords,hMsg,msg,row,hr,List.append_assoc]
    · simp only [adaptivePathKraus,hMsg,msg,row,hK,List.append_assoc]

/-- The same native path, regarded as a retained suffix, appends
exactly its original observed records after the fixed source history. -/
theorem adaptiveResourceHistoryKraus_prefixShift (P : Prover) (original retained : Transcript → Str)
    (initial : Transcript) (count : ℕ)
    (hNext : ∀ tail : Transcript, tail.length < count → original (initial++tail) = retained tail)
    (start : ℕ) (path : Path P start count) :
    adaptiveResourceHistory P original start count path initial = initial++adaptiveResourceHistory P retained start count path [] ∧
      adaptivePathKraus P original start count path initial = adaptivePathKraus P retained start count path [] := by
  have h := adaptiveRecordsKraus_prefixShift P original retained initial count hNext start count path [] (by simp)
  simp only [List.append_nil] at h
  exact ⟨congrArg (fun records => initial++records.map Prod.snd) h.1,h.2⟩

end

end QSampVerif.NativeFixedTranscript
