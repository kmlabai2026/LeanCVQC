import Theorems.Lem_QSampVerif_NativeAdaptiveRecordIndices

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Fixing the complete native outcome word fixes the literal prover
replies, including the unused bits, under either verifier callback. -/
theorem adaptiveRecords_raw_eq (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past past' : Transcript) :
    (adaptiveRecords P left i k a past).map (Prod.snd ∘ Prod.snd) =
      (adaptiveRecords P right i k a past').map (Prod.snd ∘ Prod.snd) := by
  induction k generalizing i past past' with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    rw [adaptiveRecords,adaptiveRecords,List.map_cons,List.map_cons]
    exact congrArg (List.cons (reply P.steps[i]? a)) (ih (i+1) tail _ _)

/-- A public policy that agrees at equal absolute clocks gives identical
appended records across different original prefix transcripts. -/
theorem adaptiveRecords_eq_of_length (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past past' : Transcript)
    (hLength : past.length = past'.length)
    (hNext : ∀ u v : Transcript, u.length = v.length → left u = right v) :
    adaptiveRecords P left i k a past = adaptiveRecords P right i k a past' := by
  induction k generalizing i past past' with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    rw [adaptiveRecords,adaptiveRecords]
    have hMsg := hNext past past' hLength
    have hTail := ih (i+1) tail (past++[(left past,reply P.steps[i]? a)])
      (past'++[(right past',reply P.steps[i]? a)]) (by simp only [List.length_append,List.length_singleton,hLength])
    exact congrArg₂ List.cons (congrArg (fun m => (P.steps[i]?,m,reply P.steps[i]? a)) hMsg) hTail

/-- If two verifier callbacks agree on the prefixes of one fixed
complete native path, they induce the same complete records there. -/
theorem adaptiveRecords_eq_of_prefixCommand (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past : Transcript) :
    let records := adaptiveRecords P left i k a past
    let full := past ++ records.map Prod.snd
    (∀ j < k, left (full.take (past.length+j)) = right (full.take (past.length+j))) →
    adaptiveRecords P left i k a past = adaptiveRecords P right i k a past := by
  induction k generalizing i past with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    intro records full hNext
    let pastL := past ++ [(left past,reply P.steps[i]? a)]
    have hFull : full = pastL ++ (adaptiveRecords P left (i+1) k tail pastL).map Prod.snd := by
      simp only [full,records,adaptiveRecords,List.map_cons,pastL,List.append_assoc,List.singleton_append]
    have hHead : left past = right past := by
      have h := hNext 0 (Nat.zero_lt_succ k)
      change left ((past ++ records.map Prod.snd).take (past.length+0)) = _ at h
      simpa only [full,Nat.add_zero,List.take_append_length] using h
    have hTail := ih (i+1) tail pastL (by
      intro j hj
      have h := hNext (j+1) (Nat.succ_lt_succ hj)
      have hLen : pastL.length+j = past.length+(j+1) := by simp [pastL]; omega
      rwa [hFull,← hLen] at h)
    rw [adaptiveRecords,adaptiveRecords]
    change (P.steps[i]?,left past,reply P.steps[i]? a) :: adaptiveRecords P left (i+1) k tail pastL = _
    rw [hTail]
    rw [show past ++ [(right past,reply P.steps[i]? a)] = pastL from by rw [← hHead]]
    exact congrArg (fun msg => (P.steps[i]?,msg,reply P.steps[i]? a) ::
      adaptiveRecords P right (i+1) k tail pastL) hHead

/-- Matching the literal verifier commands along the fixed path also
preserves its physical born state for any initial amplitude. -/
theorem adaptivePath_eq_of_prefixCommand (P : Prover) (left right : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past : Transcript) (ψ : QState P.n) :
    let full := past ++ (adaptiveRecords P left i k a past).map Prod.snd
    (∀ j < k, left (full.take (past.length+j)) = right (full.take (past.length+j))) →
    adaptivePath P left i k a past ψ = adaptivePath P right i k a past ψ := by
  intro full hNext
  simp only [adaptivePath_eq_replay,adaptiveRecords_eq_of_prefixCommand P left right i k a past hNext]

end QSampVerif.NativeFixedTranscript
