import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

theorem adaptiveRecords_length (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (tr : Transcript) : (adaptiveRecords P next i k a tr).length = k := by
  induction k generalizing i tr with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    simp only [adaptiveRecords,List.length_cons,ih]

private theorem reply_length {n : ℕ} (s : Option (RoundStep n)) (a : Outcome s) :
    (reply s a).length = (s.map fun t => t.outW.length).getD 0 := by
  cases s with
  | none => rfl
  | some s =>
    change Qubits s.outW.length at a
    exact List.length_ofFn

/-- Every native record sees precisely the preceding prefix of the
final transcript, and reports exactly the number of bits its step exposes. -/
theorem adaptiveRecords_at (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (tr : Transcript) (j : ℕ) (rec : RoundRecord P.n)
    (hRec : (adaptiveRecords P next i k a tr)[j]? = some rec) :
    rec.1 = P.steps[i+j]? ∧
      rec.2.1 = next ((tr ++ (adaptiveRecords P next i k a tr).map Prod.snd).take (tr.length+j)) ∧
      rec.2.2.length = (rec.1.map fun s => s.outW.length).getD 0 := by
  induction k generalizing i tr j with
  | zero => simp [adaptiveRecords] at hRec
  | succ k ih =>
    obtain ⟨a,tail⟩ := a
    let word := (next tr,reply P.steps[i]? a)
    let past := tr ++ [word]
    cases j with
    | zero =>
      have he : (P.steps[i]?,word) = rec := Option.some.inj hRec
      subst rec
      refine ⟨by rw [Nat.add_zero],?_,reply_length _ _⟩
      rw [Nat.add_zero,List.take_append_length]
    | succ j =>
      have he : (adaptiveRecords P next (i+1) k tail past)[j]? = some rec := hRec
      obtain ⟨hStep,hMsg,hLen⟩ := ih (i+1) tail past j he
      refine ⟨?_,?_,hLen⟩
      · rw [hStep,show i+1+j = i+(j+1) by omega]
      · have hWords : tr ++ (adaptiveRecords P next i (k+1) (a,tail) tr).map Prod.snd =
            past ++ (adaptiveRecords P next (i+1) k tail past).map Prod.snd := by
          simp only [adaptiveRecords,List.map_cons,past,word,List.append_assoc,List.singleton_append]
        have hIndex : past.length+j = tr.length+(j+1) := by simp [past]; omega
        rw [hWords,← hIndex]
        exact hMsg

/-- A candidate replay coincides with the native one if its step word
matches the actual bounded schedule and its classical words agree at
each chronological slot. -/
theorem adaptiveRecords_eq_of_fields (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (tr : Transcript) (candidate : List (RoundRecord P.n))
    (hLen : candidate.length = k)
    (hSteps : ∀ j < k, (candidate.map Prod.fst)[j]? = some P.steps[i+j]?)
    (hWords : ∀ (j : ℕ) (act want : RoundRecord P.n), (adaptiveRecords P next i k a tr)[j]? = some act →
      candidate[j]? = some want → act.2 = want.2) :
    adaptiveRecords P next i k a tr = candidate := by
  apply List.ext_getElem
  · rw [adaptiveRecords_length,hLen]
  · intro j ha hb
    let act := (adaptiveRecords P next i k a tr)[j]
    let want := candidate[j]
    have hAct : (adaptiveRecords P next i k a tr)[j]? = some act := List.getElem?_eq_getElem ha
    have hWant : candidate[j]? = some want := List.getElem?_eq_getElem hb
    have hj : j < k := by rwa [hLen] at hb
    have hA := (adaptiveRecords_at P next i k a tr j act hAct).1
    have hB := hSteps j hj
    rw [List.getElem?_map,hWant,Option.map_some] at hB
    exact Prod.ext (hA.trans (Option.some.inj hB).symm) (hWords j act want hAct hWant)

end QSampVerif.NativeFixedTranscript
