import Theorems.Lem_QSampVerif_NativeFixedTranscript

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- A private replay can suppress recorded outgoing messages while
retaining the original chronological lengths and raw replies. -/
def replayTail (omitOutgoing : Bool) (tr : Transcript) : Transcript :=
  if omitOutgoing then tr.map (fun row => ([],row.2)) else tr

@[simp] theorem replayTail_length (flag : Bool) (tr : Transcript) : (replayTail flag tr).length = tr.length := by
  cases flag <;> simp [replayTail]

@[simp] theorem replayTail_take (flag : Bool) (tr : Transcript) (i : ℕ) :
    (replayTail flag tr).take i = replayTail flag (tr.take i) := by
  cases flag <;> simp [replayTail,← List.map_take]

@[simp] theorem replayTail_append (flag : Bool) (left right : Transcript) :
    replayTail flag (left++right) = replayTail flag left++replayTail flag right := by
  cases flag <;> simp [replayTail]

@[simp] theorem replayTail_snd_getD (flag : Bool) (tr : Transcript) (i : ℕ) :
    ((replayTail flag tr).getD i ([],[])).2 = (tr.getD i ([],[])).2 := by
  cases flag
  · rfl
  · rw [show replayTail true tr = tr.map (fun (row : Str × Str) => ([],row.2)) from rfl]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases tr[i]? <;> rfl

end QSampVerif.NativeFixedTranscript
