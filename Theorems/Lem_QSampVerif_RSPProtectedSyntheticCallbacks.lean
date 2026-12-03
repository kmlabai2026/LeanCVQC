import Theorems.Lem_QSampVerif_RSPSyntheticAdviceSelection
import Theorems.Lem_QSampVerif_RSPSyntheticViewProgram

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic
attribute [local irreducible] rspProtectedAdviceRows rspProtectedPreparationWord rspSyntheticView

private def frameAttemptRow (r : Str × Str) : Str := tup [r.1,r.2]

private theorem appendSelectedCallbacks_polytime (V : ClassicalVerifier) (h : V.IsPPT)
    (select : Str → Str) (hSelect : PolyTimeComputable select) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (x later encoded : Str) (active padding : List (Str × Str)) (bell tail : Str),
        select encoded = tup (active.map frameAttemptRow) →
        let request := tup [x,later,encoded,tup (padding.map frameAttemptRow),bell,tail]
        next request = V.next (rspSyntheticView x later (active++padding) bell tail) ∧
        output request = encOpt (V.output (rspSyntheticView x later (active++padding) bell tail)) := by
  obtain ⟨run,done,hRun,hDone,hCallbacks⟩ := rspSyntheticCallbacks_polytime V h
  choose field hField hf using (fun i : Fin 6 => tupField_polytime i)
  let selected (w : Str) := select (field 2 w)++field 3 w
  have hSelected : PolyTimeComputable selected := (hSelect.comp (hField 2)).append (hField 3)
  let pack (w : Str) := tup [field 0 w,field 1 w,selected w,field 4 w,field 5 w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [field 0,field 1,selected,field 4,field 5]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hSelected
    · exact hField 4
    · exact hField 5
  refine ⟨run ∘ pack,done ∘ pack,hRun.comp hPack,hDone.comp hPack,?_⟩
  intro x later encoded active padding bell tail hSelectAt request
  let a : Fin 6 → Str := ![x,later,encoded,tup (padding.map frameAttemptRow),bell,tail]
  have ha : request = tup (List.ofFn a) := rfl
  have hFieldAt (i : Fin 6) : field i request = a i := (congrArg (field i) ha).trans (hf i a)
  have hSelectedAt : selected request = tup ((active++padding).map frameAttemptRow) := by
    unfold selected
    rw [hFieldAt 2,hFieldAt 3]
    change select encoded++tup (padding.map frameAttemptRow) = _
    rw [hSelectAt]
    simp only [List.map_append,tup,List.flatMap_append]
  have hPackAt : pack request = tup [x,later,tup ((active++padding).map frameAttemptRow),bell,tail] := by
    unfold pack
    rw [hFieldAt 0,hFieldAt 1,hSelectedAt,hFieldAt 4,hFieldAt 5]
    rfl
  change run (pack request) = _ ∧ done (pack request) = _
  rw [hPackAt]
  exact hCallbacks x later (active++padding) bell tail

/-- Fixed advice and padding surround the protected retained rows. The
remaining fields are the original Bell reply and later transcript. -/
noncomputable def rspProtectedSyntheticRequest (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (rows : List RSPRetainedPreparation)
    (padding : List (Str × Str)) (bell tail : Str) : Str :=
  let advice := tup (rspProtectedAdviceRows (fun a b => frameAttemptRow (payload a b)))
  let measured := tup (rows.map rspProtectedPreparationWord)
  tup [x,later,selfDelim advice++measured,tup (padding.map frameAttemptRow),bell,tail]

/-- Run the verifier after the Bell reply using measured protected
labels, an independent advice header, fixed padding after the retained
bank, and the actual later tape and report fields. -/
theorem rspProtectedSyntheticCallbacks_polytime (V : ClassicalVerifier) (h : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (x later : Str) (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str)
        (rows : List RSPRetainedPreparation) (padding : List (Str × Str)) (bell tail : Str),
        let request := rspProtectedSyntheticRequest x later payload rows padding bell tail
        let selected := rows.map (fun row => payload row.axes row.label)++padding
        next request = V.next (rspSyntheticView x later selected bell tail) ∧
        output request = encOpt (V.output (rspSyntheticView x later selected bell tail)) := by
  obtain ⟨select,hSelect,hs⟩ := rspProtectedAdviceRows_polytime
  obtain ⟨next,output,hNext,hOut,hAt⟩ := appendSelectedCallbacks_polytime V h select hSelect
  refine ⟨next,output,hNext,hOut,?_⟩
  intro x later payload rows padding bell tail request selected
  let advice := tup (rspProtectedAdviceRows (fun a b => frameAttemptRow (payload a b)))
  let measured := tup (rows.map rspProtectedPreparationWord)
  have hSelected := hs (fun a b => frameAttemptRow (payload a b)) rows
  have hFrame : (rows.map fun row => frameAttemptRow (payload row.axes row.label)) =
      (rows.map fun row => payload row.axes row.label).map frameAttemptRow := by
    rw [List.map_map]
    rfl
  exact hAt x later (selfDelim advice++measured) (rows.map fun row => payload row.axes row.label) padding bell tail
    (hSelected.trans (congrArg tup hFrame))

private theorem mapFrame_length_le (rows : List (Str × Str)) (cap : ℕ)
    (h : ∀ row ∈ rows, row.1.length+row.2.length ≤ cap) :
    (tup (rows.map frameAttemptRow)).length ≤ rows.length*(4*cap+5) := by
  induction rows with
  | nil => simp [tup]
  | cons row rows ih =>
    have hHead := h row List.mem_cons_self
    have hTail := ih (fun z hz => h z (List.mem_cons_of_mem row hz))
    change (selfDelim (frameAttemptRow row)++tup (rows.map frameAttemptRow)).length ≤ (rows.length+1)*(4*cap+5)
    simp only [List.length_append,selfDelim_length,frameAttemptRow,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.add_mul,one_mul]
    change _ ≤ _ at hTail
    unfold tup at hTail
    omega

/-- All incoming classical work, including independent witness advice,
fits within a fixed affine bound in its five variable lengths. -/
theorem rspProtectedSyntheticRequest_length_le (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (rows : List RSPRetainedPreparation)
    (padding : List (Str × Str)) (bell tail : Str) (cap : ℕ)
    (hPayload : ∀ W b, (payload W b).1.length+(payload W b).2.length ≤ cap)
    (hPadding : ∀ row ∈ padding, row.1.length+row.2.length ≤ cap) :
    (rspProtectedSyntheticRequest x later payload rows padding bell tail).length ≤
      2*(x.length+later.length+2*((5^9*2^9)*(4*cap+5))+1+163*rows.length+
        (4*cap+5)*padding.length+bell.length+tail.length)+6 := by
  let advice := tup (rspProtectedAdviceRows (fun a b => frameAttemptRow (payload a b)))
  let measured := tup (rows.map rspProtectedPreparationWord)
  have hAdvice : advice.length ≤ (5^9*2^9)*(4*cap+5) := by
    have h (W : Fin 9 → Axis) (b : Qubits 9) : (frameAttemptRow (payload W b)).length ≤ 2*cap+2 := by
      simp only [frameAttemptRow,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length]
      have he := hPayload W b
      omega
    have he := rspProtectedAdviceRows_word_length_le _ (2*cap+2) h
    rwa [show 2*(2*cap+2)+1 = 4*cap+5 by omega] at he
  have hMeasured : measured.length = 163*rows.length := rspProtectedPreparationWords_length rows
  have hPad := mapFrame_length_le padding cap hPadding
  rw [Nat.mul_comm _ (4*cap+5)] at hPad
  unfold rspProtectedSyntheticRequest
  change (tup [x,later,selfDelim advice++measured,tup (padding.map frameAttemptRow),bell,tail]).length ≤ _
  simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length] at hPad ⊢
  omega

end QSampVerif.HNTest
