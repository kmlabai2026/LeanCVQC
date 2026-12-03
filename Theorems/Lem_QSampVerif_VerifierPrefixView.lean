import Theorems.Lem_QSampVerif_VerifierTranscript
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Keep the first requested fields of a framed tuple. -/
theorem tuplePrefix_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (items : List Str) (n : ℕ), n ≤ items.length →
      f (tup [tup items,unary n]) = tup (items.take n) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let capture (w : Str) := selfDelim (lookup (tup [field 1 w,field 0 w]))
  have hCapture : PolyTimeComputable capture := StringTransducers.selfDelim_polytime.comp
    (hLookup.comp ((hField 1).tup2 (hField 0)))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hCapture
  refine ⟨f,hf,?_⟩
  intro items n hn
  have hLen : (items.take n).length = n := by simp [Nat.min_eq_left hn]
  let word (i : ℕ) := tup [tup items, unary i]
  have hRow (i : ℕ) (hi : i < n) : capture (word i) = selfDelim ((items.take n).getD i []) := by
    have hItem : i < items.length := hi.trans_le hn
    have hItem' : i < (items.take n).length := hLen.symm ▸ hi
    have h₀ : field 0 (word i) = tup items := hF 0 ![tup items,unary i]
    have h₁ : field 1 (word i) = unary i := hF 1 ![tup items,unary i]
    simp only [capture,h₀,h₁,hl items i hItem,List.getD_eq_getElem _ _ hItem',List.getElem_take]
  rw [hs]
  change (List.range n).flatMap (fun i => capture (word i)) = _
  rw [List.flatMap_congr (fun i hi => hRow i (List.mem_range.mp hi))]
  have hItems : (List.range n).map (fun i => (items.take n).getD i []) = items.take n := by
    apply List.ext_getElem
    · simp [hLen]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj]
  calc
    _ = tup ((List.range n).map (fun i => (items.take n).getD i [])) := by
      simp only [tup,List.flatMap_map]
    _ = _ := congrArg tup hItems

private theorem take_transcriptFields {A : Type} (cut : A → Str × Str) (tr : List A) (n : ℕ) :
    (tr.flatMap fun p => [(cut p).1,(cut p).2]).take (2*n) =
      (tr.take n).flatMap fun p => [(cut p).1,(cut p).2] := by
  induction n generalizing tr with
  | zero => rfl
  | succ n ih =>
    cases tr with
    | nil => simp
    | cons p tr =>
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      change (cut p).1 :: (cut p).2 :: (tr.flatMap fun q => [(cut q).1,(cut q).2]).take (2*n) =
        (cut p).1 :: (cut p).2 :: ((tr.take n).flatMap fun q => [(cut q).1,(cut q).2])
      rw [ih]

private theorem transcriptFields_length {A : Type} (cut : A → Str × Str) (tr : List A) :
    (tr.flatMap fun p => [(cut p).1,(cut p).2]).length = 2*tr.length := by
  induction tr with
  | nil => rfl
  | cons p tr ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2 + 2*tr.length = 2*(tr.length+1)
    omega

/-- Compute the view after the first requested rounds, preserving the
private tape, common input, and clipping of both messages in every round. -/
theorem verifierPrefixView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (n : ℕ),
      f (tup [unary n,V.view x tape tr]) = V.view x tape (tr.take n) := by
  obtain ⟨length,hLength,hr⟩ := verifierTranscriptLength_polytime
  obtain ⟨takeFields,hPrefix,hp⟩ := tuplePrefix_polytime
  obtain ⟨capped,hCapped,hc⟩ := mul (constant 2) (min (argument (0 : Fin 2)) (argument 1))
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let view := outer 1
  let cells (j : Fin 3) := field j ∘ view
  have hCells (j : Fin 3) : PolyTimeComputable (cells j) := (hField j).comp (hOuter 1)
  let count := capped ∘ (fun w => tup [outer 0 w,length (view w)])
  have hCount : PolyTimeComputable count := hCapped.comp ((hOuter 0).tup2 (hLength.comp (hOuter 1)))
  let data := takeFields ∘ (fun w => tup [cells 2 w,count w])
  have hData : PolyTimeComputable data := hPrefix.comp ((hCells 2).tup2 hCount)
  refine ⟨fun w => tup [cells 0 w,cells 1 w,data w],tuple_polytime [cells 0,cells 1,data] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCells 0
    · exact hCells 1
    · exact hData
  · intro V x tape tr n
    let cut (p : Str × Str) := (p.1.take (V.msgBound x),p.2.take (V.msgBound x))
    let fields := tr.flatMap fun p => [(cut p).1,(cut p).2]
    let w := tup [unary n,V.view x tape tr]
    let m := min n tr.length
    have hView : view w = V.view x tape tr := hO 1 ![unary n,V.view x tape tr]
    have hIndex : outer 0 w = unary n := hO 0 ![unary n,V.view x tape tr]
    have hAt (j : Fin 3) : cells j w = (![x,tape,tup fields] : Fin 3 → Str) j := by
      dsimp only [cells,Function.comp_apply]
      rw [hView]
      exact hF j ![x,tape,tup fields]
    have hCountEq : count w = unary (2*m) := by
      dsimp only [count,Function.comp_apply]
      rw [hIndex,hView,hr V x tape tr]
      exact hc ![n,tr.length]
    have hLimit : 2*m ≤ fields.length := by
      rw [transcriptFields_length]
      exact Nat.mul_le_mul_left _ (min_le_right _ _)
    have hDataEq : data w = tup ((tr.take n).flatMap fun p => [(cut p).1,(cut p).2]) := by
      dsimp only [data,Function.comp_apply]
      rw [show cells 2 w = tup fields from hAt 2,hCountEq,hp fields (2*m) hLimit]
      change tup ((tr.flatMap fun p => [(cut p).1,(cut p).2]).take (2*m)) = _
      rw [take_transcriptFields]
      have hm : tr.take m = tr.take n := by
        by_cases h : n ≤ tr.length
        · rw [show m = n from min_eq_left h]
        · have hn := Nat.le_of_not_ge h
          rw [show m = tr.length from min_eq_right hn,List.take_length,List.take_of_length_le hn]
      rw [hm]
    change tup [cells 0 w,cells 1 w,data w] = _
    rw [show cells 0 w = x from hAt 0,show cells 1 w = tape from hAt 1,hDataEq]
    rfl

end QSampVerif
