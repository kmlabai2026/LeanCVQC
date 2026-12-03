import Theorems.Lem_QSampVerif_RSPLoggedRetainedFields
import Theorems.Lem_QSampVerif_RSPComputationLabelRuntime

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic

/-- A retained axis and result occupy four cells in a protected row,
independent of the axis label's eventual string encoding. -/
noncomputable def rspProtectedAxisWord (a : Axis) (b : Bool) : Str :=
  let j : Fin 8 := ⟨a.val,by have h := a.isLt; omega⟩
  List.ofFn ((bitsEquivFin 3).symm j) ++ [b]

theorem rspProtectedAxisWord_length (a : Axis) (b : Bool) :
    (rspProtectedAxisWord a b).length = 4 := by simp [rspProtectedAxisWord]

private noncomputable def readProtectedAxis (w : Str) : Axis × Bool :=
  let j := bitsEquivFin 3 (fun i => w.getD i.val false)
  (if h : j.val < 5 then ⟨j.val,h⟩ else Z,w.getD 3 false)

private theorem readProtectedAxis_word (a : Axis) (b : Bool) : readProtectedAxis (rspProtectedAxisWord a b) = (a,b) := by
  let j : Fin 8 := ⟨a.val,by have h := a.isLt; omega⟩
  let bits := (bitsEquivFin 3).symm j
  have hBits : (fun i : Fin 3 => (List.ofFn bits ++ [b]).getD i.val false) = bits := by
    funext i
    have hi : i.val < (List.ofFn bits).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hi,List.getElem?_ofFn,dif_pos i.isLt]
    rfl
  have hBit : (List.ofFn bits ++ [b]).getD 3 false = b := by
    have hRight : (List.ofFn bits).length ≤ 3 := by simp
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right hRight,List.length_ofFn,Nat.sub_self]
    rfl
  change (if h : (bitsEquivFin 3 (fun i => (List.ofFn bits ++ [b]).getD i.val false)).val < 5 then
    ⟨_,h⟩ else Z, (List.ofFn bits ++ [b]).getD 3 false) = _
  rw [hBits,Equiv.apply_symm_apply,hBit,dif_pos a.isLt]

/-- The physically available labels of one bank are framed as nine
fixed-width private axes and bits. -/
noncomputable def rspProtectedPreparationWord (row : RSPRetainedPreparation) : Str :=
  tup (List.ofFn fun i : Fin 9 => rspProtectedAxisWord (row.axes i) (row.label i))

private noncomputable def compLabelFromPair (val : Axis × Bool) : Str :=
  (rspComputationLabel ⟨0,fun _ => val.1,fun _ => val.2⟩).encode

theorem rspProtectedComputationWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ row : RSPRetainedPreparation,
      f (rspProtectedPreparationWord row) = (rspComputationLabel row).encode := by
  obtain ⟨field,hField,hf⟩ := tupField_polytime (0 : Fin 9)
  obtain ⟨convert,hConvert,hc⟩ := FiniteStateReadout.bounded_polytime 4 (compLabelFromPair ∘ readProtectedAxis)
  refine ⟨convert ∘ field,hConvert.comp hField,?_⟩
  intro row
  change convert (field (tup (List.ofFn fun i : Fin 9 => rspProtectedAxisWord (row.axes i) (row.label i)))) = _
  rw [hf,hc _ (rspProtectedAxisWord_length _ _).le]
  simp only [Function.comp_apply,readProtectedAxis_word,compLabelFromPair]
  rfl

theorem rspProtectedTagWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ row : RSPRetainedPreparation,
      f (rspProtectedPreparationWord row) = tagBankRecord row := by
  choose field hField hf using (fun i : Fin 9 => tupField_polytime i)
  obtain ⟨convert,hConvert,hc⟩ := FiniteStateReadout.bounded_polytime 4 (rspTagLabelCode ∘ readProtectedAxis)
  let blank := StringTransducers.rewriteBits [] [] (fun _ => [])
  let funcs := List.ofFn (fun j : Fin 8 => convert ∘ field j.succ)
  refine ⟨fun w => tup ((blank::funcs).map fun f => f w),tuple_polytime (blank::funcs) ?_,?_⟩
  · intro f h
    rcases List.mem_cons.mp h with rfl | h
    · exact StringTransducers.rewriteBits_polytime ..
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact hConvert.comp (hField i.succ)
  · intro row
    let w := rspProtectedPreparationWord row
    have hBlank : blank w = [] := by simp [blank,StringTransducers.rewriteBits]
    change tup (blank w :: funcs.map (fun f => f w)) = tagBankRecord row
    rw [hBlank,List.map_ofFn]
    apply congrArg (fun rows => tup ([]::rows))
    apply congrArg List.ofFn
    funext j
    change convert (field j.succ (tup (List.ofFn fun i : Fin 9 => rspProtectedAxisWord (row.axes i) (row.label i)))) = _
    rw [hf,hc _ (rspProtectedAxisWord_length _ _).le]
    simp only [Function.comp_apply,readProtectedAxis_word]

/-- The fixed-size protected label records can be decoded into the exact
grouped MBQC computation and Bell tag words in polynomial time. -/
theorem rspProtectedLabelTables_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ log : RSPAttemptLog,
      f (tup (log.retained.reverse.map rspProtectedPreparationWord)) =
        tup [tup ((log.retained.reverse.map rspComputationLabel).map RSPComputationLabel.encode),
          tup (rspLoggedTagRows log)] := by
  obtain ⟨comp,hComp,hc⟩ := rspProtectedComputationWord_polytime
  obtain ⟨tag,hTag,ht⟩ := rspProtectedTagWord_polytime
  obtain ⟨comps,hComps,hcs⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hComp)
  obtain ⟨tags,hTags,hts⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hTag)
  refine ⟨fun w => tup [comps w,tags w],hComps.tup2 hTags,?_⟩
  intro log
  let w := tup (log.retained.reverse.map rspProtectedPreparationWord)
  change tup [comps w,tags w] = _
  rw [hcs,hts]
  simp only [List.flatMap_map,Function.comp_def,rspLoggedTagRows,List.map_map,hc,ht,tup]

end QSampVerif.HNTest
