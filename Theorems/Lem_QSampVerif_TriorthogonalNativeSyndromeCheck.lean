import Theorems.Lem_QSampVerif_TriorthogonalSyndromeReports
import Theorems.Lem_QSampVerif_NativeTrapReportPermutation
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary

/-- The wire reply order is the nine X packets followed by the 27 Z
packets, with their outer block and check indices preserved. -/
def syndromeReadIndex : ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) ≃ Fin 36 :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

def syndromeCheckRequest {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) : Str :=
  tup (List.ofFn fun i : Fin 36 => match syndromeReadIndex.symm i with
    | .inl (r,c) => nativeTrapReadoutRequest v .x π (k.2 r c) (raw.2 r c)
    | .inr (r,c) => nativeTrapReadoutRequest v .z π (k.1 r c) (raw.1 r c))

open Classical in
/-- All 36 reports must satisfy the literal trap and inner-code checks
and decode to zero after unpadding in the original permutation. -/
theorem nativeSyndromeCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v))
      (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)),
      f (syndromeCheckRequest π k raw) = [decide (zeroSyndromeAccepted v π k raw)] := by
  obtain ⟨decode,hDecode,h⟩ := nativeTrapReportFromPermutation_polytime
  let isZero (bits : Str) : Str := [bits == encOptBool (some false)]
  obtain ⟨classify,hClassify,hc⟩ := FiniteStateReadout.bounded_polytime 2 isZero
  let allZero (bits : Str) : Str := [bits.all id]
  obtain ⟨finish,hFinish,hf⟩ := FiniteStateReadout.bounded_polytime 36 allZero
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime (hClassify.comp hDecode)
  refine ⟨finish ∘ map,hFinish.comp hMap,?_⟩
  intro v π k raw
  let code (i : Fin 36) := match syndromeReadIndex.symm i with
    | .inl (r,c) => nativeTrapReadoutRequest v .x π (k.2 r c) (raw.2 r c)
    | .inr (r,c) => nativeTrapReadoutRequest v .z π (k.1 r c) (raw.1 r c)
  let value (i : Fin 36) := match syndromeReadIndex.symm i with
    | .inl (r,c) => MeasurementBasis.decode .x v π (k.2 r c) (raw.2 r c)
    | .inr (r,c) => MeasurementBasis.decode .z v π (k.1 r c) (raw.1 r c)
  have isZero_decode (o : Option Bool) : classify (encOptBool o) = [decide (o = some false)] := by
    rw [hc _ (by cases o <;> simp [encOptBool])]
    cases o with
    | none => rfl
    | some b => cases b <;> rfl
  have hAt (i : Fin 36) : classify (decode (code i)) = [decide (value i = some false)] := by
    cases e : syndromeReadIndex.symm i with
    | inl a => simp only [code,value,e,h,isZero_decode]
    | inr a => simp only [code,value,e,h,isZero_decode]
  have hAll : map (syndromeCheckRequest π k raw) = List.ofFn (fun i => decide (value i = some false)) := by
    change map (tup (List.ofFn code)) = _
    rw [hm,List.ofFn_eq_map,List.flatMap_map]
    simp only [Function.comp_def,hAt,List.ofFn_eq_map]
    rw [List.flatMap_def]
    generalize List.finRange 36 = l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.flatten_cons,List.singleton_append,ih]
  have hZero : (∀ i : Fin 36, value i = some false) ↔ zeroSyndromeAccepted v π k raw := by
    constructor
    · intro hall
      refine ⟨fun r c => ?_,fun r c => ?_⟩
      · have hExact := hall (syndromeReadIndex (.inr (r,c)))
        simpa only [value,Equiv.symm_apply_apply,MeasurementBasis.decode] using hExact
      · have hExact := hall (syndromeReadIndex (.inl (r,c)))
        simpa only [value,Equiv.symm_apply_apply,MeasurementBasis.decode] using hExact
    · intro hz i
      cases e : syndromeReadIndex.symm i with
      | inl a => simpa only [value,e,MeasurementBasis.decode] using hz.2 a.1 a.2
      | inr a => simpa only [value,e,MeasurementBasis.decode] using hz.1 a.1 a.2
  change finish (map (syndromeCheckRequest π k raw)) = _
  rw [hAll,hf _ (by simp)]
  apply congrArg (fun b : Bool => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← hZero,List.all_eq_true]
  constructor
  · intro hs i
    exact of_decide_eq_true (hs _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro hs b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact decide_eq_true (hs i)

end QSampVerif.TriorthogonalCCZ
