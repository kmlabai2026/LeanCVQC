import Theorems.Lem_QSampVerif_ProtocolSelectedResourceRecord
import Theorems.Lem_QSampVerif_TupleSharedHeader

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem selectedResourceFromRunIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (k : PreparationTreeKind) (v base n first slot : ℕ) (copies : List MBQCVerifierCopy) (keys : List Str)
        (hIndex : first+slot < copies.length),
        let i : Fin copies.length := ⟨first+slot,hIndex⟩
        let p := copies[i]
        let keyIndex := mbqcTerminalKeyIndex copies i.val 0
        (p.layout.rows,p.layout.columns) = k.dimensions v →
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n →
        keyIndex+p.layout.rows ≤ keys.length →
        f (tup [tup [tup [unary (7^v),k.code],unary base,
          tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary first],unary slot]) =
          preparationSelectedResourceRecord k v base keyIndex p keys := by
  obtain ⟨emit,hEmit,he⟩ := preparationSelectedResourceRecord_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let copied (j : Fin 4) := field j ∘ outer 0
  have hCopied (j : Fin 4) : PolyTimeComputable (copied j) := (hField j).comp (hOuter 0)
  let index (w : Str) := copied 3 w ++ outer 1 w
  have hIndex : PolyTimeComputable index := (hCopied 3).append (hOuter 1)
  let args (w : Str) := tup [copied 0 w,copied 1 w,copied 2 w,index w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [copied 0,copied 1,copied 2,index]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hCopied 0
    · exact hCopied 1
    · exact hCopied 2
    · exact hIndex
  refine ⟨emit ∘ args,hEmit.comp hArgs,?_⟩
  intro k v base n first slot copies keys hi i p keyIndex hShape hFit hKey
  let params := tup [unary (7^v),k.code]
  let bank := tup [tup (copies.map MBQCVerifierCopy.code),tup keys]
  let a : Fin 4 → Str := ![params,unary base,bank,unary first]
  let head := tup (List.ofFn a)
  let w := tup [head,unary slot]
  have h0 : outer 0 w = head := hO 0 ![head,unary slot]
  have h1 : outer 1 w = unary slot := hO 1 ![head,unary slot]
  have hValue (j : Fin 4) : copied j w = a j := by
    change field j (outer 0 w) = _
    rw [h0]
    exact hF j a
  have hIndexEq : index w = unary (first+slot) := by
    change copied 3 w ++ outer 1 w = _
    rw [show copied 3 w = unary first from hValue 3,h1]
    exact (List.replicate_add first slot true).symm
  change emit (tup [copied 0 w,copied 1 w,copied 2 w,index w]) = _
  rw [show copied 0 w = params from hValue 0,show copied 1 w = unary base from hValue 1,
    show copied 2 w = bank from hValue 2,hIndexEq]
  exact he k v base n copies keys i hShape hFit hKey

/-- The leaves keep the order of the private preparation reveal within the
run and the public roster offset determines each copy's global address. -/
def preparationSelectedRunBank (k : PreparationTreeKind) (v base first : ℕ)
    (copies : List MBQCVerifierCopy) (keys : List Str) (selected : List ℕ) : List Str :=
  selected.map fun j =>
    let i := first+j
    let p := copies.getD i ⟨⟨0,0,0,0,0⟩,.trap false⟩
    preparationSelectedResourceRecord k v base (mbqcTerminalKeyIndex copies i 0) p keys

/-- Compile the complete ordered leaf supply for one selected preparation
run using the real-copy indices disclosed by that run. -/
theorem preparationSelectedRunBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) (v base n first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Str) (selected : List ℕ),
      (∀ j ∈ selected, ∃ h : first+j < copies.length,
        let p := copies[first+j]'h
        (p.layout.rows,p.layout.columns) = k.dimensions v ∧
        base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n ∧
        mbqcTerminalKeyIndex copies (first+j) 0+p.layout.rows ≤ keys.length) →
      f (selfDelim (tup [tup [unary (7^v),k.code],unary base,
        tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary first]) ++ tup (selected.map unary)) =
        tup (preparationSelectedRunBank k v base first copies keys selected) := by
  obtain ⟨emit,hEmit,he⟩ := selectedResourceFromRunIndex_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hEmit)
  refine ⟨map ∘ share,hMap.comp hShare,?_⟩
  intro k v base n first copies keys selected h
  let header := tup [tup [unary (7^v),k.code],unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary first]
  change map (share (selfDelim header ++ tup (selected.map unary))) = _
  rw [hs,hm,List.flatMap_map,List.flatMap_map]
  have hAt (j : ℕ) (hj : j ∈ selected) : emit (tup [header,unary j]) =
      preparationSelectedResourceRecord k v base (mbqcTerminalKeyIndex copies (first+j) 0)
        (copies.getD (first+j) ⟨⟨0,0,0,0,0⟩,.trap false⟩) keys := by
    obtain ⟨hi,hShape,hFit,hKey⟩ := h j hj
    rw [List.getD_eq_getElem _ _ hi]
    exact he k v base n first j copies keys hi hShape hFit hKey
  change selected.flatMap (fun j => selfDelim (emit (tup [header,unary j]))) = _
  rw [List.flatMap_congr (fun j hj => congrArg selfDelim (hAt j hj))]
  simp only [tup,preparationSelectedRunBank,List.flatMap_map]

end QSampVerif
