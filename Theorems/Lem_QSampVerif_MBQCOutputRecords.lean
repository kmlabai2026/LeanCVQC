import Theorems.Lem_QSampVerif_MBQCOutputAddresses
import Theorems.Lem_QSampVerif_MBQCTerminalKeyBank

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

/-- Read a consecutive group of entries from a framed bank. -/
theorem framedListSlice_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (keys : List Str) (start count : ℕ), start+count ≤ keys.length →
      f (tup [tup [tup keys,unary start],unary count]) = tup ((keys.drop start).take count) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let words := field 0 ∘ field 0
  let start := field 1 ∘ field 0
  have hWords : PolyTimeComputable words := (hField 0).comp (hField 0)
  have hStart : PolyTimeComputable start := (hField 1).comp (hField 0)
  let row (w : Str) := selfDelim (lookup (tup [start w ++ field 1 w,words w]))
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp
    (hLookup.comp ((hStart.append (hField 1)).tup2 hWords))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨f,hf,?_⟩
  intro keys first count hFit
  let bank := tup keys
  let header := tup [bank,unary first]
  let takeKeys := (keys.drop first).take count
  let key (j : ℕ) := takeKeys.getD j []
  have hLen : takeKeys.length = count := by
    simp only [takeKeys,List.length_take,List.length_drop]
    omega
  have hRowEq (j : ℕ) (hj : j < count) : row (tup [header,unary j]) = selfDelim (key j) := by
    let w := tup [header,unary j]
    have h0 : field 0 w = header := hF 0 ![header,unary j]
    have h1 : field 1 w = unary j := hF 1 ![header,unary j]
    have hS : start w = unary first := by
      change field 1 (field 0 w) = _
      rw [h0]
      exact hF 1 ![bank,unary first]
    have hW : words w = bank := by
      change field 0 (field 0 w) = _
      rw [h0]
      exact hF 0 ![bank,unary first]
    change selfDelim (lookup (tup [start w ++ field 1 w,words w])) = _
    rw [hS,h1,hW,show unary first ++ unary j = unary (first+j) from (List.replicate_add first j true).symm]
    rw [show bank = tup keys from rfl,hl _ _ (by omega)]
    have hj' : j < takeKeys.length := hLen ▸ hj
    rw [show key j = takeKeys[j] from List.getD_eq_getElem _ _ hj']
    change selfDelim keys[first+j] = selfDelim ((keys.drop first).take count)[j]
    rw [List.getElem_take,List.getElem_drop]
  rw [hs,List.flatMap_congr (fun j hj => hRowEq j (List.mem_range.mp hj))]
  have hList : (List.range count).map key = takeKeys := by
    apply List.ext_getElem
    · simp [hLen]
    · intro j _ hj
      rw [List.getElem_map,List.getElem_range]
      exact List.getD_eq_getElem _ _ hj
  change ((List.range count).flatMap fun j => selfDelim (key j)) = tup takeKeys
  rw [← hList]
  simp only [tup,List.flatMap_map]

/-- Pair one selected copy's actual terminal wire bank with the private
keys for its terminal rows. Both components retain the same row ordering. -/
theorem mbqcOutputRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (copies : List MBQCVerifierCopy) (i : Fin copies.length) (keys : List Str) (base n : ℕ),
      let p := copies[i]
      let firstKey := mbqcTerminalKeyIndex copies i.val 0
      ∀ (hColumns : 0 < p.layout.columns) (hWires : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n),
        firstKey+p.layout.rows ≤ keys.length →
        f (tup [input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ),unary firstKey,tup keys]) =
          tup [wireList (List.ofFn (mbqcOutputWire base p hColumns hWires)),tup ((keys.drop firstKey).take p.layout.rows)] := by
  obtain ⟨wires,hWires,hw⟩ := mbqcOutputWireList_polytime
  obtain ⟨keys,hKeys,hk⟩ := framedListSlice_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨rows,hRows,hr⟩ := tupField_polytime (2 : Fin 4)
  let wireBank := wires ∘ field 0
  have hWireBank : PolyTimeComputable wireBank := hWires.comp (hField 0)
  let keyInput (w : Str) := tup [tup [field 2 w,field 1 w],rows (field 0 w)]
  have hKeyInput : PolyTimeComputable keyInput := ((hField 2).tup2 (hField 1)).tup2 (hRows.comp (hField 0))
  refine ⟨fun w => tup [wireBank w,keys (keyInput w)],hWireBank.tup2 (hKeys.comp hKeyInput),?_⟩
  intro copies i bank base n p firstKey hColumns hFit hBank
  let d : Fin 4 → ℕ := ![base,p.layout.firstVertex,p.layout.rows,p.layout.columns]
  let a : Fin 3 → Str := ![input d,unary firstKey,tup bank]
  let w := tup (List.ofFn a)
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hRows' : rows (field 0 w) = unary p.layout.rows := by
    rw [show field 0 w = input d from hA 0]
    exact hr (fun j => unary (d j))
  have hWire : wireBank w = wireList (List.ofFn (mbqcOutputWire base p hColumns hFit)) := by
    change wires (field 0 w) = _
    rw [show field 0 w = input d from hA 0]
    exact hw n base p hColumns hFit
  have hKeys' : keys (keyInput w) = tup ((bank.drop firstKey).take p.layout.rows) := by
    dsimp only [keyInput]
    rw [hRows',hA 2,hA 1]
    exact hk bank firstKey p.layout.rows hBank
  change tup [wireBank w,keys (keyInput w)] = _
  rw [hWire,hKeys']

end QSampVerif
