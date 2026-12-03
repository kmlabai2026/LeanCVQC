import Theorems.Lem_QSampVerif_ProtocolPreparationReadout
import Theorems.Lem_QSampVerif_MBQCTerminalDispatch

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The authenticated row count omits the shared permutation control and
both padding rows, for each resource kind. -/
theorem preparationResourceRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v k, f (tup [unary (7^v),PreparationTreeKind.code k]) = unary (k.resourceRows v) := by
  obtain ⟨kind,hKind,hk⟩ := preparationKindData_polytime
  obtain ⟨wires,hWires,hw⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨rows,hRows,hr⟩ := mul (argument (0 : Fin 2)) (mul (constant 3) (argument 1))
  choose inputField hInput hI using (fun i : Fin 2 => tupField_polytime i)
  let logical := wires ∘ kind ∘ inputField 1
  have hLogical : PolyTimeComputable logical := hWires.comp (hKind.comp (hInput 1))
  refine ⟨fun w => rows (tup [logical w,inputField 0 w]),hRows.comp (hLogical.tup2 (hInput 0)),?_⟩
  intro v k
  let w := tup [unary (7^v),k.code]
  have hLog : logical w = unary k.logicalWires := by
    change wires (kind (inputField 1 w)) = _
    rw [show inputField 1 w = k.code from hI 1 ![unary (7^v),k.code],hk]
    exact hw (fun j => unary (preparationKindData k j))
  change rows (tup [logical w,inputField 0 w]) = _
  rw [hLog,show inputField 0 w = unary (7^v) from hI 0 ![unary (7^v),k.code]]
  exact hr ![k.logicalWires,7^v]

/-- The authenticated wire addresses and their private keys for one
selected copy of the common preparation roster. -/
def preparationSelectedResourceRecord (k : PreparationTreeKind) (v base firstKey : ℕ)
    (p : MBQCVerifierCopy) (keys : List Str) : Str :=
  tup [tup ((List.range (k.resourceRows v)).map fun row =>
      unary (base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+row)),
    tup ((keys.drop firstKey).take (k.resourceRows v))]

private theorem preparationSelectedResourceRecord_eq {n : ℕ} (k : PreparationTreeKind) (v base firstKey : ℕ)
    (p : MBQCVerifierCopy) (keys : List Str) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) :
    preparationSelectedResourceRecord k v base firstKey p keys =
      tup [wireList (List.ofFn (preparationResourceWire k v base p hShape hFit)),
        tup ((keys.drop firstKey).take (k.resourceRows v))] := by
  have hWords : (List.range (k.resourceRows v)).map (fun row =>
        unary (base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+row)) =
      (List.ofFn (preparationResourceWire k v base p hShape hFit)).map (fun i => unary i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_ofFn]
      rfl
  unfold preparationSelectedResourceRecord wireList
  rw [hWords]

/-- Address a selected copy by its global index, and use the same index
in the chronological copy table and terminal key table. -/
theorem preparationSelectedResourceRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : PreparationTreeKind) (v base n : ℕ) (copies : List MBQCVerifierCopy) (keys : List Str) (i : Fin copies.length),
      let p := copies[i]
      let firstKey := mbqcTerminalKeyIndex copies i.val 0
      (p.layout.rows,p.layout.columns) = k.dimensions v →
      base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n →
      firstKey+p.layout.rows ≤ keys.length →
      f (tup [tup [unary (7^v),k.code],unary base,tup [tup (copies.map MBQCVerifierCopy.code),tup keys],unary i.val]) =
        preparationSelectedResourceRecord k v base firstKey p keys := by
  obtain ⟨resource,hResource,hr⟩ := preparationResourceRecord_polytime
  obtain ⟨rows,hRows,hrc⟩ := preparationResourceRows_polytime
  obtain ⟨term,hTerm,ht⟩ := MBQCVerifierCopy.orderedTerminalRounds_polytime
  obtain ⟨take,hTake,hp⟩ := tuplePrefix_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose coord hCoord hC using (fun j : Fin 5 => tupField_polytime j)
  let copyWord := pair 0 ∘ field 2
  let keyWord := pair 1 ∘ field 2
  have hCopies : PolyTimeComputable copyWord := (hPair 0).comp (hField 2)
  have hKeys : PolyTimeComputable keyWord := (hPair 1).comp (hField 2)
  let copy (w : Str) := lookup (tup [field 3 w,copyWord w])
  have hCopy : PolyTimeComputable copy := hLookup.comp ((hField 3).tup2 hCopies)
  let number (j : Fin 5) := coord j ∘ pair 0 ∘ copy
  have hNumber (j : Fin 5) : PolyTimeComputable (number j) := (hCoord j).comp ((hPair 0).comp hCopy)
  let request (w : Str) := tup [field 1 w,number 2 w,number 0 w,number 1 w]
  have hRequest : PolyTimeComputable request := by
    apply tuple_polytime [field 1,number 2,number 0,number 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hNumber 2
    · exact hNumber 0
    · exact hNumber 1
  let start (w : Str) := StringTransducers.unpackTuple (take (tup [term (copyWord w),field 3 w]))
  have hStart : PolyTimeComputable start := StringTransducers.unpackTuple_polytime.comp
    (hTake.comp ((hTerm.comp hCopies).tup2 (hField 3)))
  let args (w : Str) := tup [request w,start w,keyWord w,rows (field 0 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [request,start,keyWord,rows ∘ field 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hRequest
    · exact hStart
    · exact hKeys
    · exact hRows.comp (hField 0)
  refine ⟨resource ∘ args,hResource.comp hArgs,?_⟩
  intro k v base n copies keys i p firstKey hShape hFit hBank
  let copiesCode := tup (copies.map MBQCVerifierCopy.code)
  let keyCode := tup keys
  let bank := tup [copiesCode,keyCode]
  let a : Fin 4 → Str := ![tup [unary (7^v),k.code],unary base,bank,unary i.val]
  let w := tup (List.ofFn a)
  let coords : Fin 5 → ℕ := ![p.layout.rows,p.layout.columns,p.layout.firstVertex,p.layout.firstMask,p.layout.firstRound]
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hCopyWord : copyWord w = copiesCode := by
    change pair 0 (field 2 w) = _
    rw [show field 2 w = bank from hA 2]
    exact hP 0 ![copiesCode,keyCode]
  have hKeyWord : keyWord w = keyCode := by
    change pair 1 (field 2 w) = _
    rw [show field 2 w = bank from hA 2]
    exact hP 1 ![copiesCode,keyCode]
  have hCopyAt : copy w = p.code := by
    change lookup (tup [field 3 w,copyWord w]) = _
    rw [show field 3 w = unary i.val from hA 3,hCopyWord,show copiesCode = tup (copies.map MBQCVerifierCopy.code) from rfl,
      hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
    rfl
  have hCoordEq (j : Fin 5) : number j w = unary (coords j) := by
    change coord j (pair 0 (copy w)) = _
    rw [hCopyAt,show pair 0 p.code = input coords from hP 0 ![input coords,[p.choice.isReal]]]
    exact hC j (fun l => unary (coords l))
  have hStartEq : start w = unary firstKey := by
    change StringTransducers.unpackTuple (take (tup [term (copyWord w),field 3 w])) = _
    let sizes := copies.map MBQCVerifierCopy.terminalRounds
    rw [hCopyWord,show copiesCode = tup (copies.map MBQCVerifierCopy.code) from rfl,ht,
      show field 3 w = unary i.val from hA 3,hp _ _ (by simpa only [List.length_map] using i.isLt.le),
      ← List.map_take,StringTransducers.unpackTuple_tup]
    change ((sizes.take i.val).map unary).flatten = unary ((sizes.take i.val).sum+0)
    rw [Nat.add_zero]
    induction sizes.take i.val with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons,List.flatten_cons,ih,List.sum_cons]
      exact (List.replicate_add a as.sum true).symm
  have hReq : request w = input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ) := by
    change tup [field 1 w,number 2 w,number 0 w,number 1 w] = _
    rw [show field 1 w = unary base from hA 1,show number 2 w = unary p.layout.firstVertex from hCoordEq 2,
      show number 0 w = unary p.layout.rows from hCoordEq 0,show number 1 w = unary p.layout.columns from hCoordEq 1]
    rfl
  change resource (tup [request w,start w,keyWord w,rows (field 0 w)]) = _
  rw [hReq,hStartEq,hKeyWord,show field 0 w = tup [unary (7^v),k.code] from hA 0,hrc]
  exact (hr k v copies i keys base n hShape hFit hBank).trans
    (preparationSelectedResourceRecord_eq k v base firstKey p keys hShape hFit).symm

end QSampVerif
