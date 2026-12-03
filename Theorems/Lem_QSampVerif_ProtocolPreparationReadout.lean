import Theorems.Lem_QSampVerif_ProtocolPrivateCopies
import Theorems.Lem_QSampVerif_MBQCOutputRecords

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- Distillation consumes the encoded resource rows. The common permutation
control and the two brickwork padding rows have no distillation addresses. -/
def PreparationTreeKind.resourceRows (k : PreparationTreeKind) (v : ℕ) : ℕ :=
  k.logicalWires*(3*7^v)

theorem PreparationTreeKind.resourceRows_le (k : PreparationTreeKind) (v : ℕ) :
    k.resourceRows v ≤ (k.dimensions v).1 := by
  simp only [PreparationTreeKind.resourceRows,PreparationTreeKind.dimensions,PreparationTreeKind.physicalWires]
  omega

def preparationResourceWire {n : ℕ} (k : PreparationTreeKind) (v base : ℕ)
    (p : MBQCVerifierCopy) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n) : Fin (k.resourceRows v) ↪ Fin n :=
  let hCols : 0 < p.layout.columns := by
    have h : p.layout.columns = (k.dimensions v).2 := congrArg Prod.snd hShape
    rw [h]
    simp [PreparationTreeKind.dimensions]
  let hRows : k.resourceRows v ≤ p.layout.rows := by
    have h : p.layout.rows = (k.dimensions v).1 := congrArg Prod.fst hShape
    rw [h]
    exact k.resourceRows_le v
  (Fin.castLEEmb hRows).trans (mbqcOutputWire base p hCols hFit)

/-- The flattened selected output uses the same address as the native
trap block for each logical resource wire and each of its permuted sites. -/
theorem preparationResourceWire_block {n : ℕ} (k : PreparationTreeKind) (v base : ℕ)
    (p : MBQCVerifierCopy) (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
    (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n)
    (logical : Fin k.logicalWires) (q : Fin (3*7^v)) :
    (preparationResourceWire k v base p hShape hFit (finProdFinEquiv (logical,q))).val =
      base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+(k.physicalBlock v logical q).val := rfl

private theorem wireList_take {n : ℕ} (l : List (Fin n)) (count : ℕ) :
    tup ((l.map fun j => unary j.val).take count) = wireList (l.take count) := by
  simp only [wireList,List.map_take]

/-- Restrict the wire and key banks together. The authenticated supply gets
exactly the rows available to the trap-code routines, in their original order. -/
theorem preparationResourceRecord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (k : PreparationTreeKind) (v : ℕ) (copies : List MBQCVerifierCopy) (i : Fin copies.length)
        (keys : List Str) (base n : ℕ),
        let p := copies[i]
        let first := mbqcTerminalKeyIndex copies i.val 0
        ∀ (hShape : (p.layout.rows,p.layout.columns) = k.dimensions v)
          (hFit : base+p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ n),
          first+p.layout.rows ≤ keys.length →
          f (tup [UnaryTupleArithmetic.input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ),
            unary first,tup keys,unary (k.resourceRows v)]) =
            tup [wireList (List.ofFn (preparationResourceWire k v base p hShape hFit)),
              tup ((keys.drop first).take (k.resourceRows v))] := by
  obtain ⟨output,hOutput,ho⟩ := mbqcOutputRecord_polytime
  obtain ⟨take,hTake,ht⟩ := tuplePrefix_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let whole (w : Str) := output (tup [field 0 w,field 1 w,field 2 w])
  have hWhole : PolyTimeComputable whole := by
    apply hOutput.comp
    apply UnaryTupleArithmetic.tuple_polytime [field 0,field 1,field 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact hField _
  let active (j : Fin 2) (w : Str) := take (tup [pair j (whole w),field 3 w])
  have hActive (j : Fin 2) : PolyTimeComputable (active j) :=
    hTake.comp (((hPair j).comp hWhole).tup2 (hField 3))
  refine ⟨fun w => tup [active 0 w,active 1 w],(hActive 0).tup2 (hActive 1),?_⟩
  intro k v copies i keys base n p first hShape hFit hKeys
  let request := UnaryTupleArithmetic.input (![base,p.layout.firstVertex,p.layout.rows,p.layout.columns] : Fin 4 → ℕ)
  let a : Fin 4 → Str := ![request,unary first,tup keys,unary (k.resourceRows v)]
  let w := tup (List.ofFn a)
  have hColumns : 0 < p.layout.columns := by
    have h : p.layout.columns = (k.dimensions v).2 := congrArg Prod.snd hShape
    rw [h]
    simp [PreparationTreeKind.dimensions]
  have hRows : k.resourceRows v ≤ p.layout.rows := by
    have h : p.layout.rows = (k.dimensions v).1 := congrArg Prod.fst hShape
    rw [h]
    exact k.resourceRows_le v
  let wires := List.ofFn (mbqcOutputWire base p hColumns hFit)
  let bank := (keys.drop first).take p.layout.rows
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hWholeEq : whole w = tup [wireList wires,tup bank] := by
    change output (tup [field 0 w,field 1 w,field 2 w]) = _
    rw [hA 0,hA 1,hA 2]
    exact ho copies i keys base n hColumns hFit hKeys
  have hWiresEq : wires.take (k.resourceRows v) =
      List.ofFn (preparationResourceWire k v base p hShape hFit) := by
    apply List.ext_getElem
    · simp [wires,Nat.min_eq_left hRows]
    · intro j hj hk
      rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
      rfl
  have hFirst : active 0 w = wireList (List.ofFn (preparationResourceWire k v base p hShape hFit)) := by
    change take (tup [pair 0 (whole w),field 3 w]) = _
    rw [hWholeEq,show pair 0 (tup [wireList wires,tup bank]) = wireList wires from hP 0 ![wireList wires,tup bank],
      show field 3 w = unary (k.resourceRows v) from hA 3]
    rw [show wireList wires = tup (wires.map fun j => unary j.val) from rfl,ht _ _ (by simp [wires,hRows]),
      wireList_take,hWiresEq]
  have hBank : bank.length = p.layout.rows := by
    simp only [bank,List.length_take,List.length_drop]
    omega
  have hSecond : active 1 w = tup ((keys.drop first).take (k.resourceRows v)) := by
    change take (tup [pair 1 (whole w),field 3 w]) = _
    rw [hWholeEq,show pair 1 (tup [wireList wires,tup bank]) = tup bank from hP 1 ![wireList wires,tup bank],
      show field 3 w = unary (k.resourceRows v) from hA 3,ht _ _ (hBank ▸ hRows)]
    simp only [bank,List.take_take,Nat.min_eq_left hRows]
  change tup [active 0 w,active 1 w] = _
  rw [hFirst,hSecond]

end QSampVerif
