import Theorems.Lem_QSampVerif_NativeDistillationTreeProgram
import Theorems.Lem_QSampVerif_NativeDistillationTreePlacement
import Theorems.Lem_QSampVerif_NativeDistillationColumnInput
import Theorems.Lem_QSampVerif_NativeProgramEncoding

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval UnaryTupleArithmetic

/-- The ordered wire bank and public measurement orientation of the original
selected leaves. Only the public wire table is used to build the commands. -/
def distillationTreeEvalInput {depth n ambient : ℕ} (pattern : Fin n → Bool)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) : Str :=
  tup [unary ambient,unary n,unary (4^depth),tup (List.ofFn fun i => [pattern i]),
    tup (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))]

def FourTreeNode.evalCircuit {depth n ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) : EvalCircuit :=
  ⟨ambient,(node.roundStep pattern leaves).circ,(node.roundStep pattern leaves).outW⟩

private theorem distillationTreeEvalNode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n ambient : ℕ} (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
      (node : FourTreeNode depth),
      f (tup [distillationTreeEvalInput pattern leaves,input (fun j : Fin 4 => (node.childLeaf j).val)]) =
        (node.evalCircuit pattern leaves).encode := by
  obtain ⟨compile,hCompile,hc⟩ := nativeDistillationEvalCircuit_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose child hChild hC using (fun j : Fin 4 => tupField_polytime j)
  let wires (j : Fin 4) (w : Str) := lookup (tup [child j (pair 1 w),field 4 (pair 0 w)])
  have hWires (j : Fin 4) : PolyTimeComputable (wires j) :=
    hLookup.comp (((hChild j).comp (hPair 1)).tup2 ((hField 4).comp (hPair 0)))
  let children (w : Str) := tup (List.ofFn fun j => wires j w)
  have hChildren : PolyTimeComputable children := by
    have h := tuple_polytime (List.ofFn wires) (fun f hf => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact hWires j)
    simpa only [children,List.map_ofFn,Function.comp_def] using h
  let width := field 1 ∘ pair 0
  let orientation := field 3 ∘ pair 0
  let args (w : Str) := tup [width w,orientation w,children w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [width,orientation,children]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 1).comp (hPair 0)
    · exact (hField 3).comp (hPair 0)
    · exact hChildren
  refine ⟨fun w => compile (tup [field 0 (pair 0 w),args w]),
    hCompile.comp (((hField 0).comp (hPair 0)).tup2 hArgs),?_⟩
  intro depth n ambient pattern leaves node
  let cols := tup (List.ofFn fun i : Fin n => [pattern i])
  let rows := List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i))
  let a : Fin 5 → Str := ![unary ambient,unary n,unary (4^depth),cols,tup rows]
  let hdr := tup (List.ofFn a)
  let indexes := fun j : Fin 4 => unary (node.childLeaf j).val
  let query := tup (List.ofFn indexes)
  let w := tup [hdr,query]
  have h0 : pair 0 w = hdr := hP 0 ![hdr,query]
  have h1 : pair 1 w = query := hP 1 ![hdr,query]
  have hWire (j : Fin 4) : wires j w = wireList (List.ofFn fun i : Fin n => node.placement leaves (j,i)) := by
    change lookup (tup [child j (pair 1 w),field 4 (pair 0 w)]) = _
    have hBound : (node.childLeaf j).val < rows.length := by simp [rows]
    rw [h0,h1,show field 4 hdr = tup rows from hF 4 a,
      show child j query = unary (node.childLeaf j).val from hC j indexes,
      hl _ _ hBound]
    change (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))[_] = _
    rw [List.getElem_ofFn]
    rfl
  have hWidths : width w = unary n := (congrArg (field 1) h0).trans (hF 1 a)
  have hOrientation : orientation w = cols := (congrArg (field 3) h0).trans (hF 3 a)
  have hArgs' : args w = distillationColumnInput pattern (node.placement leaves) := by
    change tup [width w,orientation w,tup (List.ofFn fun j => wires j w)] = _
    rw [hWidths,hOrientation,show (fun j => wires j w) =
      (fun j => wireList (List.ofFn fun i : Fin n => node.placement leaves (j,i))) from funext hWire]
    rfl
  change compile (tup [field 0 (pair 0 w),args w]) = _
  rw [h0,show field 0 hdr = unary ambient from hF 0 a,hArgs',hc]
  rfl

/-- Generate the full chronological table of physical circuits for a
complete four-to-one tree. -/
theorem nativeDistillationTreeEvals_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n ambient : ℕ} (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient),
      f (distillationTreeEvalInput pattern leaves) =
        tup ((fourTreeNodeOrder depth).map fun node => (node.evalCircuit pattern leaves).encode) := by
  obtain ⟨one,hOne,ho⟩ := distillationTreeEvalNode_polytime
  obtain ⟨order,hOrder,hs⟩ := fourTreeNodeOrder_polytime
  obtain ⟨count,hCount,hn⟩ := tupField_polytime (2 : Fin 5)
  obtain ⟨share,hShare,hb⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨emit,hEmit,he⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hOne)
  have hID : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (share (selfDelim w ++ order (count w))),hEmit.comp
    (hShare.comp ((StringTransducers.selfDelim_polytime.comp hID).append (hOrder.comp hCount))),?_⟩
  intro depth n ambient pattern leaves
  let w := distillationTreeEvalInput pattern leaves
  let nodes := fourTreeNodeOrder depth
  let query (node : FourTreeNode depth) := input (fun j : Fin 4 => (node.childLeaf j).val)
  have hw : count w = unary (4^depth) := hn ![unary ambient,unary n,unary (4^depth),
    tup (List.ofFn fun i : Fin n => [pattern i]),
    tup (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))]
  change emit (share (selfDelim w ++ order (count w))) = _
  rw [hw,hs,hb,he,List.flatMap_map,List.flatMap_map]
  change nodes.flatMap (fun node => selfDelim (one (tup [w,query node]))) = _
  rw [List.flatMap_congr (fun node _ => congrArg selfDelim (ho pattern leaves node))]
  simp only [nodes,tup,List.flatMap_map]

/-- Fixed-width interpreter bytes carrying one exact physical tree node. -/
def FourTreeNode.program {depth n ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (gates reports : ℕ) : Str :=
  NativeProgramEncoding.evalProgram ambient gates reports (node.evalCircuit pattern leaves) (Nat.le_refl ambient)

/-- Convert the chronological table into padded public gate and report
programs on the full original core. Every report wire appears in the same
position as in the strict verifier's raw report input. -/
theorem nativeDistillationTreeEvalPrograms_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth n ambient : ℕ} (pattern : Fin n → Bool) (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
      (gates reports : ℕ), 6*n ≤ gates → 3*n ≤ reports →
      f (tup [unary gates,unary reports,distillationTreeEvalInput pattern leaves]) =
        tup ((fourTreeNodeOrder depth).map fun node => node.program pattern leaves gates reports) := by
  obtain ⟨evals,hEvals,he⟩ := nativeDistillationTreeEvals_polytime
  obtain ⟨encode,hEncode,hn⟩ := NativeProgramEncoding.evalProgram_polytime
  obtain ⟨share,hShare,hb⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨ambient,hAmbient,ha⟩ := tupField_polytime (0 : Fin 5)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let code (w : Str) := encode (pair 0 w ++ selfDelim (pair 1 w))
  have hCode : PolyTimeComputable code :=
    hEncode.comp ((hPair 0).append (StringTransducers.selfDelim_polytime.comp (hPair 1)))
  obtain ⟨compile,hCompile,hc⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hCode)
  let header (w : Str) := tup [ambient (field 2 w),field 0 w,field 1 w]
  have hHdr : PolyTimeComputable header := by
    apply tuple_polytime [ambient ∘ field 2,field 0,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hAmbient.comp (hField 2)
    · exact hField 0
    · exact hField 1
  refine ⟨fun w => compile (share (selfDelim (header w) ++ evals (field 2 w))),
    hCompile.comp (hShare.comp ((StringTransducers.selfDelim_polytime.comp hHdr).append
      (hEvals.comp (hField 2)))),?_⟩
  intro depth n capacity pattern leaves gates reports hGate hRead
  let table := distillationTreeEvalInput pattern leaves
  let w := tup [unary gates,unary reports,table]
  let hdr := tup [unary capacity,unary gates,unary reports]
  let nodes := fourTreeNodeOrder depth
  have hTable : field 2 w = table := hF 2 ![unary gates,unary reports,table]
  have hAmbient' : ambient table = unary capacity := ha ![unary capacity,unary n,unary (4^depth),
    tup (List.ofFn fun i : Fin n => [pattern i]),
    tup (List.ofFn fun j : Fin (4^depth) => wireList (List.ofFn fun i : Fin n => leaves (j,i)))]
  have hh : header w = hdr := by
    change tup [ambient (field 2 w),field 0 w,field 1 w] = _
    rw [hTable,hAmbient',show field 0 w = unary gates from hF 0 ![unary gates,unary reports,table],
      show field 1 w = unary reports from hF 1 ![unary gates,unary reports,table]]
  have hAt (node : FourTreeNode depth) : code (tup [hdr,(node.evalCircuit pattern leaves).encode]) =
      node.program pattern leaves gates reports := by
    let E := node.evalCircuit pattern leaves
    let p := tup [hdr,E.encode]
    change encode (pair 0 p ++ selfDelim (pair 1 p)) = _
    rw [show pair 0 p = hdr from hP 0 ![hdr,E.encode],show pair 1 p = E.encode from hP 1 ![hdr,E.encode]]
    have hArgs : hdr ++ selfDelim E.encode = tup [unary capacity,unary gates,unary reports,E.encode] := by
      simp [hdr,tup,List.append_assoc]
    rw [hArgs]
    exact hn capacity gates reports E (Nat.le_refl capacity)
      ((nativeDistillationRound_bounds pattern (node.placement leaves)).1.trans hGate)
      ((nativeDistillationRound_bounds pattern (node.placement leaves)).2.le.trans hRead)
  change compile (share (selfDelim (header w) ++ evals (field 2 w))) = _
  rw [hh,hTable,he,hb,hc,List.flatMap_map,List.flatMap_map]
  change nodes.flatMap (fun node => selfDelim (code (tup [hdr,(node.evalCircuit pattern leaves).encode]))) = _
  rw [List.flatMap_congr (fun node _ => congrArg selfDelim (hAt node))]
  simp only [nodes,tup,List.flatMap_map]

end QSampVerif.Distillation
